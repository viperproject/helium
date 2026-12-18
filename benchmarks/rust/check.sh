#!/usr/bin/env bash
# Verify every .vpr in vpr/ and hold the corpus to its rule: every member verifies,
# except the members listed in expected_failures.txt.
#
# Usage: check.sh [stem ...]        # no args = every vpr/*.vpr
#
# Exit 1 on any difference from expected_failures.txt, in either direction:
#   REGRESSED — a member fails that is not on the list (what this guards against);
#   STALE     — a listed member verifies, so the entry must be deleted.
# Unlike ../panic_free/check.sh there is no sound/incomplete distinction here: these
# sources carry no assertions of their own, so a FAIL is always our incompleteness.
set -uo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
verify="${CARGO_TARGET_DIR:-$repo/target}/release/verify"
expected="$here/expected_failures.txt"

[[ -x "$verify" ]] || { echo "missing $verify, build first: cargo build --release --bin verify" >&2; exit 2; }

if [[ $# -gt 0 ]]; then
    stems=("$@")
else
    stems=()
    for path in "$here"/vpr/*.vpr; do
        [[ -f "$path" ]] || continue
        stem="${path##*/}"
        stems+=("${stem%.vpr}")
    done
fi
[[ ${#stems[@]} -gt 0 ]] || { echo "no .vpr in vpr/ (run ./encode_all.sh)" >&2; exit 2; }

work="$(mktemp -d)" || exit 2
trap 'rm -rf "$work"' EXIT

# "<stem> <member>" lines, comments and blanks dropped.
awk 'NF && $1 !~ /^#/ {print $1, $2}' "$expected" > "$work/expected" || exit 2

regressed=0
stale=0
ok=0
allowed=0

for stem in "${stems[@]}"; do
    vpr="$here/vpr/$stem.vpr"
    [[ -f "$vpr" ]] || { echo "[no-vpr] $stem (run ./encode_all.sh)" >&2; exit 2; }

    "$verify" "$vpr" > "$work/$stem.out" 2>"$work/$stem.err"
    rc=$?
    # A crash, no OK or FAIL row, exit 1 without a FAIL row, or a row of any
    # other kind means the file was not fully verified.
    if (( rc > 1 )) || ! grep -Eq '\[(OK|FAIL)\]' "$work/$stem.out" ||
        { (( rc == 1 )) && ! grep -Fq '[FAIL]' "$work/$stem.out"; } ||
        grep -Eq '\[(ERROR|UNSUPPORTED|SKIP)\]' "$work/$stem.out"; then
        echo "PIPELINE  $stem (exit $rc)"
        grep -E '\[(ERROR|UNSUPPORTED|SKIP)\]' "$work/$stem.out"
        if (( rc > 1 )); then
            tail -1 "$work/$stem.err" >&2
        fi
        regressed=$((regressed + 1))
        continue
    fi

    while read -r member; do
        if grep -Fqx "$stem $member" "$work/expected"; then
            echo "STALE     $stem::$member (now verifies — delete it from expected_failures.txt)"
            stale=$((stale + 1))
        else
            ok=$((ok + 1))
        fi
    done < <(sed -n 's/.*\[OK\] \([^:]*\).*/\1/p' "$work/$stem.out")

    while read -r member reason; do
        if grep -Fqx "$stem $member" "$work/expected"; then
            allowed=$((allowed + 1))
        else
            echo "REGRESSED $stem::$member ($reason)"
            regressed=$((regressed + 1))
        fi
    done < <(sed -n 's/.*\[FAIL\] \([^:]*\): *\(.*\)/\1 \2/p' "$work/$stem.out")
done

echo
echo "verified: $ok   known-failing: $allowed   regressed: $regressed   stale: $stale"
[[ $regressed -eq 0 && $stale -eq 0 ]] || exit 1
