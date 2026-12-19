#!/usr/bin/env bash
# Run the verifier over vpr/ and compare each member against expected.txt.
#
# Usage: check.sh [stem ...]        # no args = every stem named in expected.txt
#
# An unsound verdict or a missing result fails the run with exit code 1.
# Incompleteness (rejecting a panic-free program) is expected for some tiers.
# Exit code 2 means a file could not be run.
set -uo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
verify="${CARGO_TARGET_DIR:-$repo/target}/release/verify"

[[ -x "$verify" ]] || { echo "missing $verify, build first: cargo build --release --bin verify" >&2; exit 2; }

work="$(mktemp -d)" || exit 2
trap 'rm -rf "$work"' EXIT
awk 'NF && $1 !~ /^#/' "$here/expected.txt" > "$work/expected" || exit 2

stems=("$@")
if [[ $# -eq 0 ]]; then
    while read -r stem; do
        stems+=("$stem")
    done < <(awk '{print $1}' "$work/expected" | sort -u)
fi
[[ ${#stems[@]} -gt 0 ]] || { echo "no cases in expected.txt" >&2; exit 2; }

unsound=0
incomplete=0
matched=0
missing=0

for stem in "${stems[@]}"; do
    vpr="$here/vpr/$stem.vpr"
    if [[ ! -f "$vpr" ]]; then
        echo "[no-vpr] $stem (run ./encode_all.sh)" >&2
        exit 2
    fi
    # See strip_prelude.py: `old` under a quantifier does not lower yet, and Prusti's
    # dead slice/array prelude uses it. Strip into the workdir so vpr/ stays as emitted.
    if ! python3 "$here/strip_prelude.py" "$vpr" "$work/$stem.vpr" >/dev/null; then
        echo "[strip-failed] $stem" >&2
        exit 2
    fi
    awk -v stem="$stem" '$1 == stem' "$work/expected" > "$work/rows"
    [[ -s "$work/rows" ]] || { echo "no expectations for $stem" >&2; exit 2; }
    "$verify" "$work/$stem.vpr" > "$work/$stem.out" 2>"$work/$stem.err"
    rc=$?
    if (( rc > 1 )); then
        cat "$work/$stem.err" >&2
        exit 2
    fi

    while read -r _ member want; do
        line="$(grep -E "\[(OK|FAIL)\] $member(:|\$)" "$work/$stem.out" | head -1)"
        if [[ -z "$line" ]]; then
            echo "MISSING   $stem::$member (not in verifier output)"
            missing=$((missing + 1))
            continue
        fi
        got=FAIL
        [[ "$line" == *"[OK]"* ]] && got=OK

        if [[ "$got" == "$want" ]]; then
            matched=$((matched + 1))
        elif [[ "$want" == FAIL ]]; then
            echo "UNSOUND   $stem::$member (accepted a program that can panic)"
            unsound=$((unsound + 1))
        else
            reason="${line#*: }"
            echo "INCOMPLETE $stem::$member ($reason)"
            incomplete=$((incomplete + 1))
        fi
    done < "$work/rows"
done

echo
echo "as expected: $matched   incomplete: $incomplete   unsound: $unsound   missing: $missing"
[[ $unsound -eq 0 && $missing -eq 0 ]] || exit 1
