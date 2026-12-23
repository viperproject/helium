#!/usr/bin/env python3
"""Find rules worth fusing in logs of `HELIUM_RULE_LOG=<path> verify <file.vpr>`.

A combo `A -> C` is a rule C whose match was completed by a row that rule A wrote
(`A + B -> C`: by rows that A and B wrote in the same pass). If the action of A also
does what C would do, the pass that would have run C is not needed, unless another
rule did something in it.

A match that did nothing is no reason for a pass. A pass of only such matches is how
the verifier knows that it is done, so it runs whatever is fused.

    python tools/rule_combos.py <log>... [--min-files N] [--top N]

Three tables. The first two leave out matches triggered by what the verifier states
(`input`) or by a guard that became true (`forall-retry`): there is no rule to fuse.

- follows:  how often C is triggered by A, through which tables, and what it did.
            Mostly `nothing` or `rows`: A may know the result already, so that C
            can be spared. But a row can be what a later rule waits for, and
            `nothing` is also a quantifier match put off until its guard holds.
            `facts`: C has to be fused into A.
- plan:     a greedy choice of combos to fuse, each counted with those before it
            already fused, so chains (A -> B -> C) add up. One that saves
            nothing itself shares its passes with others, usually the next ones.
- rows only: passes that changed no term, class or value, only rows of tables
            without terms, by the rules that matched.

The passes saved are an estimate: rules that match on what a fused rule builds may
still need a pass. The log has no times, since tracing distorts them. Measure a
fused rule with `verify --breakdown`, without the log.
"""

import argparse
import json
from collections import Counter, defaultdict

SCHEMA = 1
EFFECTS = ("nothing", "rows", "facts")
# Not rules, so nothing can be fused into them.
SOURCES = {"input", "forall-retry"}


def read(paths):
    """The passes in which something matched, as (file, {combo: {effect: count}}), with the tables each combo went through, and the numbers of all files and passes."""
    passes, tables, files, total = [], defaultdict(Counter), set(), 0
    for path in paths:
        with open(path, encoding="utf-8") as log:
            for number, line in enumerate(log, 1):
                entry = json.loads(line)
                if entry["schema"] != SCHEMA:
                    raise SystemExit(
                        f"{path}:{number}: schema {entry['schema']}, expected {SCHEMA}"
                    )
                total += 1
                files.add(entry["file"])
                combos = defaultdict(Counter)
                for match in entry["matches"]:
                    triggers = tuple(sorted({rule for rule, _ in match["from"]}))
                    combo = (triggers, match["rule"])
                    combos[combo][match["effect"]] += match["count"]
                    for table in {table for _, table in match["from"]}:
                        tables[combo][table] += match["count"]
                if combos:
                    passes.append((entry["file"], combos))
    return passes, tables, len(files), total


def working(combos):
    """The combos that did something."""
    return frozenset(c for c, counts in combos.items() if counts["rows"] + counts["facts"])


def can_fuse(combo):
    return not SOURCES.intersection(combo[0])


def show(combo):
    return f"{' + '.join(combo[0])} -> {combo[1]}"


def plan(passes, eligible, top):
    """Greedily pick the combo that does the most towards emptying passes, given those
    picked. A pass that needs several combos counts for each by its share, or combos
    that only empty a pass together would never be picked."""
    # A pass is gone once every combo that did something in it is fused.
    left = Counter()
    for _, combos in passes:
        if (work := working(combos)) and work <= eligible:
            left[work] += 1
    picked = []
    while left and len(picked) < top:
        gain, share = Counter(), Counter()
        for combos, count in left.items():
            for combo in combos:
                share[combo] += count / len(combos)
            if len(combos) == 1:
                gain[next(iter(combos))] += count
        best = max(sorted(share), key=lambda c: share[c])
        picked.append((best, gain[best]))
        rest = Counter()
        for combos, count in left.items():
            if combos := combos - {best}:
                rest[combos] += count
        left = rest
    return picked


def main():
    args = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    args.add_argument("logs", nargs="+")
    args.add_argument(
        "--min-files", type=int, default=2, help="leave out combos of fewer files (2)"
    )
    args.add_argument("--top", type=int, default=15, help="rows per table (15)")
    args = args.parse_args()

    passes, tables, n_files, total = read(args.logs)
    if not passes:
        raise SystemExit("no rule matched in these logs")

    files, seen_in, effects = defaultdict(set), Counter(), defaultdict(Counter)
    matches_of = Counter()
    rows_only = Counter()
    for file, combos in passes:
        for combo, counts in combos.items():
            files[combo].add(file)
            seen_in[combo] += 1
            effects[combo] += counts
            matches_of[combo[1]] += sum(counts.values())
        if working(combos) and not any(counts["facts"] for counts in combos.values()):
            rows_only[tuple(sorted({rule for _, rule in combos}))] += 1
    eligible = {
        c for c in effects if can_fuse(c) and len(files[c]) >= args.min_files
    }

    print(
        f"{total} passes in {n_files} files;"
        f" a rule matched in {len(passes)},"
        f" {sum(bool(working(combos)) for _, combos in passes)} changed something\n"
    )

    print("follows: `of C` is the share of all matches of C")
    print(
        f"{'passes':>8} {'files':>6} {'matches':>9} {'of C':>5}"
        f" {'nothing':>8} {'rows':>5} {'facts':>6}  combo (through)"
    )
    for combo in sorted(eligible, key=lambda c: (-seen_in[c], c))[: args.top]:
        count = sum(effects[combo].values())
        share = " ".join(
            f"{effects[combo][e] / count:>{w}.0%}" for e, w in zip(EFFECTS, (8, 5, 6))
        )
        through = ", ".join(table for table, _ in tables[combo].most_common(3))
        print(
            f"{seen_in[combo]:>8} {len(files[combo]):>6} {count:>9}"
            f" {count / matches_of[combo[1]]:>5.0%} {share}  {show(combo)} ({through})"
        )

    print("\nplan: passes saved by fusing these, one after the other")
    print(f"{'passes':>8} {'sum':>7} {'of all':>6}  combo")
    saved = 0
    for combo, gain in plan(passes, eligible, args.top):
        saved += gain
        print(f"{gain:>8} {saved:>7} {saved / total:>6.1%}  {show(combo)}")

    print("\nrows only: passes that changed no term, class or value")
    print(f"{'passes':>8} {'of all':>6}  rules")
    for rules, count in rows_only.most_common(args.top):
        print(f"{count:>8} {count / total:>6.1%}  {', '.join(rules)}")


if __name__ == "__main__":
    main()
