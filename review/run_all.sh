#!/usr/bin/env bash
# Reproduce every check in REFEREE_REPORT.md.
# Usage: TUZA_FIVE=/path/to/tuza-five [LEAN=/path/to/lean] bash review/run_all.sh
# Needs Python >= 3.10 and g++; the Lean part needs Lean 4.26.0 (no Mathlib). About 7 minutes on 4 cores.
set -euo pipefail
cd "$(dirname "$0")"; F="$TUZA_FIVE/five-exceptions"
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
(cd "$F" && sha256sum -c --quiet SHA256SUMS) && echo "PASS upstream checksums"
g++ -std=c++17 -O2 -o "$T/verify" "$F/certificate/verify.cpp"
gzip -dc "$F/certificate/groups.cert.gz" | "$T/verify"
python3 checks/check_trace.py "$F/certificate/groups.cert.gz"
python3 checks/check_trace.py "$F/certificate/groups.cert.gz" --mutate 60
python3 checks/threshold.py "$F/examples/host23.json" "$F/Five.tex"
python3 checks/sharp_check.py "$F/Five.tex" lean
mkdir "$T/dag"; python3 checks/group_prover.py "$T/dag" gap1 gap2 gap3 gap4 row24 row25 row35 row14
python3 checks/split_prover.py "$T/dag/split.json"
diff -r "$T/dag" lean/dag && echo "PASS proof DAGs regenerate identically"
python3 checks/pentagon_prover.py "$T/Pentagon.lean"; cmp "$T/Pentagon.lean" lean/Pentagon.lean && echo "PASS Pentagon.lean regenerates identically"
g++ -std=c++17 -O2 -o "$T/falsify" checks/falsify.cpp
"$T/falsify" 6 1 1 2 | tee "$T/control"; grep -q 'FAILURES=1$' "$T/control"
"$T/falsify" 5 20 11 1 > "$T/a" & a=$!; "$T/falsify" 5 20 21 0 > "$T/b" & b=$!; "$T/falsify" 6 20 13 1 > "$T/c" & c=$!
wait $a; wait $b; wait $c; cat "$T/a" "$T/b" "$T/c"
if grep -h '^colours=5' "$T/a" "$T/b" | grep -qv 'FAILURES=0$'; then echo "FIVE-COLOUR FAILURE"; exit 1; fi
g++ -std=c++17 -O2 -o "$T/split" checks/split_check.cpp
"$T/split" & a=$!; python3 checks/section3_check.py 30000 1 & b=$!; wait $a; wait $b
if "$T/split" --no-host > "$T/nohost"; then echo "split_check control should fail"; exit 1; fi
grep -q '^COUNTEREXAMPLE' "$T/nohost" && echo "PASS split_check control"
if [ -n "${LEAN:-}" ] || command -v lean >/dev/null; then bash lean/build.sh; else echo "SKIPPED Lean (not installed)"; fi
echo "ALL REQUESTED CHECKS PASS"
