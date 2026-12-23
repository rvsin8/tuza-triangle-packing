#!/usr/bin/env bash
# Usage: LEAN=/path/to/lean bash build.sh   (Lean 4.26.0, no Mathlib). About 5 minutes on 4 cores.
set -euo pipefail
cd "$(dirname "$0")"; LEAN=${LEAN:-lean}; export LEAN_PATH=.; rm -f ./*.olean
c() { "$LEAN" "$1.lean" -o "$1.olean"; }
if grep -nE '\b(sorry|admit|native_decide|unsafe)\b|^ *axiom ' GroupLemma.lean Row*.lean Gap*.lean Obstruction.lean DagLoader.lean Split*.lean \
  Compress.lean Shorten.lean Fuse*.lean Terminal.lean Host.lean Pentagon.lean Root.lean FiveMain.lean SectionThree.lean SimpleRoot.lean Sharp.lean | grep -vF 'no `native_decide`'; then echo "forbidden token"; exit 1; fi
c GroupLemma; c DagLoader
pids=(); for m in Row24 Row35 Gap124 Gap3 Obstruction SplitLemma; do c $m & pids+=($!); done
for p in "${pids[@]}"; do wait "$p"; done
for m in RowsMain RowsGap SplitLoader SplitMain SplitExample Compress Shorten Fuse FuseRed Terminal Host Pentagon Root FiveMain SectionThree SimpleRoot Sharp; do
  c $m; done | tee axioms.log
if grep -q sorryAx axioms.log; then exit 1; fi
bash ../checks/sharp_mutations.sh
echo "LEAN BUILD PASS"
