#!/usr/bin/env bash
# Lean must reject corrupted copies of the sharpness example. Run after build.sh, in review/lean.
set -euo pipefail
LEAN=${LEAN:-lean}; T=$(mktemp -d); trap 'rm -r "$T"' EXIT; export LEAN_PATH="$PWD"
try() { # name, file, theorem that must fail, text, replacement
  python3 - "$2.lean" "$T/$1.lean" "$4" "$5" "$3" <<'P'
import sys  # keep the file up to the target theorem only
s = open(sys.argv[1]).read(); assert s.count(sys.argv[3]) >= 1, 'mutation target missing'
s = s.replace(sys.argv[3], sys.argv[4], 1)
i = s.index('theorem ' + sys.argv[5] + ' '); open(sys.argv[2], 'w').write(s[:s.index('\n\n', i)] + '\n')
P
  if "$LEAN" "$T/$1.lean" > "$T/$1.log" 2>&1; then echo "MUTATION $1 ACCEPTED"; exit 1; fi
  python3 - "$T/$1.lean" "$T/$1.log" "$3" <<'P'
import re, sys
src = open(sys.argv[1]).read().split('\n'); at = None
for l in open(sys.argv[2]):
    m = re.match(r'.*\.lean:(\d+):\d+: error', l)
    if m:
        d = [x for x in src[:int(m[1])] if re.match(r'(theorem|def) ', x)][-1].split()[1]
        if d == sys.argv[3]: at = l
assert at, 'rejected, but not at ' + sys.argv[3]
P
  echo "PASS rejected: $1"; }
try drop_exception Sharp hyp23 '[(0,1), (0,6), (1,8), (3,4), (4,5), (7,8)]' '[(0,1), (0,6), (1,8), (3,4), (4,5)]' & a=$!
try wrong_triangle Sharp F23_tris '(12,13,14), (9,12,13)' '(11,13,14), (9,12,13)' & b=$!
try wrong_cover Sharp tau23 '(12,13),(7,9)' '(12,14),(7,9)' & c=$!
try wrong_colouring Obstruction bipTable_ok '(98815,5526528)' '(98815,1332224)' & d=$!
for p in $a $b $c $d; do wait "$p"; done
