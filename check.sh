#!/usr/bin/env bash
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
# check.sh — prove every .lean file here, check the product against the shipped test vectors, and prove the checks can fire.
#   LEAN=<path to lean binary> ./check.sh      (default: `lean` on PATH)
# PASS needs all of:
#   1. Bristor.lean checks with no error and no sorry; its theorems use only Lean's standard axioms
#      (no sorryAx, no native_decide / Lean.ofReduceBool / trustCompiler).
#   2. mul reproduces every B3 case in vectors/vectors.json.
#   3. every plant FAILS, and fails inside the plant (an error above the plant would be a broken
#      base file, not a fired plant: fable 09-11, "some check failed" is not "sabotage fired").
#   4 to 7: the same for PlaneCount.lean, with its bridge to B3 and the vectors at every rank.  8. check_sq.sh passes.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-$(command -v lean || cat "$here/.lean_path" 2>/dev/null)}"   # .lean_path: one line, the binary, if it is not on PATH
case "$LEAN" in /*|"") ;; *) LEAN="$PWD/$LEAN";; esac
[ -n "$LEAN" ] && [ -x "$LEAN" ] || { echo "check.sh: no lean on PATH (install elan, see README) or set LEAN="; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
cp "$here/lean-toolchain" "$tmp/" 2>/dev/null; cd "$tmp" || exit 2     # elan reads the pinned toolchain from the folder it runs in
base="$here/Bristor.lean"; nbase=$(wc -l < "$base")
pc="$here/PlaneCount.lean"; npc=$(wc -l < "$pc")
# vectors first: the parts below only read them
python3 -I "$here/gen_vectors.py" "$here/vectors/vectors.json" "$tmp" || exit 2
python3 -I "$here/gen_vectors_n.py" "$here/vectors/vectors.json" "$tmp" || exit 2

# bad_axioms <lean output>: any axiom a report names outside Lean's standard three (reports may wrap over lines)
bad_axioms() { tr '\n' ' ' <<<"$1" | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound' | sort -u; }

wrong="synthInstance|unknownIdentifier|failed to synthesize|unknown (identifier|constant)|type mismatch|unexpected token"
# plants_fire <base> <lines in base> <tag> <plant files…>: all plants share one file after the base, so the base is checked once.
# Each plant must error (or use sorry) inside its OWN lines; any error in the base fails everything. Sets fired, total, fail.
plants_fire() {
  local b="$1" nb="$2" tag="$3" at p l name s e hit lines; shift 3
  local f="$tmp/pl_$tag.lean"; cat "$b" > "$f"; at=$(wc -l < "$f"); : > "$tmp/pl_$tag.ranges"; fired=0; total=0
  for p in "$@"; do cat "$p" >> "$f"; echo >> "$f"; e=$(wc -l < "$f"); echo "$(basename "$p" .lean) $((at+1)) $e" >> "$tmp/pl_$tag.ranges"; at=$e; done
  "$LEAN" -j1 "$f" > "$tmp/pl_$tag.out" 2>&1
  lines=$(grep -E "pl_$tag\.lean:[0-9]+:[0-9]+: (error|warning: declaration uses)" "$tmp/pl_$tag.out" | sed -E "s/.*pl_$tag\.lean:([0-9]+):.*/\1/")
  for l in $lines; do [ "$l" -le "$nb" ] && { echo "FAIL the base under the $tag plants errors at line $l"; fail=1; break; }; done
  # a plant that fails on a type, a name or the syntax says nothing about its claim (12-22: found in plants_sq/s7)
  if grep -qiE "error.*($wrong)" "$tmp/pl_$tag.out"; then echo "FAIL a $tag plant failed for the wrong reason (type, name or syntax):"
    grep -iE "error.*($wrong)" "$tmp/pl_$tag.out" | head -5; fail=1; fi
  while read -r name s e; do total=$((total+1)); hit=
    for l in $lines; do [ "$l" -ge "$s" ] && [ "$l" -le "$e" ] && { hit=$l; break; }; done
    if [ -n "$hit" ]; then fired=$((fired+1)); echo "ok   plant $name fired (line $((hit-s+1)) of the plant)"
    else echo "FAIL plant $name did NOT fire in the plant"; fail=1; fi
  done < "$tmp/pl_$tag.ranges"
  [ "$total" -gt 0 ] || { echo "FAIL no $tag plants found"; fail=1; }
}

# Four parts that do not depend on each other run side by side (12-22; ~26 s one after another). Same checks as before.
part_b3() { fail=0

# 1. the theorems, plus an axiom audit
{ cat "$base"; echo; for t in mul_add_left mul_add_right mul_smul_left mul_smul_right commutator \
    square_closed jroll_is_reversal jroll_is_negation sigma_automorphism sigma_involution table \
    commutator_signature not_assoc not_alternative not_norm_mult not_quaternion rev_not_automorphism \
    neg_not_automorphism; do echo "#print axioms B3.$t"; done; } > "$tmp/clean.lean"
out="$("$LEAN" -j1 "$tmp/clean.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL theorems (rc=$rc)"; echo "$out" | head -20; fail=1
elif [ -n "$(bad_axioms "$out")" ]; then echo "FAIL axioms outside the standard three:" $(bad_axioms "$out"); fail=1
else echo "ok   18 theorems; axioms used: $(grep -o '\[[^]]*\]' <<<"$out" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | sort -u | paste -sd' ')"; fi

# 2. parity with the shipped test vectors
cat "$base" "$tmp/vectors_body.lean" > "$tmp/vec.lean"
out="$("$LEAN" -j1 "$tmp/vec.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL vectors"; echo "$out" | head -10; fail=1
else echo "ok   vectors: $(grep -c '^example' "$tmp/vectors_body.lean") B3 cases match canon"; fi

# 3. plants must fire, inside the plant
plants_fire "$base" "$nbase" b3 "$here"/plants/*.lean "$tmp/plant_vec.lean"
echo "plants fired $fired/$total"
return $fail; }

# ---- PlaneCount.lean: the 2^n - 1 planes at every rank (added 12-19) ----
part_pc() { fail=0
# 4. every theorem in the file, plus an axiom audit (names read from the file, so new theorems are audited too)
thms=$(grep -oE '^theorem [A-Za-z_0-9]+' "$pc" | awk '{print $2}')
{ cat "$pc"; echo; for t in $thms; do echo "#print axioms BN.$t"; done; } > "$tmp/pc.lean"
out="$("$LEAN" -j1 "$tmp/pc.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL PlaneCount theorems (rc=$rc)"; echo "$out" | head -20; fail=1
elif [ -n "$(bad_axioms "$out")" ]; then echo "FAIL PlaneCount axioms outside the standard three:" $(bad_axioms "$out"); fail=1
else echo "ok   PlaneCount: $(wc -w <<<"$thms") theorems; axioms used: $(grep -o '\[[^]]*\]' <<<"$out" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | sort -u | paste -sd' ')"; fi
# 5. the bridge: at n = 3 the general product IS the audited B3.mul
cat "$base" "$pc" "$here/bridge_B3.lean" > "$tmp/br.lean"; echo "#print axioms BN.agrees_B3" >> "$tmp/br.lean"
out="$("$LEAN" -j1 "$tmp/br.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out" || [ -n "$(bad_axioms "$out")" ]; then echo "FAIL bridge agrees_B3"; echo "$out" | head -10; fail=1
else echo "ok   bridge: general-rank mulV = B3.mul at n = 3 (any commutative ring)"; fi
# 6. parity with the shipped vectors at every rank in the file
cat "$pc" "$tmp/vectors_n_body.lean" > "$tmp/vn.lean"
out="$("$LEAN" -j1 "$tmp/vn.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL vectors_n"; echo "$out" | head -10; fail=1
else echo "ok   vectors_n: $(grep -c '^example' "$tmp/vectors_n_body.lean") cases match canon ($(head -1 "$tmp/vectors_n_body.lean" | grep -oE 'ranks \[[^]]*\]'))"; fi
return $fail; }
# 7. PlaneCount plants must fire, inside the plant
part_pcplants() { fail=0
plants_fire "$pc" "$npc" pc "$here"/plants_pc/*.lean "$tmp/plant_vec_n.lean"
echo "PlaneCount plants fired $fired/$total"
return $fail; }
# 8. SquareSym.lean: Theorems A and B at every rank n >= 2 (added 12-22)
part_sq() { LEAN="$LEAN" "$here/check_sq.sh"; }

parts="part_b3 part_pc part_pcplants part_sq"; fail=0
for f in $parts; do ( $f > "$tmp/$f.out" 2>&1; echo $? > "$tmp/$f.rc" ) & done; wait
for f in $parts; do cat "$tmp/$f.out"; [ "$(cat "$tmp/$f.rc" 2>/dev/null)" = 0 ] || { echo "FAIL $f"; fail=1; }; done
[ $fail -eq 0 ] && echo "PASS" || { echo "FAIL"; exit 1; }
