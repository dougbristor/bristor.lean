#!/usr/bin/env bash
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
# check.sh — prove Bristor.lean and PlaneCount.lean, check them against the shipped test vectors, and prove the checks can fire.
#   LEAN=<path to lean binary> ./check.sh      (default: `lean` on PATH)
# PASS needs all of:
#   1. Bristor.lean checks with no error and no sorry; its theorems use only Lean's standard axioms
#      (no sorryAx, no native_decide / Lean.ofReduceBool / trustCompiler).
#   2. mul reproduces every B3 case in vectors/vectors.json.
#   3. every plant FAILS, and fails inside the plant (an error above the plant would be a broken
#      base file, not a fired plant: "some check failed" is not "the plant fired").
set -u
here="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-$(command -v lean)}"
[ -n "$LEAN" ] && [ -x "$LEAN" ] || { echo "check.sh: no lean on PATH (install elan, see README) or set LEAN="; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
base="$here/Bristor.lean"; nbase=$(wc -l < "$base")
fail=0

# 1. the theorems, plus an axiom audit
{ cat "$base"; echo; for t in mul_add_left mul_add_right mul_smul_left mul_smul_right commutator \
    square_closed jroll_is_reversal jroll_is_negation sigma_automorphism sigma_involution table \
    commutator_signature not_assoc not_alternative not_norm_mult not_quaternion rev_not_automorphism \
    neg_not_automorphism; do echo "#print axioms B3.$t"; done; } > "$tmp/clean.lean"
out="$("$LEAN" "$tmp/clean.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL theorems (rc=$rc)"; echo "$out" | head -20; fail=1
elif grep -q "sorryAx\|ofReduceBool\|trustCompiler" <<<"$out"; then echo "FAIL axioms"; grep "axioms" <<<"$out"; fail=1
else echo "ok   18 theorems; axioms used: $(grep -o '\[[^]]*\]' <<<"$out" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | sort -u | paste -sd' ')"; fi

# 2. parity with the shipped test vectors
VEC="$here/vectors/vectors.json"; [ -f "$VEC" ] || VEC="$here/../vectors.json"   # standalone bundle, or lean/ beside the block's vectors.json
python3 -I "$here/gen_vectors.py" "$VEC" "$tmp" || exit 2
cat "$base" "$tmp/vectors_body.lean" > "$tmp/vec.lean"
out="$("$LEAN" "$tmp/vec.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL vectors"; echo "$out" | head -10; fail=1
else echo "ok   vectors: $(grep -c '^example' "$tmp/vectors_body.lean") B3 cases match canon"; fi

# 3. plants must fire, inside the plant
fired=0; total=0
for p in "$here"/plants/*.lean "$tmp/plant_vec.lean"; do
  total=$((total+1)); name="$(basename "$p" .lean)"
  cat "$base" "$p" > "$tmp/p.lean"
  out="$("$LEAN" "$tmp/p.lean" 2>&1)"; rc=$?
  line=$(grep -oE "p\.lean:[0-9]+" <<<"$out" | head -1 | cut -d: -f2)
  if { [ $rc -ne 0 ] || grep -q "sorry" <<<"$out"; } && [ -n "$line" ] && [ "$line" -gt "$nbase" ]; then
    fired=$((fired+1)); echo "ok   plant $name fired (line $((line-nbase)) of the plant)"
  else echo "FAIL plant $name did NOT fire in the plant (rc=$rc line=${line:-none})"; fail=1; fi
done
echo "plants fired $fired/$total"

# ---- PlaneCount.lean: the 2^n - 1 planes at every rank  ----
pc="$here/PlaneCount.lean"; npc=$(wc -l < "$pc")
# 4. every theorem in the file, plus an axiom audit (names read from the file, so new theorems are audited too)
thms=$(grep -oE '^theorem [A-Za-z_0-9]+' "$pc" | awk '{print $2}')
{ cat "$pc"; echo; for t in $thms; do echo "#print axioms BN.$t"; done; } > "$tmp/pc.lean"
out="$("$LEAN" "$tmp/pc.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL PlaneCount theorems (rc=$rc)"; echo "$out" | head -20; fail=1
elif grep -q "sorryAx\|ofReduceBool\|trustCompiler" <<<"$out"; then echo "FAIL PlaneCount axioms"; grep "axioms" <<<"$out"; fail=1
else echo "ok   PlaneCount: $(wc -w <<<"$thms") theorems; axioms used: $(grep -o '\[[^]]*\]' <<<"$out" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | sort -u | paste -sd' ')"; fi
# 5. the bridge: at n = 3 the general product IS the audited B3.mul
cat "$base" "$pc" "$here/bridge_B3.lean" > "$tmp/br.lean"; echo "#print axioms BN.agrees_B3" >> "$tmp/br.lean"
out="$("$LEAN" "$tmp/br.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error\|sorryAx\|ofReduceBool" <<<"$out"; then echo "FAIL bridge agrees_B3"; echo "$out" | head -10; fail=1
else echo "ok   bridge: general-rank mulV = B3.mul at n = 3 (any commutative ring)"; fi
# 6. parity with the shipped vectors at every rank in the file
python3 -I "$here/gen_vectors_n.py" "$here/vectors/vectors.json" "$tmp" || exit 2
cat "$pc" "$tmp/vectors_n_body.lean" > "$tmp/vn.lean"
out="$("$LEAN" "$tmp/vn.lean" 2>&1)"; rc=$?
if [ $rc -ne 0 ] || grep -qi "sorry\|error" <<<"$out"; then echo "FAIL vectors_n"; echo "$out" | head -10; fail=1
else echo "ok   vectors_n: $(grep -c '^example' "$tmp/vectors_n_body.lean") cases match canon ($(head -1 "$tmp/vectors_n_body.lean" | grep -oE 'ranks \[[^]]*\]'))"; fi
# 7. PlaneCount plants must fire, inside the plant
pfired=0; ptotal=0
for p in "$here"/plants_pc/*.lean "$tmp/plant_vec_n.lean"; do
  ptotal=$((ptotal+1)); name="$(basename "$p" .lean)"
  cat "$pc" "$p" > "$tmp/q.lean"
  out="$("$LEAN" "$tmp/q.lean" 2>&1)"; rc=$?
  line=$(grep -oE "q\.lean:[0-9]+" <<<"$out" | head -1 | cut -d: -f2)
  if { [ $rc -ne 0 ] || grep -q "sorry" <<<"$out"; } && [ -n "$line" ] && [ "$line" -gt "$npc" ]; then
    pfired=$((pfired+1)); echo "ok   plant $name fired (line $((line-npc)) of the plant)"
  else echo "FAIL plant $name did NOT fire in the plant (rc=$rc line=${line:-none})"; fail=1; fi
done
echo "PlaneCount plants fired $pfired/$ptotal"
[ $fail -eq 0 ] && echo "PASS" || { echo "FAIL"; exit 1; }
