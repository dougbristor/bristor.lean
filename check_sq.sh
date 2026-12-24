#!/usr/bin/env bash
# SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
# check_sq.sh: Theorems A and B (SquareSym.lean) at every rank n >= 2, the B3 bridge, the dial t (RingSym.lean: dihedral at t^2 = 4,
# rank ladder), Theorem C (NormMin.lean), the hand dial and one-sided collapse (OneSide.lean), the escape radius (EscapeFour.lean, EscapeInfinity.lean), the planes under the dial t (PlaneDial.lean), no mirror for any signs (NoMirror.lean), the 2^n - 1 planes in one statement (PlaneList.lean), a square with more symmetry than its product (SixthUnit.lean), antisymmetric rules (AntiSigns.lean), all sign rules, part 2 (AllSigns.lean), the way back (SignFamily.lean) and the whole list (OneFamily.lean), the same with the dial t (DialData.lean, DialCases.lean, DialMaps.lean, Dial.lean, DialShape.lean, DialBack.lean), two dials never share a square (TwoDialsData.lean, TwoDialsCases.lean, TwoDialsSplit.lean, TwoDials.lean), their plants, and the brute-force count.
#   LEAN=<path> ./check_sq.sh        (~1 min on two cores: jobs side by side). Called by check.sh.
# PASS needs: (1) no error, no sorry, only Lean's standard axioms; (2) every plant errors inside its OWN lines, and nothing
# above the plants errors (all plants share one file, so the base is checked once); (3) brute_sq.py agrees over F_p.
set -u
here="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-$(command -v lean || cat "$here/.lean_path" 2>/dev/null)}"   # .lean_path: one line, the binary, if it is not on PATH
case "$LEAN" in /*|"") ;; *) LEAN="$PWD/$LEAN";; esac
[ -n "$LEAN" ] && [ -x "$LEAN" ] || { echo "check_sq.sh: no lean on PATH or set LEAN="; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; fail=0
cp "$here/lean-toolchain" "$tmp/" 2>/dev/null; cd "$tmp" || exit 2     # elan reads the pinned toolchain from the folder it runs in
mod() { local m="$1" imp="$2"; shift 2; { [ -n "$imp" ] && echo "import $imp"; cat "$@"; } > "$tmp/$m.lean"; (cd "$tmp" && LEAN_PATH="$tmp" "$LEAN" -j2 -o "$m.olean" "$m.lean") > "$tmp/$m.out" 2>&1; echo $? > "$tmp/$m.rc"; }
src="SquareSym bridge_sq RingSym AnySigns NormMin OneSide EscapeFour EscapeInfinity PlaneDisc PlaneDial NoMirror PlaneList SixthUnit AntiSigns AllSigns SignFamily OneFamily DialData DialCases DialMaps Dial DialShape DialBack TwoDialsData TwoDialsCases TwoDialsSplit TwoDials"
thms=$(for f in $src; do ns=AN; [ $f = PlaneDisc ] && ns=BN; grep -oE "^theorem [A-Za-z_0-9.']+" "$here/$f.lean" | awk -v n=$ns '{print n "." $2}'; done); nt=$(wc -w <<<"$thms")
# each module is checked once, side by side where the imports allow; the audit and the plants then import them all
python3 -I "$here/brute_sq.py" > "$tmp/brute.out" 2>&1 & b=$!
( mod mP "" "$here/PlaneCount.lean"; mod mD mP "$here/PlaneDisc.lean" ) & pd=$!
mod mB "" "$here/Bristor.lean" "$here/SquareSym.lean" "$here/bridge_sq.lean"
mod mS mB "$here/AnySigns.lean" & ps=$!
mod mR mB "$here/RingSym.lean"
wait $pd; ( mod mL $'mD\nimport mR' "$here/PlaneDial.lean"; mod mQ mL "$here/PlaneList.lean" ) & pl=$!
mod mN mR "$here/NormMin.lean"; mod mO mN "$here/OneSide.lean" & po=$!
mod mE mN "$here/EscapeFour.lean"; mod mI mE "$here/EscapeInfinity.lean"
wait $ps $pl; mod mM $'mL\nimport mS' "$here/NoMirror.lean"; mod mA mM "$here/AntiSigns.lean" & pa=$!
mod mU mM "$here/SixthUnit.lean"
wait $po $pa; mod mW mA "$here/AllSigns.lean"; mod mF mW "$here/SignFamily.lean" & pf=$!
mod mV mW "$here/OneFamily.lean"; mod mC mV "$here/DialData.lean"; wait $pf; mod mG mC "$here/DialCases.lean" & pg=$!
mod mH mC "$here/DialMaps.lean"; wait $pg
( mod mK $'mG\nimport mH' "$here/TwoDialsData.lean"; mod mY mK "$here/TwoDialsCases.lean" & mod mZ mK "$here/TwoDialsSplit.lean"; wait; mod m1 $'mY\nimport mZ' "$here/TwoDials.lean" ) & p2=$!
mod mJ $'mG\nimport mH' "$here/Dial.lean"; mod mT mJ "$here/DialShape.lean"; mod mX mT "$here/DialBack.lean"; wait $p2
cat "$tmp"/m?.out > "$tmp/base.out"; rcb=$(cat "$tmp"/m?.rc | sort -n | tail -1); imports="import mD
import mO
import mS
import mI
import mL
import mM
import mQ
import mU
import mA
import mW
import mF
import mV
import mJ
import mT
import mX
import m1"
export LEAN_PATH="$tmp"
{ echo "$imports"; for t in $thms; do echo "#print axioms $t"; done; } > "$tmp/clean.lean"
echo "$imports" > "$tmp/plants.lean"; ni=$(wc -l < "$tmp/plants.lean"); at=$ni; : > "$tmp/ranges"
for p in "$here"/plants_sq/*.lean "$here"/plants_ring/*.lean "$here"/plants_rest/*.lean; do
  cat "$p" >> "$tmp/plants.lean"; echo >> "$tmp/plants.lean"; end=$(wc -l < "$tmp/plants.lean")
  echo "$(basename "$p" .lean) $((at+1)) $end" >> "$tmp/ranges"; at=$end
done
"$LEAN" -j1 "$tmp/clean.lean" > "$tmp/clean.out" 2>&1 & c=$!
"$LEAN" -j1 "$tmp/plants.lean" > "$tmp/plants.out" 2>&1 & q=$!
wait $c; rc=$?; wait $q; wait $b; brc=$?
# every axiom named by any report (reports may wrap over lines), checked against the standard three
ax=$(tr '\n' ' ' < "$tmp/clean.out" | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | sort -u)
na=$(grep -cE "^'(AN|BN)\..*(depends on axioms|does not depend on any axioms)" "$tmp/clean.out")
if [ $rcb -ne 0 ] || [ $rc -ne 0 ] || cat "$tmp/base.out" "$tmp/clean.out" | grep -qi "sorry\|error"; then echo "FAIL SquareSym theorems (base rc=$rcb, audit rc=$rc)"; cat "$tmp/base.out" "$tmp/clean.out" | head -20; fail=1
elif [ -n "$(grep -vxE 'propext|Classical\.choice|Quot\.sound' <<<"$ax")" ]; then echo "FAIL SquareSym: an axiom outside the standard three:" $ax; fail=1
elif [ "$na" -ne "$nt" ]; then echo "FAIL SquareSym: $na axiom reports for $nt theorems"; fail=1
else echo "ok   SquareSym, bridge_sq, RingSym, AnySigns, NormMin, OneSide, EscapeFour, EscapeInfinity, PlaneDisc, PlaneDial, NoMirror, PlaneList, SixthUnit, AntiSigns, AllSigns, SignFamily, OneFamily, Dial (6 files), TwoDials (4 files): $nt theorems, each audited; axioms used:" $ax; fi
lines=$(grep -E "^[^ ]*plants\.lean:[0-9]+:[0-9]+: (error|warning: declaration uses)" "$tmp/plants.out" | sed -E 's/.*plants\.lean:([0-9]+):.*/\1/')
for l in $lines; do [ "$l" -le "$ni" ] && { echo "FAIL the import of the base errors"; fail=1; break; }; done
# a plant that fails on a type, a name or the syntax says nothing about its claim (12-22: r2 and r7 failed only because Int is no field)
if grep -qiE "error.*(synthInstance|unknownIdentifier|failed to synthesize|unknown (identifier|constant)|type mismatch|unexpected token)" "$tmp/plants.out"; then
  echo "FAIL a plant failed for the wrong reason (type, name or syntax):"; grep -iE "error.*(synthInstance|unknownIdentifier|failed to synthesize|unknown (identifier|constant)|type mismatch|unexpected token)" "$tmp/plants.out" | head -5; fail=1; fi
# a line marked "-- twin" is the true neighbour of a plant: it must hold, and its error must not pass for the plant's
for l in $lines; do sed -n "${l}p" "$tmp/plants.lean" | grep -q -- "-- twin$" && { echo "FAIL a true twin errors: $(sed -n "${l}p" "$tmp/plants.lean" | cut -c1-90)"; fail=1; }; done
fired=0; total=0
while read -r name s e; do total=$((total+1)); hit=
  for l in $lines; do [ "$l" -ge "$s" ] && [ "$l" -le "$e" ] && { hit=$l; break; }; done
  if [ -n "$hit" ]; then fired=$((fired+1)); echo "ok   plant $name fired (line $((hit-s+1)) of the plant)"
  else echo "FAIL plant $name did NOT fire"; fail=1; fi
done < "$tmp/ranges"
echo "SquareSym plants fired $fired/$total"; [ "$total" -gt 0 ] || fail=1
if [ $brc -eq 0 ]; then echo "ok   brute force: $(grep -c '^ok   n=' "$tmp/brute.out") cases over F_p match, its plant fired"; else echo "FAIL brute force"; cat "$tmp/brute.out"; fail=1; fi
[ $fail -eq 0 ] && echo "PASS sq" || { echo "FAIL sq"; exit 1; }
