-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The closed planes under the dial t (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
The remark "Scaling the cross products" of "The 2ⁿ − 1 complex planes of the ranked multiplication" (Doug Bristor, December 2026),
as theorems. Goes after PlaneDisc.lean and RingSym.lean: the product is RingSym's `mulT`, every cross term multiplied by t.

    e_a² = −1,   e_a e_b = t·sgn(b − a) e_b  (a ≠ b),   u_S = e_{a₁} − e_{a₂} + e_{a₃} − …,   k = |S|,   λ = 1 for even k, 0 for odd k

  * `mulV_vec`         PlaneCount's product (on lists) and this one (on functions) are the same algebra, at every rank
  * `plane_iffT`       t ≠ 0: span{1, x} is closed ⟺ x is a real number plus a multiple of some u_S. The planes do not move with t
  * `plane_unique`     different S give different planes, so for t ≠ 0 there is one closed plane for each non-empty S
  * `closed_zero`      t = 0: every plane span{1, x} is closed;   `t_ne_zero_needed`: so t ≠ 0 cannot be dropped above
  * `closed_mul`       closed really is closed: products of any two elements of span{1, x} stay in it
  * `uE_sqT`, `rootT`  u_S² = −k + tλu_S  and  (2u_S − tλ)² = t²λ² − 4k, at every t, over any commutative ring
  * `complex_iff`, `dual_iff`, `split_iff`   the plane holds a non-real w with w² = −1, 0, 1 ⟺ t²λ² − 4k is negative, zero, positive
  * `odd_complex`      odd k: complex at every t;   `even_complex_iff`, `even_dual_iff`, `even_split_iff`: even k turns at t² = 4k
  * `all_complex_iff`  n ≥ 2: all 2ⁿ − 1 planes are complex ⟺ t² < 8, so they still are at the dihedral points t = ±2
  * `bv_rootT`         A. J. Bermejo Valdés's rank-2 product: (2(i + j) − t)² = t² − 8

The rank-2 family and the value t² = 8 are Alejandro Jesús Bermejo Valdés's (Complex slices, inverses, and deformations of a
three-dimensional real algebra, arXiv:2610.12483, 2026); k = 2 here is his case.

That there are 2ⁿ − 1 non-empty S is `BN.nonempty_count` in PlaneCount.lean.
-/

namespace AN
section bridge
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

/-- The coefficients as a list, lowest rank first: the form PlaneCount.lean uses. -/
def vec {n : Nat} (v : Fin n → α) : List α := List.ofFn v

omit [Lean.Grind.CommRing α] in
theorem vec_succ (v : Fin (n + 1) → α) : vec v = v 0 :: vec (fun i => v i.succ) := List.ofFn_succ
omit [Lean.Grind.CommRing α] in
theorem length_vec (v : Fin n → α) : (vec v).length = n := List.length_ofFn

omit [Lean.Grind.CommRing α] in
theorem vec_inj {n : Nat} {v w : Fin n → α} (h : vec v = vec w) : ∀ m, v m = w m := by
  induction n with
  | zero => intro m; exact m.elim0
  | succ n ih =>
    rw [vec_succ, vec_succ, List.cons.injEq] at h
    intro m
    refine Fin.cases h.1 (fun i => ih h.2 i) m

theorem sumL_vec {n : Nat} (v : Fin n → α) : BN.sumL (vec v) = fsum v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec_succ, BN.sumL_cons, ih, fsum_head]

theorem addL_vec {n : Nat} (v w : Fin n → α) : BN.addL (vec v) (vec w) = vec (fun i => v i + w i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec_succ v, vec_succ w, vec_succ (fun i => v i + w i), BN.addL_cons, ih]

theorem smulL_vec {n : Nat} (c : α) (v : Fin n → α) : BN.smulL c (vec v) = vec (fun i => c * v i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec_succ v, vec_succ (fun i => c * v i), BN.smulL_cons, ih]

theorem sg_succ (a b : Fin n) : (sg a.succ b.succ : α) = sg a b := by
  simp only [sg, Fin.val_succ, Nat.add_lt_add_iff_right]
theorem sg_up (b : Fin n) : (sg (0 : Fin (n + 1)) b.succ : α) = 1 := by simp [sg]
theorem sg_dn (a : Fin n) : (sg a.succ (0 : Fin (n + 1)) : α) = -1 := by simp [sg]
theorem sg_00 : (sg (0 : Fin (n + 1)) 0 : α) = 0 := by simp [sg]

/-- **One algebra, two write-ups:** the product of PlaneCount.lean is the product of SquareSym.lean, at every rank. -/
theorem mulV_vec {n : Nat} (r s : α) (v w : Fin n → α) :
    BN.mulV r s (vec v) (vec w) = ((mul ⟨r, v⟩ ⟨s, w⟩ : A α n).r, vec (mul ⟨r, v⟩ ⟨s, w⟩ : A α n).v) := by
  induction n with
  | zero => simp only [vec, List.ofFn_zero, BN.mulV_nil, mul, fsum]; refine Prod.ext ?_ rfl; simp only; grind
  | succ n ih =>
    rw [vec_succ v, vec_succ w, BN.mulV_cons, ih, sumL_vec, smulL_vec, addL_vec]
    refine Prod.ext ?_ ?_
    · simp only [mul]; rw [fsum_head]; grind
    · simp only
      rw [vec_succ, List.cons.injEq]
      constructor
      · simp only [mul]; rw [fsum_head]; simp only [sg_00, sg_dn]; rw [fsum_mul]; grind
      · congr 1; funext m
        simp only [mul]; rw [fsum_head]; simp only [sg_up, sg_succ]; grind

/-! ### The plane span{1, x} -/

/-- p + q·x. -/
def pl (p q : α) (x : A α n) : A α n := add (smul p one) (smul q x)

/-- span{1, x} is closed under the product with dial t: x² = p + q·x. -/
def closedT (t : α) (x : A α n) : Prop := ∃ p q, mulT t x x = pl p q x

/-- (p + qx)(p' + q'x) = pp' + (pq' + qp')x + qq'x². -/
theorem pl_mul (t p q p' q' : α) (x : A α n) :
    mulT t (pl p q x) (pl p' q' x) = add (pl (p * p') (p * q' + q * p') x) (smul (q * q') (mulT t x x)) := by
  apply A.ext'
  · simp only [mulT, pl, add, smul, one]
    have : (fun a => (p * 0 + q * x.v a) * (p' * 0 + q' * x.v a)) = fun a => q * q' * (x.v a * x.v a) := by funext a; grind
    rw [this, fsum_mul]; grind
  · intro m
    simp only [mulT, pl, add, smul, one]
    have : (fun a => (sg a m : α) * (p * 0 + q * x.v a)) = fun a => q * (sg a m * x.v a) := by funext a; grind
    rw [this, fsum_mul]; grind

/-- **Closed is closed:** if x² is in span{1, x}, every product of two elements of span{1, x} is. -/
theorem closed_mul {t : α} {x : A α n} (h : closedT t x) (p q p' q' : α) :
    ∃ P R, mulT t (pl p q x) (pl p' q' x) = pl P R x := by
  obtain ⟨a, b, e⟩ := h
  refine ⟨p * p' + q * q' * a, p * q' + q * p' + q * q' * b, ?_⟩
  rw [pl_mul, e]
  apply A.ext'
  · simp only [pl, add, smul, one]; grind
  · intro m; simp only [pl, add, smul, one]; grind

/-- Closed, coefficient by coefficient: t·c_m·Q_m = b·c_m with one b for all m. The real part does not matter. -/
theorem closedT_iff (t : α) (x : A α n) :
    closedT t x ↔ ∃ b, ∀ m, t * (x.v m * fsum (fun a => sg a m * x.v a)) = b * x.v m := by
  constructor
  · rintro ⟨p, q, e⟩
    refine ⟨q - 2 * x.r, fun m => ?_⟩
    have := congrArg (fun y => A.v y m) e
    simp only [mulT, pl, add, smul, one] at this; grind
  · rintro ⟨b, h⟩
    refine ⟨x.r * x.r - fsum (fun a => x.v a * x.v a) - (b + 2 * x.r) * x.r, b + 2 * x.r, ?_⟩
    apply A.ext'
    · simp only [mulT, pl, add, smul, one]; grind
    · intro m; have := h m; simp only [mulT, pl, add, smul, one]; grind

/-- **t = 0:** every plane through 1 is closed. -/
theorem closed_zero (x : A α n) : closedT 0 x := (closedT_iff 0 x).2 ⟨0, fun m => by grind⟩

/-- At t = 1, closed here is closed in PlaneCount.lean. -/
theorem closed_one (x : A α n) : closedT 1 x ↔ BN.closedPlane x.r (vec x.v) := by
  have hm : mulT 1 x x = mul x x := A.ext' rfl (fun m => by simp only [mulT, mul]; grind)
  have hb : BN.mulV x.r x.r (vec x.v) (vec x.v) = ((mul x x).r, vec (mul x x).v) := mulV_vec x.r x.r x.v x.v
  unfold closedT BN.closedPlane
  rw [hm, hb]
  constructor
  · rintro ⟨p, q, e⟩
    refine ⟨p, q, ?_⟩
    rw [e, smulL_vec]
    refine Prod.ext ?_ ?_
    · simp only [pl, add, smul, one]; grind
    · simp only [pl, add, smul, one]; congr 1; funext m; grind
  · rintro ⟨p, q, e⟩
    rw [smulL_vec] at e
    have e2 := vec_inj (Prod.mk.inj e).2
    refine ⟨p, q, A.ext' ?_ ?_⟩
    · rw [(Prod.mk.inj e).1]; simp only [pl, add, smul, one]; grind
    · intro m; rw [e2 m]; simp only [pl, add, smul, one]; grind

/-! ### u_S and its square -/

/-- u_S = e_{a₁} − e_{a₂} + e_{a₃} − … as an element of Aₙ, for a set S of units. -/
def uE (S : Fin n → Bool) : A α n := ⟨0, fun m => (BN.uS (List.ofFn S)).getD m.val 0⟩

theorem vec_uE (S : Fin n → Bool) : vec (uE S : A α n).v = BN.uS (List.ofFn S) := by
  have hl : (BN.uS (List.ofFn S) : List α).length = n := by
    unfold BN.uS; rw [BN.length_altVec, List.length_ofFn]
  apply List.ext_getElem
  · rw [length_vec, hl]
  · intro i h1 h2
    simp only [vec, uE, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- k = |S| and λ = 1 − (k mod 2), as ring elements. -/
def kS (S : Fin n → Bool) : α := BN.cnt (List.ofFn S)
def lS (S : Fin n → Bool) : α := 1 - BN.par (List.ofFn S)

/-- **u_S² = −k + tλ·u_S**, at every t. -/
theorem uE_sqT (t : α) (S : Fin n → Bool) : mulT t (uE S : A α n) (uE S) = pl (-kS S) (t * lS S) (uE S) := by
  have h := BN.uS_sq (α := α) (List.ofFn S)
  rw [← vec_uE, mulV_vec, smulL_vec] at h
  have h1 := (Prod.mk.inj h).1
  have h2 := vec_inj (Prod.mk.inj h).2
  apply A.ext'
  · simp only [mul, uE] at h1; simp only [mulT, pl, add, smul, one, uE, kS]; grind
  · intro m; have := h2 m
    simp only [mul, uE] at this; simp only [mulT, pl, add, smul, one, uE, lS]; grind

/-- The discriminant t²λ² − 4k. -/
def discT (t : α) (S : Fin n → Bool) : α := t * t * (lS S * lS S) - 4 * kS S

/-- (p + q·u_S)² = (p² − q²k) + (2pq + q²tλ)·u_S. -/
theorem pl_sqT (t p q : α) (S : Fin n → Bool) :
    mulT t (pl p q (uE S : A α n)) (pl p q (uE S)) = pl (p * p - q * q * kS S) (2 * p * q + q * q * (t * lS S)) (uE S) := by
  rw [pl_mul, uE_sqT]
  apply A.ext'
  · simp only [pl, add, smul, one]; grind
  · intro m; simp only [pl, add, smul, one]; grind

/-- **(2u_S − tλ)² = t²λ² − 4k**, a real number, at every t. -/
theorem rootT (t : α) (S : Fin n → Bool) :
    mulT t (pl (-(t * lS S)) 2 (uE S : A α n)) (pl (-(t * lS S)) 2 (uE S)) = smul (discT t S) one := by
  rw [pl_sqT]
  apply A.ext'
  · simp only [pl, add, smul, one, uE, discT]; grind
  · intro m; simp only [pl, add, smul, one]; grind

/-- Bermejo Valdés's rank-2 product (i² = j² = −1, ij = 0, ji = t(i + j)): (2(i + j) − t)² = t² − 8. -/
theorem bv_rootT (t : α) : mulBV t (⟨-t, fun _ => 2⟩ : A α 2) ⟨-t, fun _ => 2⟩ = smul (t * t - 8) one := by
  apply A.ext'
  · simp only [mulBV, smul, one]; grind
  · intro m; simp only [mulBV, smul, one]; grind

end bridge

section field
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- For t ≠ 0 the closed planes are those of t = 1. -/
theorem closed_dial {t : α} (ht : t ≠ 0) (x : A α n) : closedT t x ↔ closedT 1 x := by
  rw [closedT_iff, closedT_iff]
  constructor
  · rintro ⟨b, h⟩; refine ⟨t⁻¹ * b, fun m => ?_⟩
    have := h m; have : t⁻¹ * t = 1 := by grind
    grind
  · rintro ⟨b, h⟩; exact ⟨t * b, fun m => by have := h m; grind⟩

/-- **The planes do not move with t.** For t ≠ 0, span{1, x} is closed ⟺ x = (real) + κ·u_S for some κ and some set S of units. -/
theorem plane_iffT {t : α} (ht : t ≠ 0) (x : A α n) : closedT t x ↔ ∃ (κ : α) (S : Fin n → Bool), x = pl x.r κ (uE S) := by
  rw [closed_dial ht, closed_one, BN.plane_iff]
  constructor
  · rintro ⟨κ, S, e⟩
    have hl : S.length = n := by
      have := congrArg List.length e
      rw [length_vec, BN.length_smulL] at this; unfold BN.uS at this; rw [BN.length_altVec] at this; exact this.symm
    subst hl
    refine ⟨κ, fun i => S[i], ?_⟩
    have hS : List.ofFn (fun i : Fin S.length => S[i]) = S := List.ofFn_getElem
    have hv := vec_uE (α := α) (fun i : Fin S.length => S[i])
    rw [hS] at hv; rw [← hv, smulL_vec] at e
    have := vec_inj e
    apply A.ext'
    · simp only [pl, add, smul, one, uE]; grind
    · intro m; rw [this m]; simp only [pl, add, smul, one]; grind
  · rintro ⟨κ, S, e⟩
    refine ⟨κ, List.ofFn S, ?_⟩
    rw [← vec_uE, smulL_vec]; congr 1; funext m
    have := congrArg (fun y => A.v y m) e
    simp only [pl, add, smul, one] at this; grind

/-- Control: t ≠ 0 cannot be dropped. At t = 0 the plane of e₁ + e₂ is closed, and e₁ + e₂ is not a multiple of any u_S. -/
theorem t_ne_zero_needed (h2 : (2 : α) ≠ 0) : closedT 0 (⟨0, fun _ => 1⟩ : A α 2) ∧
    ¬ ∃ (κ : α) (S : Fin 2 → Bool), (⟨0, fun _ => 1⟩ : A α 2) = pl 0 κ (uE S) := by
  refine ⟨closed_zero _, fun h => ?_⟩
  obtain ⟨b, hb⟩ := (closedT_iff 1 _).1 ((plane_iffT (t := (1 : α)) (by grind) ⟨0, fun _ => 1⟩).2 h)
  have h0 := hb 0; have h1 := hb 1
  simp [fsum, sg, Fin.last] at h0 h1; grind

/-- S has at least one unit. -/
def some1 (S : Fin n → Bool) : Prop := (List.ofFn S).any id = true

/-- 1 and u_S are independent: a + b·u_S = a' + b'·u_S only if a = a' and b = b'. -/
theorem pl_inj {S : Fin n → Bool} (hS : some1 S) {a b a' b' : α} (h : pl a b (uE S) = pl a' b' (uE S)) : a = a' ∧ b = b' := by
  have hr := congrArg A.r h
  simp only [pl, add, smul, one, uE] at hr
  refine ⟨by grind, Classical.byContradiction fun hb => ?_⟩
  apply BN.uS_ne_zero (b - b') (by grind) false (List.ofFn S) hS
  show BN.smulL (b - b') (BN.uS (List.ofFn S)) = _
  rw [← vec_uE, List.length_ofFn, smulL_vec]
  have : (fun i => (b - b') * (uE S : A α n).v i) = fun i => 0 * (uE S : A α n).v i := by
    funext m
    have := congrArg (fun y => A.v y m) h
    simp only [pl, add, smul, one] at this; grind
  rw [this, ← smulL_vec, BN.smulL_zero, length_vec]

/-- Different sets of units give different planes: an element off the real line lies in the plane of at most one u_S. -/
theorem plane_unique {S S' : Fin n → Bool} {r r' κ κ' : α} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h : pl r κ (uE S : A α n) = pl r' κ' (uE S')) : S = S' := by
  have e : BN.smulL κ (BN.uS (List.ofFn S)) = BN.smulL κ' (BN.uS (List.ofFn S')) := by
    rw [← vec_uE, ← vec_uE, smulL_vec, smulL_vec]; congr 1; funext m
    have := congrArg (fun y => A.v y m) h
    simp only [pl, add, smul, one] at this; grind
  have := BN.planes_distinct κ κ' hκ hκ' false _ _ (by simp) e
  funext i; exact vec_inj this i

/-- The plane of u_S holds a w that is not a real number and has w² = ε. For ε = −1, 0, 1 the plane is ℂ, the dual numbers, or the
split numbers: it is span{1, w}. -/
def holds (t : α) (S : Fin n → Bool) (ε : α) : Prop :=
  ∃ p q : α, q ≠ 0 ∧ mulT t (pl p q (uE S : A α n)) (pl p q (uE S)) = smul ε one

/-- Which squares occur: ε = c²·(t²λ² − 4k) with c ≠ 0. -/
theorem holds_iff (h2 : (2 : α) ≠ 0) (t : α) {S : Fin n → Bool} (hS : some1 S) (ε : α) :
    holds t S ε ↔ ∃ c, c ≠ 0 ∧ c * c * discT t S = ε := by
  constructor
  · rintro ⟨p, q, hq, e⟩
    rw [pl_sqT] at e
    have e' : pl (p * p - q * q * kS S) (2 * p * q + q * q * (t * lS S)) (uE S : A α n) = pl ε 0 (uE S) := by
      rw [e]; apply A.ext'
      · simp only [pl, add, smul, one]; grind
      · intro m; simp only [pl, add, smul, one]; grind
    obtain ⟨h0, h1⟩ := pl_inj hS e'
    have h3 : 2 * p + q * (t * lS S) = 0 := by grind
    refine ⟨q * (2 : α)⁻¹, by grind, ?_⟩
    have i2 : (2 : α) * 2⁻¹ = 1 := by grind
    have hp : p = -(q * 2⁻¹ * (t * lS S)) := by grind
    rw [← h0, hp]; simp only [discT]; grind
  · rintro ⟨c, hc, e⟩
    refine ⟨c * -(t * lS S), c * 2, by grind, ?_⟩
    rw [pl_sqT, ← e]
    apply A.ext'
    · simp only [pl, add, smul, one, uE, discT]; grind
    · intro m; simp only [pl, add, smul, one]; grind

/-- **Dual ⟺ the discriminant is zero.** Any field with 2 ≠ 0. -/
theorem dual_iff (h2 : (2 : α) ≠ 0) (t : α) {S : Fin n → Bool} (hS : some1 S) : holds t S 0 ↔ discT t S = 0 := by
  rw [holds_iff h2 t hS]
  constructor
  · rintro ⟨c, hc, e⟩; grind
  · intro e; exact ⟨1, by grind, by rw [e]; grind⟩

end field

section order
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] {n : Nat}
open Lean.Grind

theorem two_ne : (2 : α) ≠ 0 := by have := OrderedRing.zero_lt_one (R := α); grind

theorem sq_pos {c : α} (hc : c ≠ 0) : 0 < c * c := by
  have h : (0 : α) ≤ c * c := by have := OrderedRing.sq_nonneg (a := c); grind
  have : c * c ≠ 0 := by grind
  grind

/-- With square roots, a positive d is one over a square: some c ≠ 0 has c²d = 1. -/
theorem unit_sq (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) {d : α} (hd : 0 < d) : ∃ c, c ≠ 0 ∧ c * c * d = 1 := by
  obtain ⟨c, _, e⟩ := hsqrt d (by grind)
  have hc : c ≠ 0 := by intro h; rw [h] at e; grind
  exact ⟨c⁻¹, by grind, by rw [← e]; grind⟩

/-- **Complex ⟺ the discriminant is negative** (⇐ needs square roots, as ℝ has). -/
theorem complex_iff (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (t : α) {S : Fin n → Bool} (hS : some1 S) :
    holds t S (-1) ↔ discT t S < 0 := by
  rw [holds_iff two_ne t hS]
  constructor
  · rintro ⟨c, hc, e⟩
    apply Classical.byContradiction; intro h
    have h0 : 0 ≤ discT t S := by grind
    have := OrderedRing.mul_nonneg (Std.le_of_lt (sq_pos hc)) h0
    have := OrderedRing.zero_lt_one (R := α)
    grind
  · intro h
    obtain ⟨c, hc, e⟩ := unit_sq hsqrt (d := -discT t S) (by grind)
    exact ⟨c, hc, by grind⟩

/-- **Split ⟺ the discriminant is positive.** -/
theorem split_iff (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (t : α) {S : Fin n → Bool} (hS : some1 S) :
    holds t S 1 ↔ 0 < discT t S := by
  rw [holds_iff two_ne t hS]
  constructor
  · rintro ⟨c, hc, e⟩
    apply Classical.byContradiction; intro h
    have h0 : 0 ≤ -discT t S := by grind
    have := OrderedRing.mul_nonneg (Std.le_of_lt (sq_pos hc)) h0
    have := OrderedRing.zero_lt_one (R := α)
    grind
  · intro h; exact unit_sq hsqrt h

/-! ### Odd and even k -/

/-- The number of units in S. -/
def card (S : Fin n → Bool) : Nat := (List.ofFn S).count true

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem lS_eq (S : Fin n → Bool) : (lS S : α) = if card S % 2 = 1 then 0 else 1 := by
  unfold lS card; rw [BN.par_eq]; split <;> grind

/-- **Odd k: complex at every t.** -/
theorem odd_complex (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (t : α) {S : Fin n → Bool} (hS : some1 S)
    (hk : card S % 2 = 1) : holds t S (-1) := by
  rw [complex_iff hsqrt t hS]
  have h := BN.cnt_pos (α := α) (List.ofFn S) hS
  have h0 : (lS S : α) = 0 := by rw [lS_eq]; simp [hk]
  have := OrderedRing.zero_lt_one (R := α)
  simp only [discT, h0, kS]; grind

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem disc_even (t : α) {S : Fin n → Bool} (hk : card S % 2 = 0) : discT t S = t * t - 4 * kS S := by
  have h0 : (lS S : α) = 1 := by rw [lS_eq]; simp [hk]
  simp only [discT, h0]; grind

/-- **Even k: complex below t² = 4k**, -/
theorem even_complex_iff (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (t : α) {S : Fin n → Bool} (hS : some1 S)
    (hk : card S % 2 = 0) : holds t S (-1) ↔ t * t < 4 * kS S := by
  rw [complex_iff hsqrt t hS, disc_even t hk]; constructor <;> intro h <;> grind
/-- **dual at t² = 4k** (no square roots needed), -/
theorem even_dual_iff (t : α) {S : Fin n → Bool} (hS : some1 S) (hk : card S % 2 = 0) : holds t S 0 ↔ t * t = 4 * kS S := by
  rw [dual_iff two_ne t hS, disc_even t hk]; constructor <;> intro h <;> grind
/-- **split above it.** -/
theorem even_split_iff (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (t : α) {S : Fin n → Bool} (hS : some1 S)
    (hk : card S % 2 = 0) : holds t S 1 ↔ 4 * kS S < t * t := by
  rw [split_iff hsqrt t hS, disc_even t hk]; constructor <;> intro h <;> grind

/-! ### All planes at once: t² < 8 -/

theorem two_le_cnt (S : List Bool) (hS : S.any id = true) (hk : S.count true % 2 = 0) : (2 : α) ≤ BN.cnt S := by
  induction S with
  | nil => simp at hS
  | cons s S ih =>
    cases s with
    | false => simp only [BN.cnt]; exact ih (by simpa using hS) (by simpa using hk)
    | true =>
      have h1 : S.any id = true := by
        apply Classical.byContradiction; intro h
        have h0 : S.count true = 0 := by
          apply List.count_eq_zero.2; intro hm
          exact h (List.any_eq_true.2 ⟨true, hm, rfl⟩)
        simp [h0] at hk
      have := BN.cnt_pos (α := α) S h1
      simp only [BN.cnt]; grind

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem cnt_none (n : Nat) : (BN.cnt (List.ofFn (fun _ : Fin n => false)) : α) = 0 ∧ (List.ofFn (fun _ : Fin n => false)).count true = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => rw [List.ofFn_succ]; simp only [BN.cnt]; exact ⟨ih.1, by simpa using ih.2⟩

/-- The two lowest units. -/
def low2 : Fin n → Bool := fun i => decide (i.val < 2)

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem low2_facts (hn : 2 ≤ n) : some1 (low2 (n := n)) ∧ card (low2 (n := n)) = 2 ∧ (kS (low2 (n := n)) : α) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : List.ofFn (low2 (n := m + 2)) = true :: true :: List.ofFn (fun _ : Fin m => false) := by
    rw [List.ofFn_succ, List.ofFn_succ]
    have : (fun i : Fin m => low2 (n := m + 2) i.succ.succ) = fun _ => false := by funext i; simp [low2]
    rw [this]; simp [low2]
  have h := cnt_none (α := α) m
  refine ⟨?_, ?_, ?_⟩
  · unfold some1; rw [e]; simp
  · unfold card; rw [e]; simp only [List.count_cons_self, h.2]
  · unfold kS; rw [e]; simp only [BN.cnt, h.1]; grind

/-- **All the planes are complex ⟺ t² < 8** (n ≥ 2). The pairs {a, b} are the first to turn. -/
theorem all_complex_iff (hn : 2 ≤ n) (hsqrt : ∀ b : α, 0 ≤ b → ∃ c, 0 ≤ c ∧ c * c = b) (t : α) :
    (∀ S : Fin n → Bool, some1 S → holds t S (-1)) ↔ t * t < 8 := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := low2_facts (α := α) hn
    have := (even_complex_iff hsqrt t h1 (by rw [h2])).1 (h _ h1)
    rw [h3] at this; grind
  · intro h S hS
    by_cases hk : card S % 2 = 1
    · exact odd_complex hsqrt t hS hk
    · have hk0 : card S % 2 = 0 := by omega
      rw [even_complex_iff hsqrt t hS hk0]
      have : (2 : α) ≤ kS S := two_le_cnt _ hS hk0
      grind

end order
end AN
