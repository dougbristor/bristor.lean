-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# All sign rules: the whole list, at every number of units (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after AllSigns.lean. Rules with any signs, 1 the identity (`mulC`):   e_a² = −1,   e_a e_b = s_ab e_b  (a ≠ b),   s_ab = ±1.

Let L be a linear onto map from a sign rule s to a sign rule s' with L(x²) = L(x)² (`SqMap`), and q_a the real part of L(e_a).

  * `one_family`         every q_a = 0, or exactly four are 0 and another one is not. With `all_zero` and `two_zeros` (AllSigns.lean) L is then known in full:
                         a signed renumbering of the units, or the map of the family K₄ + M (SignFamily.lean has one for every M)
  * `loses_product_iff`  L loses a product exactly in the second case
  * `below_five`         with at most four units, keeping squares is keeping products

Why. Take the operator J_x : y ↦ xy + yx and the number tr(J_x²), the trace form (`tf`). J is made from squares, so L keeps the trace form (`SqMap.tf_eq`). It is n − 9 at every
unit of every sign rule (`tf_unit`). Written out at the image L(e_a) = q + Σ u_d f_d with r terms, that says   Σ_{c≠d} s'_cd s'_dc u_c u_d = r − 1 + 4q².   Two things follow.
  2|xy| ≤ x² + y² gives r ≥ 5 when q ≠ 0 (`Col.cs`). And with signs ε such that no two units have ε_c s'_cd = ε_d s'_dc = −1 (`Good`), t = Σ ε_d u_d solves
  (t + 2q)² = q² + 2 − r (`Col.eqn`).   So q² ≥ 3 or q = 0 (`Col.big`), and q = 0 means that the image is one unit up to its sign (`Col.unit`).
Two units with q² ≥ 3 are antisymmetric to each other, up to flips (`Half.beat`). If at most one q_a is 0 on each side, that fixes the pull on the image of a unit under L⁻¹,
and it does not fit the equation for t unless every q_a is 0 (`Full.few`). Two or more real parts 0 are the case of AllSigns.lean.
-/

set_option linter.unusedSectionVars false

namespace AN
section trace
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- A linear map, written out from its values on 1 and on the units. -/
theorem expand1 {T : A α n → A α n} (ha : ∀ x y, T (add x y) = add (T x) (T y)) (hs : ∀ c x, T (smul c x) = smul c (T x)) (y : A α n) :
    T y = ⟨y.r * (T one).r + fsum (fun d => y.v d * (T (eU d)).r), fun m => y.r * (T one).v m + fsum (fun d => y.v d * (T (eU d)).v m)⟩ := by
  refine eq_on_units (M := fun y => ⟨y.r * (T one).r + fsum (fun d => y.v d * (T (eU d)).r), fun m => y.r * (T one).v m + fsum (fun d => y.v d * (T (eU d)).v m)⟩) ha hs ?_ ?_ ?_ ?_ y
  · intro x y; apply A.ext'
    · simp only [AN.add]; have : (fun d => (x.v d + y.v d) * (T (eU d)).r) = fun d => x.v d * (T (eU d)).r + y.v d * (T (eU d)).r := by funext d; grind
      rw [this, fsum_add]; grind
    · intro m; simp only [AN.add]
      have : (fun d => (x.v d + y.v d) * (T (eU d)).v m) = fun d => x.v d * (T (eU d)).v m + y.v d * (T (eU d)).v m := by funext d; grind
      rw [this, fsum_add]; grind
  · intro c x; apply A.ext'
    · simp only [AN.smul]; have : (fun d => c * x.v d * (T (eU d)).r) = fun d => c * (x.v d * (T (eU d)).r) := by funext d; grind
      rw [this, fsum_mul]; grind
    · intro m; simp only [AN.smul]; have : (fun d => c * x.v d * (T (eU d)).v m) = fun d => c * (x.v d * (T (eU d)).v m) := by funext d; grind
      rw [this, fsum_mul]; grind
  · apply A.ext'
    · simp only [one]; rw [fsum_zero _ (fun d => by grind)]; grind
    · intro m; simp only [one]; rw [fsum_zero _ (fun d => by grind)]; grind
  · intro b; apply A.ext'
    · simp only; rw [fsum_single _ b (fun d hd => by simp only [eU, dlS, ite_eq_right hd]; grind)]; simp [eU, dlS]; try grind
    · intro m; simp only; rw [fsum_single _ b (fun d hd => by simp only [eU, dlS, ite_eq_right hd]; grind)]; simp [eU, dlS]; try grind

/-- The trace of a linear map on the n + 1 coordinates. -/
def tr (T : A α n → A α n) : α := (T one).r + fsum (fun b => (T (eU b)).v b)

/-- tr(TU) = tr(UT). -/
theorem tr_comm {T U : A α n → A α n} (ta : ∀ x y, T (add x y) = add (T x) (T y)) (ts : ∀ c x, T (smul c x) = smul c (T x))
    (ua : ∀ x y, U (add x y) = add (U x) (U y)) (us : ∀ c x, U (smul c x) = smul c (U x)) :
    tr (fun x => T (U x)) = tr (fun x => U (T x)) := by
  have half : ∀ {T U : A α n → A α n}, (∀ x y, T (add x y) = add (T x) (T y)) → (∀ c x, T (smul c x) = smul c (T x)) →
      tr (fun x => T (U x)) = (U one).r * (T one).r + fsum (fun d => (U one).v d * (T (eU d)).r) +
        (fsum (fun b => (U (eU b)).r * (T one).v b) + fsum (fun b => fsum (fun d => (U (eU b)).v d * (T (eU d)).v b))) := by
    intro T U ta ts
    unfold tr; simp only; rw [expand1 ta ts (U one)]; simp only
    have : (fun b => (T (U (eU b))).v b) = fun b => (U (eU b)).r * (T one).v b + fsum (fun d => (U (eU b)).v d * (T (eU d)).v b) := by
      funext b; rw [expand1 ta ts (U (eU b))]
    rw [this, fsum_add]
  rw [half ta ts, half ua us, fsum_swap (fun b d => (U (eU b)).v d * (T (eU d)).v b)]
  have e1 : (fun d => (U one).v d * (T (eU d)).r) = fun d => (T (eU d)).r * (U one).v d := by funext d; grind
  have e2 : (fun d => (U (eU d)).r * (T one).v d) = fun d => (T one).v d * (U (eU d)).r := by funext d; grind
  have e3 : (fun j => fsum (fun i => (U (eU i)).v j * (T (eU j)).v i)) = fun b => fsum (fun d => (T (eU b)).v d * (U (eU d)).v b) := by
    funext j; congr 1; funext i; grind
  rw [e1, e2, e3]; grind

variable {s s' : Fin n → Fin n → α} {L M : A α n → A α n}

theorem J_add (s : Fin n → Fin n → α) (x y z : A α n) : J s x (add y z) = add (J s x y) (J s x z) := by
  unfold J; rw [mulC_add_left, mulC_add_right]; apply A.ext'
  · simp only [AN.add]; grind
  · intro m; simp only [AN.add]; grind
theorem J_smul (s : Fin n → Fin n → α) (x : A α n) (c : α) (y : A α n) : J s x (smul c y) = smul c (J s x y) := by
  unfold J; rw [mulC_smul_left, mulC_smul_right]; apply A.ext'
  · simp only [AN.add, AN.smul]; grind
  · intro m; simp only [AN.add, AN.smul]; grind

/-- The trace form of a rule: the trace of y ↦ x(xy + yx) + (xy + yx)x. -/
def tf (s : Fin n → Fin n → α) (x : A α n) : α := tr (fun y => J s x (J s x y))

/-- **A map that keeps squares keeps the trace form.** -/
theorem SqMap.tf_eq (H : SqMap s s' L) (K : SqMap s' s M) (ml : ∀ x, M (L x) = x) (lm : ∀ y, L (M y) = y) (x : A α n) : tf s x = tf s' (L x) := by
  have e : tf s x = tr (fun y => M ((fun z => L (J s x (J s x z))) y)) := by unfold tf; congr 1; funext y; exact (ml _).symm
  rw [e, tr_comm (T := M) (U := fun z => L (J s x (J s x z))) K.add K.smul (fun y z => by rw [J_add, J_add, H.add]) (fun c y => by rw [J_smul, J_smul, H.smul])]
  unfold tf; congr 1; funext y
  rw [H.J_eq, H.J_eq, lm]

/-- Σ s_cd s_dc y_c y_d over the pairs c ≠ d. -/
def rr (s : Fin n → Fin n → α) (v : Fin n → α) : α := fsum (fun d => fsum (fun c => if c = d then 0 else s c d * s d c * (v c * v d)))

/-- The trace form in coordinates. -/
theorem tf_coord (s : Fin n → Fin n → α) (y : A α n) :
    tf s y = 4 * (y.r * y.r) - 8 * fsum (fun a => y.v a * y.v a) + fsum (fun b => (2 * y.r + cross s y b) * (2 * y.r + cross s y b)) + rr s y.v := by
  unfold tf tr
  have h1 : (J s y (J s y one)).r = 4 * (y.r * y.r) - 4 * fsum (fun a => y.v a * y.v a) := by
    have : J s y one = AN.smul 2 y := by
      unfold J; rw [mulC_one_right, mulC_one_left]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
    rw [this, J_smul]; simp only [J, AN.smul, AN.add, mulC]; grind
  have h2 : ∀ b, (J s y (J s y (eU b))).v b = (2 * y.r + cross s y b) * (2 * y.r + cross s y b) + (-4) * (y.v b * y.v b) +
      fsum (fun c => if c = b then 0 else s c b * s b c * (y.v c * y.v b)) := by
    intro b
    have z1 : (J s y (eU b)).r = -2 * y.v b := by
      simp only [J, AN.add, mulC, eU]; rw [fsum_single _ b (fun i hi => by simp only [dlS, ite_eq_right hi]; grind), fsum_single _ b (fun i hi => by simp only [dlS, ite_eq_right hi]; grind)]
      simp [dlS]; grind
    have z2 : ∀ m, (J s y (eU b)).v m = if m = b then 2 * y.r + cross s y b else s b m * y.v m := by
      intro m; simp only [J, AN.add, mulC]; rw [cross_eU]
      by_cases h : m = b
      · subst h; simp [eU, dlS]; grind
      · have h' : ¬ b.val = m.val := fun k => h (Fin.ext k.symm)
        rw [ite_eq_right h', ite_eq_right h]; simp only [eU, dlS, ite_eq_right h]; grind
    have z3 : cross s (J s y (eU b)) b * y.v b = fsum (fun c => if c = b then 0 else s c b * s b c * (y.v c * y.v b)) := by
      have : cross s (J s y (eU b)) b = fsum (fun c => if c = b then 0 else s c b * s b c * y.v c) := by
        unfold cross; congr 1; funext c; rw [z2]
        by_cases h : c = b
        · simp [h]; try grind
        · have h' : ¬ c.val = b.val := fun k => h (Fin.ext k)
          rw [ite_eq_right h', ite_eq_right h, ite_eq_right h]; grind
      rw [this]; have : ∀ t u : α, t * u = u * t := fun t u => by grind
      rw [this, ← fsum_mul]; congr 1; funext c; by_cases h : c = b
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right h]; grind
    rw [← z3]
    have z4 := z2 b; simp only [ite_true] at z4
    have : (J s y (J s y (eU b))).v b = 2 * (y.r * (J s y (eU b)).v b) + 2 * (y.v b * (J s y (eU b)).r) + (J s y (eU b)).v b * cross s y b + y.v b * cross s (J s y (eU b)) b := by
      generalize J s y (eU b) = z; simp only [J, AN.add, mulC]; grind
    rw [this, z4, z1]; grind
  have h2' : (fun b => (J s y (J s y (eU b))).v b) = _ := funext h2
  rw [h1, h2', fsum_add, fsum_add, fsum_mul]; unfold rr; grind
end trace

section column
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s : Fin n → Fin n → α} {u ε : Fin n → α} {q : α}
open Lean.Grind

/-- A double sum without its diagonal. -/
theorem fsum_off (G : Fin n → Fin n → α) : fsum (fun d => fsum (fun c => if c = d then 0 else G c d)) = fsum (fun d => fsum (fun c => G c d)) - fsum (fun d => G d d) := by
  have : (fun d => fsum (fun c => G c d)) = fun d => fsum (fun c => if c = d then 0 else G c d) + G d d := by funext d; rw [fsum_split _ d]; grind
  rw [this, fsum_add]; grind

theorem fsum_prod (f g : Fin n → α) : fsum (fun d => fsum (fun c => f c * g d)) = fsum f * fsum g := by
  have : (fun d => fsum (fun c => f c * g d)) = fun d => fsum f * g d := by
    funext d; have : (fun c => f c * g d) = fun c => g d * f c := by funext c; grind
    rw [this, fsum_mul]; grind
  rw [this, fsum_mul]

theorem fsum_mono {f g : Fin n → α} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  have a := fsum_nn (fun i => g i + (-1) * f i) (fun i => by have := h i; grind)
  rw [fsum_add, fsum_mul] at a; grind

/-- How many entries of a column are not 0. -/
noncomputable def nz (u : Fin n → α) : α := fsum (fun d => 1 - ind (u d))

theorem ind01 (x : α) : ind x = 0 ∨ ind x = 1 := by
  by_cases h : x = 0
  · exact Or.inr (ind_z h)
  · exact Or.inl (ind_n h)

/-- One image L(e_a) = q + Σ u_d f_d in the target rule s: where u_d ≠ 0 the other units of the image pull f_d to −2q. -/
structure Col (s : Fin n → Fin n → α) (q : α) (u : Fin n → α) : Prop where
  sgn : ∀ c d, c ≠ d → s c d * s c d = 1
  one : fsum (fun d => u d * u d) = 1 + q * q
  inn : ∀ d, u d ≠ 0 → 2 * q + fsum (fun c => (if c.val = d.val then 0 else s c d) * u c) = 0
  tf : rr s u = nz u - 1 + 4 * (q * q)

/-- Signs ε for which no two units both have −: flips that turn the rule into one without a (−,−) pair. -/
def Good (s : Fin n → Fin n → α) (ε : Fin n → α) : Prop := (∀ d, ε d * ε d = 1) ∧ ∀ c d, c ≠ d → (1 - ε c * s c d) * (1 - ε d * s d c) = 0

theorem Col.pull (m : Col s q u) (ε : Fin n → α) :
    fsum (fun d => fsum (fun c => if c = d then 0 else s c d * (u c * (ε d * u d)))) = -(2 * q * fsum (fun d => ε d * u d)) := by
  have : (fun d => fsum (fun c => if c = d then 0 else s c d * (u c * (ε d * u d)))) = fun d => -(2 * q) * (ε d * u d) := by
    funext d
    have e : fsum (fun c => if c = d then 0 else s c d * (u c * (ε d * u d))) = (ε d * u d) * fsum (fun c => (if c.val = d.val then 0 else s c d) * u c) := by
      rw [← fsum_mul]; congr 1; funext c; by_cases h : c = d
      · simp [h]; try grind
      · have h' : ¬ c.val = d.val := fun k => h (Fin.ext k)
        rw [ite_eq_right h, ite_eq_right h']; grind
    rw [e]; by_cases h : u d = 0
    · rw [h]; grind
    · have := m.inn d h; grind
  rw [this, fsum_mul]; grind

/-- **The column equation:** with t = Σ ε_d u_d and r entries that are not 0, (t + 2q)² = q² + 2 − r. -/
theorem Col.eqn (m : Col s q u) (g : Good s ε) : (fsum (fun d => ε d * u d) + 2 * q) * (fsum (fun d => ε d * u d) + 2 * q) = q * q + 2 - nz u := by
  have p := m.pull ε
  have p' : fsum (fun d => fsum (fun c => if c = d then 0 else s d c * (u d * (ε c * u c)))) = -(2 * q * fsum (fun d => ε d * u d)) := by
    rw [← p, fsum_swap]; congr 1; funext i; congr 1; funext j; by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have o := fsum_off (fun c d => (ε c * u c) * (ε d * u d)); rw [fsum_prod] at o
  have dg : (fun d => (ε d * u d) * (ε d * u d)) = fun d => u d * u d := by funext d; have := g.1 d; grind
  rw [dg, m.one] at o
  have all : fsum (fun d => fsum (fun c => if c = d then 0 else (ε c * u c) * (ε d * u d))) - fsum (fun d => fsum (fun c => if c = d then 0 else s c d * (u c * (ε d * u d))))
      - fsum (fun d => fsum (fun c => if c = d then 0 else s d c * (u d * (ε c * u c)))) + rr s u = 0 := by
    have : ∀ w x y z : Fin n → Fin n → α, fsum (fun d => fsum (w d)) - fsum (fun d => fsum (x d)) - fsum (fun d => fsum (y d)) + fsum (fun d => fsum (z d)) =
        fsum (fun d => fsum (fun c => w d c + (-1) * x d c + (-1) * y d c + z d c)) := by
      intro w x y z
      have : (fun d => fsum (fun c => w d c + (-1) * x d c + (-1) * y d c + z d c)) = fun d => fsum (w d) + (-1) * fsum (x d) + (-1) * fsum (y d) + fsum (z d) := by
        funext d; rw [fsum_add, fsum_add, fsum_add, fsum_mul, fsum_mul]
      rw [this, fsum_add, fsum_add, fsum_add, fsum_mul, fsum_mul]; grind
    unfold rr; rw [this]
    refine fsum_zero _ (fun d => fsum_zero _ (fun c => ?_))
    by_cases h : c = d
    · simp [h]; try grind
    · simp only [ite_eq_right h]
      have k := g.2 c d h; have ec := g.1 c; have ed := g.1 d
      have : ε c * ε d * ((1 - ε c * s c d) * (1 - ε d * s d c)) * (u c * u d) = 0 := by rw [k]; grind
      have : (ε c * ε d - (ε c * ε c) * ε d * s c d - ε c * (ε d * ε d) * s d c + (ε c * ε c) * (ε d * ε d) * (s c d * s d c)) * (u c * u d) = 0 := by grind
      rw [ec, ed] at this; grind
  rw [o, p, p', m.tf] at all; grind

/-- By 2|xy| ≤ x² + y² over the pairs of entries that are not 0. -/
theorem Col.cs (m : Col s q u) : rr s u ≤ (nz u - 1) * (1 + q * q) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  let k : Fin n → α := fun d => 1 - ind (u d)
  have o1 := fsum_off (fun c d => (u c * u c) * k d); rw [fsum_prod (fun c => u c * u c) k] at o1
  have o2 := fsum_off (fun c d => k c * (u d * u d)); rw [fsum_prod k (fun d => u d * u d)] at o2
  have dg : (fun d => (u d * u d) * k d) = fun d => u d * u d := by
    funext d; show u d * u d * (1 - ind (u d)) = _; by_cases h : u d = 0
    · rw [h]; grind
    · rw [ind_n h]; grind
  have dg' : (fun d => k d * (u d * u d)) = fun d => u d * u d := by rw [← dg]; funext d; grind
  rw [dg] at o1; rw [dg'] at o2
  have le : fsum (fun d => fsum (fun c => 2 * (if c = d then 0 else s c d * s d c * (u c * u d)))) ≤
      fsum (fun d => fsum (fun c => (if c = d then 0 else (u c * u c) * k d) + (if c = d then 0 else k c * (u d * u d)))) := by
    refine fsum_mono (fun d => fsum_mono (fun c => ?_))
    by_cases h : c = d
    · simp [h]; try grind
    · simp only [ite_eq_right h]
      show 2 * (s c d * s d c * (u c * u d)) ≤ u c * u c * (1 - ind (u d)) + (1 - ind (u c)) * (u d * u d)
      by_cases hc : u c = 0
      · rw [hc, ind_z rfl]; grind
      · by_cases hd : u d = 0
        · rw [hd, ind_z rfl]; grind
        · rw [ind_n hc, ind_n hd]
          have a := m.sgn c d h; have b := m.sgn d c (Ne.symm h)
          have : (u c - s c d * s d c * u d) * (u c - s c d * s d c * u d) = u c * u c - 2 * (s c d * s d c * (u c * u d)) + (s c d * s c d) * (s d c * s d c) * (u d * u d) := by grind
          rw [a, b] at this
          have := OrderedRing.sq_nonneg (a := u c - s c d * s d c * u d); grind
  have e1 : fsum (fun d => fsum (fun c => 2 * (if c = d then 0 else s c d * s d c * (u c * u d)))) = 2 * rr s u := by
    unfold rr; rw [← fsum_mul]; congr 1; funext d; rw [fsum_mul]
  have e2 : fsum (fun d => fsum (fun c => (if c = d then 0 else (u c * u c) * k d) + (if c = d then 0 else k c * (u d * u d)))) =
      fsum (fun d => fsum (fun c => if c = d then 0 else (u c * u c) * k d)) + fsum (fun d => fsum (fun c => if c = d then 0 else k c * (u d * u d))) := by
    rw [← fsum_add]; congr 1; funext d; rw [fsum_add]
  rw [e1, e2, o1, o2, m.one] at le
  have : fsum k = nz u := rfl
  rw [this] at le; grind

/-- **A real part that is not 0 has q² ≥ 3.** -/
theorem Col.big (m : Col s q u) (g : Good s ε) (h : q ≠ 0) : 3 ≤ q * q := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have c := m.cs; rw [m.tf] at c
  have e := m.eqn g
  have p := sq_pos h
  have five : 5 ≤ nz u := by
    apply Classical.byContradiction; intro k
    have k : 0 < 5 - nz u := by grind
    have := OrderedRing.mul_pos k p
    grind
  have := OrderedRing.sq_nonneg (a := fsum (fun d => ε d * u d) + 2 * q)
  grind

/-- **A real part 0:** the image is one unit, up to its sign. -/
theorem Col.unit (m : Col s q u) (g : Good s ε) (h : q = 0) : ∃ d, u d * u d = 1 ∧ ∀ e, e ≠ d → u e = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have e := m.eqn g; rw [h] at e
  have two : nz u ≤ 2 := by have := OrderedRing.sq_nonneg (a := fsum (fun d => ε d * u d) + 2 * 0); grind
  have o := m.one; rw [h] at o
  obtain ⟨d, hd⟩ := fsum_ne (fun d => u d * u d) (by rw [o]; grind)
  have hd : u d ≠ 0 := by intro k; simp only [k] at hd; grind
  have rest : ∀ e, e ≠ d → u e = 0 := by
    intro e he; apply Classical.byContradiction; intro hz
    -- a third entry would make r ≥ 3
    have third : ∀ c, c ≠ d → c ≠ e → u c = 0 := by
      intro c c1 c2; apply Classical.byContradiction; intro hc
      have a : nz u = (1 - ind (u d)) + fsum (fun k => if k = d then 0 else 1 - ind (u k)) := fsum_split _ d
      have b := fsum_ge2 (fun k => if k = d then 0 else 1 - ind (u k)) (fun i => by
        by_cases k : i = d
        · simp [k]; try grind
        · simp only [ite_eq_right k]; rcases ind01 (u i) with j | j <;> rw [j] <;> grind) (Ne.symm c2)
      simp only [ite_eq_right he, ite_eq_right c1, ind_n hz, ind_n hc] at b
      rw [ind_n hd] at a; grind
    have i := m.inn d hd
    rw [fsum_single _ e (fun c hc => by
      by_cases k : c = d
      · simp [k]; try grind
      · rw [third c k hc]; grind), ite_eq_right (fun k => he (Fin.ext k)), h] at i
    have sg := m.sgn e d he
    have : s e d ≠ 0 := ne_of_sq sg
    exact hz ((nzd _ _ (show s e d * u e = 0 by grind)).resolve_left this)
  rw [fsum_single _ d (fun e he => by rw [rest e he]; grind)] at o
  exact ⟨d, by rw [o]; grind, rest⟩
end column

section main
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

open Classical in
/-- The sign of x, + at 0. -/
noncomputable def sn (x : α) : α := if 0 ≤ x then 1 else -1

theorem sn_sq (x : α) : sn x * sn x = 1 := by unfold sn; split <;> grind
theorem sn_nn (x : α) : 0 ≤ sn x * x := by unfold sn; split <;> grind
theorem sn_abs (x : α) : (sn x * x) * (sn x * x) = x * x := by have := sn_sq x; grind

theorem pm {x : α} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  rcases nzd (x - 1) (x + 1) (by grind) with k | k
  · left; grind
  · right; grind

/-- Two units a, b: with the signs of q_a and q_b taken out, not both rules are −, unless q_a = q_b = 0. -/
theorem Half.good (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) (h : ¬ (q a = 0 ∧ q b = 0)) : (1 - sn (q a) * s a b) * (1 - sn (q b) * s b a) = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have ea := sn_sq (q a); have eb := sn_sq (q b); have na := sn_nn (q a); have nb := sn_nn (q b)
  have sa := m.sgn a b e; have sb := m.sgn b a (Ne.symm e)
  rcases pm (show (sn (q a) * s a b) * (sn (q a) * s a b) = 1 by grind) with k | k
  · rw [k]; grind
  · rcases pm (show (sn (q b) * s b a) * (sn (q b) * s b a) = 1 by grind) with k' | k'
    · rw [k']; grind
    · exfalso; apply h
      have ka : s a b = -sn (q a) := by grind
      have kb : s b a = -sn (q b) := by grind
      have w := fsum_nn (fun d => -(s a b * s b a) * (N d a * N d b)) (m.nn e); rw [fsum_mul] at w
      have t := m.two a b e; rw [ka, kb] at w t
      generalize fsum (fun d => N d a * N d b) = P at w t
      -- −ε_a ε_b · 2P = −(2 A_a A_b + A_a + A_b), A = |q|
      have r : -(-sn (q a) * -sn (q b)) * P * 2 = -(2 * ((sn (q a) * q a) * (sn (q b) * q b)) + (sn (q b) * sn (q b)) * (sn (q a) * q a) + (sn (q a) * sn (q a)) * (sn (q b) * q b)) := by grind
      rw [ea, eb] at r
      have pr := OrderedRing.mul_nonneg na nb
      have za : sn (q a) * q a = 0 := by grind
      have zb : sn (q b) * q b = 0 := by grind
      exact ⟨(nzd _ _ za).resolve_left (ne_of_sq ea), (nzd _ _ zb).resolve_left (ne_of_sq eb)⟩

/-- Two units with q² ≥ 3 on both: the rule is antisymmetric between them, with the signs taken out. -/
theorem Half.beat (m : Half s s' q N) {a b : Fin n} (e : a ≠ b) (ha : 3 ≤ q a * q a) (hb : 3 ≤ q b * q b) : sn (q a) * s a b + sn (q b) * s b a = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have ea := sn_sq (q a); have eb := sn_sq (q b); have na := sn_nn (q a); have nb := sn_nn (q b)
  have qa := sn_abs (q a); have qb := sn_abs (q b)
  have sa := m.sgn a b e; have sb := m.sgn b a (Ne.symm e)
  have g := m.good e (by intro k; rw [k.1] at ha; grind)
  rcases pm (show (sn (q a) * s a b) * (sn (q a) * s a b) = 1 by grind) with k | k
  · rcases pm (show (sn (q b) * s b a) * (sn (q b) * s b a) = 1 by grind) with k' | k'
    · exfalso
      have ka : s a b = sn (q a) := by grind
      have kb : s b a = sn (q b) := by grind
      have w := fsum_nn (fun d => -(s a b * s b a) * (N d a * N d b)) (m.nn e); rw [fsum_mul] at w
      have t := m.two a b e; rw [ka, kb] at w t
      generalize fsum (fun d => N d a * N d b) = P at w t
      have r : -(sn (q a) * sn (q b)) * P * 2 = -(2 * ((sn (q a) * q a) * (sn (q b) * q b))) + (sn (q b) * sn (q b)) * (sn (q a) * q a) + (sn (q a) * sn (q a)) * (sn (q b) * q b) := by grind
      rw [ea, eb] at r
      generalize sn (q a) * q a = A at *
      generalize sn (q b) * q b = B at *
      have a1 : 1 < A := by
        apply Classical.byContradiction; intro z; have z : 0 ≤ 1 - A := by grind
        have := OrderedRing.mul_nonneg z na; grind
      have b1 : 1 < B := by
        apply Classical.byContradiction; intro z; have z : 0 ≤ 1 - B := by grind
        have := OrderedRing.mul_nonneg z nb; grind
      have p1 := OrderedRing.mul_pos (show 0 < A - 1 by grind) (show 0 < B by grind)
      have p2 := OrderedRing.mul_pos (show 0 < B - 1 by grind) (show 0 < A by grind)
      grind
    · rw [k, k']; grind
  · rw [k] at g
    have : 1 - sn (q b) * s b a = 0 := (nzd _ _ g).resolve_left (by grind)
    rw [k]; grind

/-- L and its inverse, with the equations of their columns. -/
structure Full (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (X : Fin n → Fin n → α) : Prop where
  m : Mat s s' q N q' X
  c : ∀ a, Col s' (q a) (fun d => N d a)
  c' : ∀ d, Col s (q' d) (fun a => X a d)

theorem Full.symm (f : Full s s' q N q' X) : Full s' s q' X q N := ⟨f.m.symm, f.c', f.c⟩

/-- Small steps of `Full.few`, kept apart so that each is quick to check. -/
theorem few_back {x y Q P : α} (hx : x * x = 1) (w : 0 ≤ -(x * y) * P) (t : 2 * P = -(x * Q)) : 0 ≤ y * Q := by
  have : 2 * (-(x * y) * P) = (x * x) * (y * Q) := by
    have : 2 * (-(x * y) * P) = -(x * y) * (2 * P) := by grind
    rw [this, t]; grind
  rw [hx] at this; grind

/-- t(x + p) = 1 with x = ±1 is impossible: with m = −tp the column equation gives (m − 1)² + 12 ≤ 0. -/
theorem few_last {x t p r : α} (hx : x * x = 1) (k : t * (x + p) = 1) (e : (t + 2 * p) * (t + 2 * p) = p * p + 2 - r) (h5 : 5 ≤ r) (h3 : 3 ≤ p * p) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have a : t * x = 1 - t * p := by grind
  have b : t * t = (1 - t * p) * (1 - t * p) := by
    have c : (t * x) * (t * x) = (t * t) * (x * x) := by grind
    rw [hx, a] at c; grind
  have := OrderedRing.sq_nonneg (a := -(t * p) - 1)
  grind
end main
end AN

namespace AN
section main
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- **At most one real part 0 on each side: then every real part is 0.** -/
theorem Full.few (f : Full s s' q N q' X) (o : ∀ a b, a ≠ b → ¬ (q a = 0 ∧ q b = 0)) (o' : ∀ a b, a ≠ b → ¬ (q' a = 0 ∧ q' b = 0)) (b : Fin n) : q b = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  apply Classical.byContradiction; intro qb
  have g : Good s (fun a => sn (q a)) := ⟨fun a => sn_sq _, fun a b e => f.m.h.good e (o a b e)⟩
  have g' : Good s' (fun a => sn (q' a)) := ⟨fun a => sn_sq _, fun a b e => f.m.h'.good e (o' a b e)⟩
  have big : ∀ a, q a ≠ 0 → 3 ≤ q a * q a := fun a h => (f.c a).big g' h
  -- some q'_d is not 0
  have ex : ∃ d, q' d ≠ 0 := by
    apply Classical.byContradiction; intro no
    have z := f.m.z b
    rw [fsum_zero _ (fun d => by rw [Classical.byContradiction (fun k => no ⟨d, k⟩)]; grind)] at z
    exact qb (by grind)
  obtain ⟨d, hd⟩ := ex
  have c := f.c' d
  have bd := c.big g hd
  have eq := c.eqn g
  have pull := c.pull (fun a => sn (q a))
  have r0 : 0 ≤ nz (fun a => X a d) := fsum_nn _ (fun i => by rcases ind01 (X i d) with j | j <;> rw [j] <;> grind)
  have five : 5 ≤ nz (fun a => X a d) := by
    have cs := c.cs; rw [c.tf] at cs; have p := sq_pos hd
    apply Classical.byContradiction; intro k
    have := OrderedRing.mul_pos (show 0 < 5 - nz (fun a => X a d) by grind) p
    grind
  let Y : Fin n → α := fun a => sn (q a) * X a d
  -- the pull, with each pair taken twice
  let H : Fin n → Fin n → α := fun b a => if b = a then 0 else (sn (q b) * s b a + sn (q a) * s a b) * (Y b * Y a)
  have dbl : fsum (fun a => fsum (fun b => H b a)) = -(4 * q' d * fsum Y) := by
    have e : fsum (fun a => fsum (fun b => H b a)) = fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (X b d * (sn (q a) * X a d)))) +
        fsum (fun a => fsum (fun b => if a = b then 0 else s a b * (X a d * (sn (q b) * X b d)))) := by
      rw [← fsum_add]; congr 1; funext a; rw [← fsum_add]; congr 1; funext b
      show (if b = a then 0 else (sn (q b) * s b a + sn (q a) * s a b) * ((sn (q b) * X b d) * (sn (q a) * X a d))) = _
      by_cases h : b = a
      · simp [h]; try grind
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Ne.symm h)]
        have ea := sn_sq (q a); have eb := sn_sq (q b)
        have : (sn (q b) * s b a + sn (q a) * s a b) * ((sn (q b) * X b d) * (sn (q a) * X a d)) =
          (sn (q b) * sn (q b)) * (s b a * (X b d * (sn (q a) * X a d))) + (sn (q a) * sn (q a)) * (s a b * (X a d * (sn (q b) * X b d))) := by grind
        rw [this, ea, eb]; grind
    rw [e, fsum_swap (fun a b => if a = b then 0 else s a b * (X a d * (sn (q b) * X b d))), pull]
    show _ = -(4 * q' d * fsum (fun a => sn (q a) * X a d)); grind
  have t0 : fsum Y ≠ 0 := by
    intro k; have k : fsum (fun a => sn (q a) * X a d) = 0 := k
    rw [k] at eq; grind
  have eq : (fsum Y + 2 * q' d) * (fsum Y + 2 * q' d) = q' d * q' d + 2 - nz (fun a => X a d) := eq
  have van : ∀ a b, q a ≠ 0 → q b ≠ 0 → H b a = 0 := by
    intro a b ha hb; show (if b = a then 0 else _) = 0; by_cases h : b = a
    · rw [h]; simp
    · rw [ite_eq_right h, f.m.h.beat h (big b hb) (big a ha)]; grind
  by_cases z : ∃ a₀, q a₀ = 0
  · obtain ⟨a₀, h0⟩ := z
    have nz0 : ∀ a, a ≠ a₀ → q a ≠ 0 := fun a h k => o a a₀ h ⟨k, h0⟩
    have s0 : sn (q a₀) = 1 := by rw [h0]; unfold sn; exact ite_eq_left (by grind)
    -- L(e_a₀) = ± one unit f_d₀
    obtain ⟨d₀, u1, u0⟩ := (f.c a₀).unit g' h0
    have two : ∀ b, b ≠ a₀ → 2 * (N d₀ a₀ * N d₀ b) = -(s a₀ b * q b) := by
      intro b hb; have t := f.m.h.two a₀ b (Ne.symm hb)
      rw [fsum_single _ d₀ (fun e he => by rw [u0 e he]; grind), h0] at t; grind
    have full : ∀ b, b ≠ a₀ → N d₀ b ≠ 0 := by
      intro b hb k; have t := two b hb; rw [k] at t
      exact nz0 b hb ((nzd _ _ (show s a₀ b * q b = 0 by grind)).resolve_left (f.m.h.sne (Ne.symm hb)))
    -- the unit a₀ has one sign towards the others, and they have + towards it
    have back : ∀ b, b ≠ a₀ → sn (q b) * s b a₀ = 1 := by
      intro b hb
      have w := f.m.h.nn (Ne.symm hb) d₀; have t := two b hb
      have sa := f.m.h.sgn a₀ b (Ne.symm hb); have sb := f.m.h.sgn b a₀ hb; have eb := sn_sq (q b); have nb := sn_nn (q b)
      have pos := few_back sa w t
      rcases pm (show (sn (q b) * s b a₀) * (sn (q b) * s b a₀) = 1 by grind) with k | k
      · exact k
      · exfalso; have : s b a₀ = -sn (q b) := by grind
        rw [this] at pos
        have : sn (q b) * q b = 0 := by grind
        exact nz0 b hb ((nzd _ _ this).resolve_left (ne_of_sq eb))
    have const : ∀ b c, b ≠ a₀ → c ≠ a₀ → s a₀ b = s a₀ c := by
      intro b c hb hc
      by_cases e : b = c
      · rw [e]
      have z := f.m.h.size (full b hb) (full c hc); have r := f.m.h.row d₀ b c e (full b hb) (full c hc)
      have an := f.m.h.beat e (big b (nz0 b hb)) (big c (nz0 c hc))
      have tb := two b hb; have tc := two c hc
      have eb := sn_sq (q b); have ec := sn_sq (q c); have nb := sn_nn (q b); have nc := sn_nn (q c)
      have sb := f.m.h.sgn a₀ b (Ne.symm hb); have sc := f.m.h.sgn a₀ c (Ne.symm hc); have sbc := f.m.h.sgn b c e
      -- |q_b| = |q_c|
      have qq : q b * q b = q c * q c := by
        have x1 : (s a₀ b * s a₀ b) * (q b * q b) = 4 * ((N d₀ a₀ * N d₀ a₀) * (N d₀ b * N d₀ b)) := by
          have : (2 * (N d₀ a₀ * N d₀ b)) * (2 * (N d₀ a₀ * N d₀ b)) = (s a₀ b * q b) * (s a₀ b * q b) := by rw [tb]; grind
          grind
        have x2 : (s a₀ c * s a₀ c) * (q c * q c) = 4 * ((N d₀ a₀ * N d₀ a₀) * (N d₀ c * N d₀ c)) := by
          have : (2 * (N d₀ a₀ * N d₀ c)) * (2 * (N d₀ a₀ * N d₀ c)) = (s a₀ c * q c) * (s a₀ c * q c) := by rw [tc]; grind
          grind
        rw [sb] at x1; rw [sc] at x2; rw [z] at x1; grind
      have ab : sn (q b) * q b = sn (q c) * q c := by
        rcases nzd (sn (q b) * q b - sn (q c) * q c) (sn (q b) * q b + sn (q c) * q c) (by have := sn_abs (q b); have := sn_abs (q c); grind) with k | k
        · grind
        · have : sn (q b) * q b = 0 := by grind
          exact absurd ((nzd _ _ this).resolve_left (ne_of_sq eb)) (nz0 b hb)
      have ne : sn (q b) * q b ≠ 0 := fun k => nz0 b hb ((nzd _ _ k).resolve_left (ne_of_sq eb))
      -- s_bc σ_c q_c = −s_cb σ_b q_b, and s_cb = −ε_b ε_c s_bc
      have r1 : s b c * (s a₀ c * q c) = -(s c b * (s a₀ b * q b)) := by
        have : s b c * (2 * (N d₀ a₀ * N d₀ c)) = -(s c b * (2 * (N d₀ a₀ * N d₀ b))) := by
          have : s b c * (2 * (N d₀ a₀ * N d₀ c)) = 2 * N d₀ a₀ * (s b c * N d₀ c) := by grind
          rw [this, r]; grind
        rw [tb, tc] at this; grind
      have cb : s c b = -(sn (q b) * sn (q c) * s b c) := by
        have : sn (q c) * (sn (q b) * s b c + sn (q c) * s c b) = 0 := by rw [an]; grind
        have : (sn (q c) * sn (q c)) * s c b = -(sn (q b) * sn (q c) * s b c) := by grind
        rw [ec] at this; grind
      rw [cb] at r1
      have r2 : s b c * (sn (q c) * (s a₀ c * (sn (q c) * q c) - s a₀ b * (sn (q b) * q b))) = 0 := by
        have : s b c * (sn (q c) * (s a₀ c * (sn (q c) * q c) - s a₀ b * (sn (q b) * q b))) = (sn (q c) * sn (q c)) * (s b c * (s a₀ c * q c)) - sn (q b) * sn (q c) * s b c * (s a₀ b * q b) := by grind
        rw [this, ec]; grind
      have r3 := (nzd _ _ ((nzd _ _ r2).resolve_left (ne_of_sq sbc))).resolve_left (ne_of_sq ec)
      rw [← ab] at r3
      have := (nzd _ _ (show (s a₀ c - s a₀ b) * (sn (q b) * q b) = 0 by grind)).resolve_right ne
      grind
    -- so the doubled pull is 2(1 + η) Y₀ (t − Y₀)
    have key : ∀ η : α, (∀ b, b ≠ a₀ → s a₀ b = η) → 2 * ((1 + η) * (Y a₀ * (fsum Y - Y a₀))) = -(4 * q' d * fsum Y) := by
      intro η hη
      rw [← dbl]
      have sp := fsum_split Y a₀
      have rest : fsum (fun k => if k = a₀ then 0 else Y k) = fsum Y - Y a₀ := by grind
      have c0 : fsum (fun b => H b a₀) = (1 + η) * Y a₀ * (fsum Y - Y a₀) := by
        rw [← rest, ← fsum_mul]; congr 1; funext b
        show (if b = a₀ then 0 else (sn (q b) * s b a₀ + sn (q a₀) * s a₀ b) * (Y b * Y a₀)) = _
        by_cases h : b = a₀
        · simp [h]; try grind
        · rw [ite_eq_right h, ite_eq_right h, back b h, s0, hη b h]; grind
      have c1 : fsum (fun k => if k = a₀ then 0 else fsum (fun b => H b k)) = (1 + η) * Y a₀ * (fsum Y - Y a₀) := by
        rw [← rest, ← fsum_mul]; congr 1; funext a
        by_cases h : a = a₀
        · simp [h]; try grind
        · rw [ite_eq_right h, ite_eq_right h, fsum_single _ a₀ (fun b hb => van a b (nz0 a h) (nz0 b hb))]
          show (if a₀ = a then 0 else (sn (q a₀) * s a₀ a + sn (q a) * s a a₀) * (Y a₀ * Y a)) = _
          rw [ite_eq_right (Ne.symm h), back a h, s0, hη a h]; grind
      rw [fsum_split (fun a => fsum (fun b => H b a)) a₀, c0, c1]; grind
    have ba : b ≠ a₀ := fun k => qb (by rw [k]; exact h0)
    have k := key (s a₀ b) (fun c hc => const c b hc ba)
    -- Y₀² is 0 or 1
    have y0 : X a₀ d = 0 ∨ X a₀ d * X a₀ d = 1 := by
      by_cases z : X a₀ d = 0
      · exact Or.inl z
      · right
        have i := f.m.i a₀ a₀; rw [fsum_single _ d₀ (fun e he => by rw [u0 e he]; grind)] at i; simp only [ite_true] at i
        have nx : X a₀ d₀ ≠ 0 := by intro z; rw [z] at i; grind
        rw [f.m.h'.size z nx]
        have : (N d₀ a₀ * X a₀ d₀) * (N d₀ a₀ * X a₀ d₀) = (N d₀ a₀ * N d₀ a₀) * (X a₀ d₀ * X a₀ d₀) := by grind
        rw [i, u1] at this; grind
    have Y0 : Y a₀ = X a₀ d := by show sn (q a₀) * X a₀ d = X a₀ d; rw [s0]; grind
    rw [Y0] at k
    have zero_case : ¬ (4 * q' d * fsum Y = 0) := fun k => t0 ((nzd _ _ k).resolve_left (by intro j; exact hd (by grind)))
    rcases pm (f.m.h.sgn a₀ b (Ne.symm ba)) with η | η
    · rw [η] at k
      rcases y0 with y | y
      · rw [y] at k; exact zero_case (by grind)
      · -- t (x₀ + q') = 1, but t and q' have opposite signs and |q'| > 1
        have k1 : fsum Y * (X a₀ d + q' d) = 1 := by grind
        exact few_last y k1 eq five bd
    · rw [η] at k; exact zero_case (by grind)
  · have z : ∀ a, q a ≠ 0 := fun a k => z ⟨a, k⟩
    rw [fsum_zero _ (fun a => fsum_zero _ (fun b => van a b (z a) (z b)))] at dbl
    exact t0 ((nzd _ _ (show (4 * q' d) * fsum Y = 0 by grind)).resolve_left (by intro k; exact hd (by grind)))
end main
end AN

namespace AN
section final
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s s' : Fin n → Fin n → α} {L M : A α n → A α n}
open Lean.Grind

/-- The trace form at a unit is n − 9. -/
theorem tf_unit (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (a : Fin n) : tf s (eU a) = fsum (fun _ : Fin n => (1 : α)) - 9 := by
  rw [tf_coord]
  have e1 : fsum (fun k => (eU a : A α n).v k * (eU a : A α n).v k) = 1 := by
    rw [fsum_single _ a (fun i hi => by simp only [eU, dlS, ite_eq_right hi]; grind)]; simp [eU, dlS]; try grind
  have e2 : fsum (fun b => (2 * (eU a : A α n).r + cross s (eU a) b) * (2 * (eU a : A α n).r + cross s (eU a) b)) = fsum (fun _ : Fin n => (1 : α)) - 1 := by
    rw [fsum_split (fun _ : Fin n => (1 : α)) a]
    have : (fun b => (2 * (eU a : A α n).r + cross s (eU a) b) * (2 * (eU a : A α n).r + cross s (eU a) b)) = fun k => if k = a then 0 else 1 := by
      funext b; rw [cross_eU]; by_cases h : b = a
      · subst h; simp [eU]; try grind
      · have h' : ¬ a.val = b.val := fun k => h (Fin.ext k.symm)
        rw [ite_eq_right h', ite_eq_right h]; have := hs a b (Ne.symm h); simp only [eU]; grind
    rw [this]; grind
  have e3 : rr s (eU a : A α n).v = 0 := by
    unfold rr; refine fsum_zero _ (fun d => fsum_zero _ (fun c => ?_))
    by_cases h : c = d
    · simp [h]
    · rw [ite_eq_right h]; by_cases k : c = a
      · have : ¬ d = a := fun j => h (by rw [k, j])
        simp only [eU, dlS, ite_eq_right this]; grind
      · simp only [eU, dlS, ite_eq_right k]; grind
  rw [e1, e2, e3]; simp only [eU]; grind

/-- The columns of a map that keeps squares. -/
theorem SqMap.col (H : SqMap s s' L) (K : SqMap s' s M) (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1)
    (ml : ∀ x, M (L x) = x) (lm : ∀ y, L (M y) = y) (a : Fin n) : Col s' (L (eU a)).r (fun d => (L (eU a)).v d) := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  have m := H.half h2 hs
  have on := m.one a
  have inn : ∀ d, (L (eU a)).v d ≠ 0 → 2 * (L (eU a)).r + cross s' (L (eU a)) d = 0 := fun d h => (nzd _ _ (H.v1 h2 a d)).resolve_left h
  refine ⟨hs', on, inn, ?_⟩
  have t := H.tf_eq K ml lm (eU a); rw [tf_unit hs, tf_coord, on] at t
  -- the pull on f_d is 0 where the image uses f_d, and ±1 elsewhere
  have hh : (fun b => (2 * (L (eU a)).r + cross s' (L (eU a)) b) * (2 * (L (eU a)).r + cross s' (L (eU a)) b)) = fun b => ind ((L (eU a)).v b) := by
    funext d; by_cases h : (L (eU a)).v d = 0
    · rw [ind_z h]
      have ex : ∃ b, (L (eU b)).v d ≠ 0 := by
        apply Classical.byContradiction; intro no
        have i := (H.mat K h2 hs hs' ml lm).i' d d; simp only [ite_true] at i
        rw [fsum_zero _ (fun b => by rw [Classical.byContradiction (fun k => no ⟨b, k⟩)]; grind)] at i; grind
      obtain ⟨b, hb⟩ := ex
      have o := m.out d a b h hb
      have e : a ≠ b := by intro k; rw [k] at h; exact hb h
      have : 2 * (L (eU a)).r + cross s' (L (eU a)) d = s a b := o
      rw [this]; exact hs a b e
    · rw [ind_n h, inn d h]; grind
  rw [hh] at t
  have nn : nz (fun d => (L (eU a)).v d) = fsum (fun _ : Fin n => (1 : α)) - fsum (fun b => ind ((L (eU a)).v b)) := by
    unfold nz; have : (fun d => 1 - ind ((L (eU a)).v d)) = fun d => 1 + (-1) * ind ((L (eU a)).v d) := by funext d; grind
    rw [this, fsum_add, fsum_mul]; grind
  rw [nn]; grind

/-- **All sign rules, every number of units.** L is linear, onto, from the rule s to the rule s', and keeps squares. Then every real part Re L(e_a) is 0 (`all_zero`: L is a
signed renumbering and keeps products), or exactly four are and another one is not (`two_zeros`: the family K₄ + M). -/
theorem one_family (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L) :
    (∀ a, (L (eU a)).r = 0) ∨ (fsum (fun a => ind (L (eU a)).r) = 4 ∧ ∃ b, (L (eU b)).r ≠ 0) := by
  have h2 := two_ne (α := α)
  obtain ⟨M, K, ml, lm⟩ := H.inverse h2
  have m := H.mat K h2 hs hs' ml lm
  by_cases z : ∀ a, (L (eU a)).r = 0
  · exact Or.inl z
  · right; obtain ⟨b, hb⟩ := Classical.not_forall.mp z
    -- two real parts 0 on this side: part 2
    have here : ∀ a a', a ≠ a' → (L (eU a)).r = 0 → (L (eU a')).r = 0 → fsum (fun a => ind (L (eU a)).r) = 4 ∧ ∃ b, (L (eU b)).r ≠ 0 :=
      fun a a' e h h' => ⟨(two_zeros hs hs' H e h h' hb).1, b, hb⟩
    apply Classical.byContradiction; intro no
    have o : ∀ a a', a ≠ a' → ¬ ((L (eU a)).r = 0 ∧ (L (eU a')).r = 0) := fun a a' e h => no (here a a' e h.1 h.2)
    -- two on the other side give two on this side
    have o' : ∀ d d', d ≠ d' → ¬ ((M (eU d)).r = 0 ∧ (M (eU d')).r = 0) := by
      intro d d' e ⟨h, h'⟩
      have ex : ∃ c, (M (eU c)).r ≠ 0 := by
        apply Classical.byContradiction; intro k
        have i := m.z b
        rw [fsum_zero _ (fun d => by rw [Classical.byContradiction (fun j => k ⟨d, j⟩)]; grind)] at i
        exact hb (by grind)
      obtain ⟨c, hc⟩ := ex
      have t : Two s' s (fun d => (M (eU d)).r) (fun a d => (M (eU d)).v a) (fun a => (L (eU a)).r) (fun d a => (L (eU a)).v d) d d' c := ⟨m.symm, e, h, h', hc⟩
      obtain ⟨a₁, a₂, _, t'⟩ := t.flip
      exact o a₁ a₂ t'.ne ⟨t'.z1, t'.z2⟩
    exact hb ((Full.mk m (H.col K hs hs' ml lm) (K.col H hs' hs lm ml)).few o o' b)

theorem unit_mul {n : Nat} (s : Fin n → Fin n → α) {a b : Fin n} (e : a ≠ b) : mulC s (eU a) (eU b) = AN.smul (s a b) (eU b) := by
  have ev : a.val ≠ b.val := fun q => e (Fin.ext q)
  rw [mulC_eU, cross_eU, ite_eq_right ev]; apply A.ext'
  · simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right (Ne.symm e)]; grind
  · intro k; simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right (Ne.symm e)]; grind

/-- A map that keeps every product keeps every real part 0 (two units or more). -/
theorem zero_of_mul {n : Nat} {s s' : Fin n → Fin n → α} {L : A α n → A α n} (H : SqMap s s' L) (hs : ∀ a b, a ≠ b → s a b * s a b = 1)
    (P : ∀ x y, L (mulC s x y) = mulC s' (L x) (L y)) {a b : Fin n} (e : a ≠ b) : (L (eU a)).r = 0 := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  have m := H.half h2 hs
  apply Classical.byContradiction; intro qa
  have p := P (eU a) (eU b); have p' := P (eU b) (eU a)
  rw [unit_mul s e, H.smul] at p; rw [unit_mul s (Ne.symm e), H.smul] at p'
  have sab := hs a b e; have sba := hs b a (Ne.symm e)
  have sn : s a b ≠ 0 := ne_of_sq sab
  -- the two real parts have one size
  have c : fsum (fun d => (L (eU b)).v d * (L (eU a)).v d) = fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) := by congr 1; funext d; grind
  have pr := congrArg A.r p; have pr' := congrArg A.r p'
  simp only [AN.smul, mulC] at pr pr'; rw [c] at pr'
  have qq : s a b * (L (eU b)).r = s b a * (L (eU a)).r := by grind
  have qb : (L (eU b)).r ≠ 0 := by
    intro z; rw [z] at qq
    exact qa ((nzd _ _ (show s b a * (L (eU a)).r = 0 by grind)).resolve_left (ne_of_sq sba))
  -- so the two images use the same units, with opposite signs
  have pv := fun d => congrArg (fun z => A.v z d) p; have pv' := fun d => congrArg (fun z => A.v z d) p'
  simp only [AN.smul, mulC] at pv pv'
  have row : ∀ d, s a b * (L (eU b)).v d = -(s b a * (L (eU a)).v d) := by
    intro d
    by_cases ha : (L (eU a)).v d = 0
    · have := pv' d; rw [ha] at this
      have : (L (eU b)).v d * (L (eU a)).r = 0 := by grind
      rw [(nzd _ _ this).resolve_right qa, ha]; grind
    · by_cases hb : (L (eU b)).v d = 0
      · have := pv d; rw [hb] at this
        exact absurd ((nzd _ _ (show (L (eU a)).v d * (L (eU b)).r = 0 by grind)).resolve_right qb) ha
      · exact m.row d a b e ha hb
  obtain ⟨M, K, ml, _⟩ := H.inverse h2
  have im : L (AN.add (AN.smul (s a b) (eU b)) (AN.smul (s b a) (eU a))) = AN.smul (2 * (s b a * (L (eU a)).r)) one := by
    rw [H.add, H.smul, H.smul]; apply A.ext'
    · simp only [AN.add, AN.smul, one]; grind
    · intro d; simp only [AN.add, AN.smul, one]; have := row d; grind
  have bk := congrArg M im; rw [ml, K.smul, K.map_one h2] at bk
  have := congrArg (fun z => A.v z b) bk
  simp only [AN.add, AN.smul, one, eU, dlS, ite_eq_right (Ne.symm e), ite_true] at this
  exact sn (by grind)

/-- **When does a map that keeps squares lose a product?** Exactly when four units keep real part 0 and another one does not. -/
theorem loses_product_iff (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L) :
    (¬ ∀ x y, L (mulC s x y) = mulC s' (L x) (L y)) ↔ (fsum (fun a => ind (L (eU a)).r) = 4 ∧ ∃ b, (L (eU b)).r ≠ 0) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  constructor
  · intro no; exact (one_family hs hs' H).resolve_left (fun z => no (all_zero hs hs' H z).2)
  · intro ⟨f, b, hb⟩ P
    obtain ⟨a, ha⟩ := fsum_ne _ (show fsum (fun a => ind (L (eU a)).r) ≠ 0 by rw [f]; grind)
    have : b ≠ a := by intro k; rw [k] at hb; exact ha (ind_n hb)
    exact hb (zero_of_mul H hs P this)

/-- **Fewer than five units: keeping squares is keeping products.** -/
theorem below_five (hn : n ≤ 4) (hs : ∀ a b, a ≠ b → s a b * s a b = 1) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = 1) (H : SqMap s s' L) (x y : A α n) :
    L (mulC s x y) = mulC s' (L x) (L y) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  revert x y; apply Classical.byContradiction; intro no
  obtain ⟨f, b, hb⟩ := (loses_product_iff hs hs' H).mp no
  -- four ones and one more number make at least five units
  have i1 : ∀ i : Fin n, ind (L (eU i)).r ≤ 1 := fun i => by rcases ind01 (L (eU i)).r with j | j <;> rw [j] <;> grind
  have := fsum_mono (f := fun i => ind (L (eU i)).r + (if i = b then 1 else 0)) (g := fun _ => 1) (fun i => by
    by_cases h : i = b
    · rw [h, ind_n hb]; simp; try grind
    · have := i1 i; rw [ite_eq_right h]; grind)
  rw [fsum_add, f, fsum_single _ b (fun i hi => ite_eq_right hi)] at this; simp only [ite_true] at this
  have four : fsum (fun _ : Fin n => (1 : α)) ≤ 4 := by
    clear this i1 hb b f no H hs hs'
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with h | h | h | h | h <;> subst h <;> simp only [fsum] <;> grind
  grind
end final
end AN
