-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Antisymmetric rules: a map that keeps squares keeps products, at every rank (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after NoMirror.lean and SixthUnit.lean. The rule, with 1 the identity (`mulC`):

    e_a² = −1,   e_a e_b = s_ab e_b  (a ≠ b),   s_ba = −s_ab,   s_ab² = τ  for every pair

τ = 1 is every way of ranking the units pair by pair (every tournament); the ranked rule is one of them. SixthUnit.lean shows that for signs
that are NOT antisymmetric a map can keep every square and lose the product. Here that cannot happen:

  * `squares_give_products`  if τ ≠ 4, a linear onto map with L(x²) = L(x)² has L(xy) = L(x)L(y), at every rank n
  * `tournament_symmetries`  the case of signs: s_ab = ±1, s_ba = −s_ab

Scalars: any ordered field (ℚ, ℝ). τ = 4 is a true exception: there the ranked rule has the 2(n + 1) turns and flips of RingSym.lean.

Why. Write N for the matrix of L on the units, q_a for the real part of L(e_a), P = NᵀN. Each coordinate of x² is x_b times something linear in x, and so
is the sum of the coordinates. L carries such a pair to such a pair, and that forces every row of N, and the row of column sums, to be constant where
it is not zero (`row_const`). If no column sum is zero, all q_a = 0 and P = 1, and products are kept (`keeps_of_imag`). If two are non-zero and one is
zero, two rows contradict s_ab = −s_ba (`two_and_a_zero`). If exactly one, a₀, is non-zero, then N has no zero in column a₀, so P_bb = P_a₀b,
that is 1 + τ/4 = τ/4 (`one_only`).
-/

namespace AN
section ring
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → α) : fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction m with
  | zero =>
    have e : (fun j => fsum (fun i : Fin 0 => f i j)) = fun _ => 0 := funext (fun _ => rfl)
    rw [e, fsum_zero _ (fun _ => rfl)]; rfl
  | succ m ih =>
    rw [fsum_head, ih (fun i j => f i.succ j), ← fsum_add]
    congr 1; funext j; rw [fsum_head]

/-- xy + yx. -/
def J (s : Fin n → Fin n → α) (x y : A α n) : A α n := add (mulC s x y) (mulC s y x)
/-- The sum of the imaginary coordinates. -/
def om (x : A α n) : α := fsum x.v

theorem mulC_add_left (s : Fin n → Fin n → α) (x y z : A α n) : mulC s (add x y) z = add (mulC s x z) (mulC s y z) := by
  apply A.ext'
  · have : fsum (fun a => (add x y).v a * z.v a) = fsum (fun a => x.v a * z.v a) + fsum (fun a => y.v a * z.v a) := by
      rw [← fsum_add]; congr 1; funext a; simp only [add]; grind
    simp only [mulC, this]; simp only [add]; grind
  · intro m; simp only [mulC, cross_add]; simp only [add]; grind
theorem mulC_add_right (s : Fin n → Fin n → α) (x y z : A α n) : mulC s x (add y z) = add (mulC s x y) (mulC s x z) := by
  apply A.ext'
  · have : fsum (fun a => x.v a * (add y z).v a) = fsum (fun a => x.v a * y.v a) + fsum (fun a => x.v a * z.v a) := by
      rw [← fsum_add]; congr 1; funext a; simp only [add]; grind
    simp only [mulC, this]; simp only [add]; grind
  · intro m; simp only [mulC, add]; grind
theorem mulC_smul_left (s : Fin n → Fin n → α) (c : α) (x y : A α n) : mulC s (smul c x) y = smul c (mulC s x y) := by
  apply A.ext'
  · have : fsum (fun a => (smul c x).v a * y.v a) = c * fsum (fun a => x.v a * y.v a) := by
      rw [← fsum_mul]; congr 1; funext a; simp only [smul]; grind
    simp only [mulC, this]; simp only [smul]; grind
  · intro m; simp only [mulC, cross_smul]; simp only [smul]; grind
theorem mulC_smul_right (s : Fin n → Fin n → α) (c : α) (x y : A α n) : mulC s x (smul c y) = smul c (mulC s x y) := by
  apply A.ext'
  · have : fsum (fun a => x.v a * (smul c y).v a) = c * fsum (fun a => x.v a * y.v a) := by
      rw [← fsum_mul]; congr 1; funext a; simp only [smul]; grind
    simp only [mulC, this]; simp only [smul]; grind
  · intro m; simp only [mulC, smul]; grind
theorem mulC_one_left (s : Fin n → Fin n → α) (x : A α n) : mulC s one x = x := by
  apply A.ext'
  · simp only [mulC, one]; rw [fsum_zero _ (fun a => by grind)]; grind
  · intro m; simp only [mulC, cross_one]; simp only [one]; grind

theorem om_eU (b : Fin n) : om (eU b : A α n) = 1 := by
  unfold om; rw [fsum_single _ b (by intro i hi; simp [eU, dlS, hi])]; simp [eU, dlS]

/-- For an antisymmetric rule the sum of the coordinates also makes a pair: om(xy + yx) = 2(x_r om y + y_r om x). -/
theorem om_J (h2 : ∀ z : α, z + z = 0 → z = 0) (s : Fin n → Fin n → α) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) (x y : A α n) :
    om (J s x y) = 2 * (x.r * om y + y.r * om x) := by
  let t : Fin n → Fin n → α := fun a m => (if a.val = m.val then 0 else s a m) * (x.v a * y.v m + y.v a * x.v m)
  have e : ∀ m, (J s x y).v m = (2 * x.r) * y.v m + ((2 * y.r) * x.v m + fsum (fun a => t a m)) := by
    intro m
    have : fsum (fun a => t a m) = y.v m * cross s x m + x.v m * cross s y m := by
      unfold cross; rw [← fsum_mul, ← fsum_mul, ← fsum_add]; congr 1; funext a; simp only [t]; grind
    rw [this]; simp only [J, add, mulC]; grind
  have z : fsum (fun m => fsum (fun a => t a m)) = 0 := by
    apply h2
    have h : fsum (fun m => fsum (fun a => t a m)) = fsum (fun m => fsum (fun a => t m a)) := fsum_swap (fun m a => t a m)
    have h' : fsum (fun m => fsum (fun a => t a m)) + fsum (fun m => fsum (fun a => t m a)) = 0 := by
      rw [← fsum_add]; refine fsum_zero _ (fun m => ?_)
      rw [← fsum_add]; refine fsum_zero _ (fun a => ?_)
      simp only [t]
      by_cases h : a = m
      · subst h; simp; grind
      · have h1 : a.val ≠ m.val := fun q => h (Fin.ext q)
        have h3 := ha a m h
        rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]; grind
    rw [← h] at h'; exact h'
  have : om (J s x y) = fsum (fun m => (2 * x.r) * y.v m + ((2 * y.r) * x.v m + fsum (fun a => t a m))) := by
    unfold om; congr 1; funext m; exact e m
  rw [this, fsum_add, fsum_add, fsum_mul, fsum_mul, z]; unfold om; grind

/-- **The row lemma.** w_a H_a = 0 and H_a w_b + H_b w_a = s_ab w_b + s_ba w_a make w constant where it is not zero … -/
theorem row_const {s : Fin n → Fin n → α} (nz : ∀ x y : α, x * y = 0 → x = 0 ∨ y = 0) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) (hs : ∀ a b, a ≠ b → s a b ≠ 0)
    {w H : Fin n → α} (h0 : ∀ a, w a * H a = 0) (h1 : ∀ a b, a ≠ b → H a * w b + H b * w a = s a b * w b + s b a * w a)
    {a b : Fin n} (wa : w a ≠ 0) (wb : w b ≠ 0) : w a = w b := by
  by_cases e : a = b
  · rw [e]
  have p := (nz _ _ (h0 a)).resolve_left wa; have q := (nz _ _ (h0 b)).resolve_left wb
  have h := h1 a b e; rw [p, q, ha a b e] at h
  have := (nz (s a b) (w b - w a) (by grind)).resolve_left (hs a b e); grind
/-- … and off that set H_a is the one number s_ab for every b in it. -/
theorem row_out {s : Fin n → Fin n → α} (nz : ∀ x y : α, x * y = 0 → x = 0 ∨ y = 0)
    {w H : Fin n → α} (h0 : ∀ a, w a * H a = 0) (h1 : ∀ a b, a ≠ b → H a * w b + H b * w a = s a b * w b + s b a * w a)
    {a b : Fin n} (wa : w a = 0) (wb : w b ≠ 0) : H a = s a b := by
  have e : a ≠ b := by intro q; rw [q] at wa; exact wb wa
  have q := (nz _ _ (h0 b)).resolve_left wb
  have h := h1 a b e; rw [q, wa] at h
  have := (nz (H a - s a b) (w b) (by grind)).resolve_right wb; grind
end ring

section field
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- A linear, onto map that keeps the squares of the rule with numbers s_ab. -/
structure SqSym (s : Fin n → Fin n → α) (L : A α n → A α n) : Prop where
  add : ∀ x y, L (add x y) = add (L x) (L y)
  smul : ∀ c x, L (smul c x) = smul c (L x)
  onto : ∀ y, ∃ x, L x = y
  sq : ∀ x, L (mulC s x x) = mulC s (L x) (L x)

theorem nzd (x y : α) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases e : x = 0
  · exact Or.inl e
  · right; have : x⁻¹ * (x * y) = y := by grind
    rw [h] at this; grind

/-- Two linear maps that agree on 1 and on the units are equal. -/
theorem eq_on_units {L M : A α n → A α n} (la : ∀ x y, L (add x y) = add (L x) (L y)) (ls : ∀ c x, L (smul c x) = smul c (L x))
    (ma : ∀ x y, M (add x y) = add (M x) (M y)) (ms : ∀ c x, M (smul c x) = smul c (M x)) (h1 : L one = M one)
    (hu : ∀ b, L (eU b) = M (eU b)) (x : A α n) : L x = M x := by
  have e : x = add (smul x.r one) ⟨0, x.v⟩ := A.ext' (by simp only [add, smul, one]; grind) (fun m => by simp only [add, smul, one]; grind)
  have ea : ∀ z w : Fin n → α, (⟨0, fun i => z i + w i⟩ : A α n) = add ⟨0, z⟩ ⟨0, w⟩ := fun z w => A.ext' (by simp only [add]; grind) (fun m => rfl)
  have es : ∀ (c : α) (z : Fin n → α), (⟨0, fun i => c * z i⟩ : A α n) = smul c ⟨0, z⟩ := fun c z => A.ext' (by simp only [smul]; grind) (fun m => rfl)
  have hr := lin_ext (fun z => (L ⟨0, z⟩).r - (M ⟨0, z⟩).r) (fun z w => by simp only [ea, la, ma]; simp only [add]; grind)
    (fun c z => by simp only [es, ls, ms]; simp only [smul]; grind) (fun b => by have := hu b; unfold eU at this; show (L ⟨0, dl b⟩).r - (M ⟨0, dl b⟩).r = 0; have q : (dl b : Fin n → α) = dlS b := rfl; rw [q, this]; grind) x.v
  have hv : ∀ m, (L ⟨0, x.v⟩).v m - (M ⟨0, x.v⟩).v m = 0 := fun m =>
    lin_ext (fun z => (L ⟨0, z⟩).v m - (M ⟨0, z⟩).v m) (fun z w => by simp only [ea, la, ma]; simp only [add]; grind)
    (fun c z => by simp only [es, ls, ms]; simp only [smul]; grind) (fun b => by have := hu b; unfold eU at this; show (L ⟨0, dl b⟩).v m - (M ⟨0, dl b⟩).v m = 0; have q : (dl b : Fin n → α) = dlS b := rfl; rw [q, this]; grind) x.v
  have : L ⟨0, x.v⟩ = M ⟨0, x.v⟩ := A.ext' (by grind) (fun m => by have := hv m; grind)
  rw [e, la, ma, ls, ms, h1, this]
end field
end AN

namespace AN
section units
variable {α : Type} [Lean.Grind.Field α] {n : Nat} {s : Fin n → Fin n → α} {L : A α n → A α n}

theorem SqSym.J_eq (H : SqSym s L) (x y : A α n) : L (J s x y) = J s (L x) (L y) := by
  have h := H.sq (AN.add x y)
  rw [mulC_add_left, mulC_add_right, mulC_add_right, H.add, H.add, H.add, H.sq, H.sq, H.add, mulC_add_left, mulC_add_right, mulC_add_right] at h
  unfold J; rw [H.add]
  apply A.ext'
  · have := congrArg A.r h; simp only [AN.add] at this ⊢; grind
  · intro m; have := congrArg (fun z => A.v z m) h; simp only [AN.add] at this ⊢; grind

theorem SqSym.map_one (H : SqSym s L) (h2 : (2 : α) ≠ 0) : L one = one := by
  obtain ⟨y, hy⟩ := H.onto one
  have h := H.J_eq y one
  have e : ∀ z : A α n, J s z one = AN.smul 2 z := fun z => by
    unfold J; rw [mulC_one_right, mulC_one_left]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
  have e' : ∀ z : A α n, J s one z = AN.smul 2 z := fun z => by
    unfold J; rw [mulC_one_right, mulC_one_left]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
  rw [e, H.smul, hy, e'] at h
  apply A.ext'
  · have := congrArg A.r h; simp only [AN.smul] at this; grind
  · intro m; have := congrArg (fun z => A.v z m) h; simp only [AN.smul] at this; grind

theorem J_units (a b : Fin n) (h : a ≠ b) : J s (eU a) (eU b) = add (smul (s a b) (eU b)) (smul (s b a) (eU a)) := by
  have h' : a.val ≠ b.val := fun q => h (Fin.ext q)
  unfold J; rw [mulC_eU, mulC_eU, cross_eU, cross_eU, ite_eq_right h', ite_eq_right (Ne.symm h')]
  apply A.ext'
  · simp only [add, smul, pl, one, eU, dlS, ite_eq_right h, ite_eq_right (Ne.symm h)]; grind
  · intro m; simp only [add, smul, pl, one, eU, dlS, ite_eq_right h, ite_eq_right (Ne.symm h)]; grind

theorem sq_unit (a : Fin n) : mulC s (eU a) (eU a) = smul (-1) one := by
  rw [mulC_eU, cross_eU]; apply A.ext'
  · simp only [smul, pl, add, one, eU, dlS]; simp; try grind
  · intro m; simp only [smul, pl, add, one, eU, dlS]; simp; try grind

/-- The four equations on the images of the units: q_a their real parts, N_da their coordinates. -/
theorem SqSym.r1 (H : SqSym s L) (h2 : (2 : α) ≠ 0) (a : Fin n) :
    (L (eU a)).r * (L (eU a)).r - fsum (fun d => (L (eU a)).v d * (L (eU a)).v d) = -1 := by
  have h := congrArg A.r (H.sq (eU a)); rw [sq_unit, H.smul, H.map_one h2] at h
  simp only [mulC, AN.smul, one] at h; grind
theorem SqSym.v1 (H : SqSym s L) (h2 : (2 : α) ≠ 0) (a d : Fin n) :
    (L (eU a)).v d * (2 * (L (eU a)).r + cross s (L (eU a)) d) = 0 := by
  have h := congrArg (fun z => A.v z d) (H.sq (eU a)); rw [sq_unit, H.smul, H.map_one h2] at h
  simp only [mulC, AN.smul, one] at h; grind
theorem SqSym.r2 (H : SqSym s L) {a b : Fin n} (e : a ≠ b) :
    2 * ((L (eU a)).r * (L (eU b)).r) - 2 * fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) = s a b * (L (eU b)).r + s b a * (L (eU a)).r := by
  have h := congrArg A.r (H.J_eq (eU a) (eU b)); rw [J_units a b e, H.add, H.smul, H.smul] at h
  have c : fsum (fun d => (L (eU b)).v d * (L (eU a)).v d) = fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) := by congr 1; funext d; grind
  simp only [J, mulC, AN.add, AN.smul, c] at h; grind
theorem SqSym.v2 (H : SqSym s L) {a b : Fin n} (e : a ≠ b) (d : Fin n) :
    (2 * (L (eU a)).r + cross s (L (eU a)) d) * (L (eU b)).v d + (2 * (L (eU b)).r + cross s (L (eU b)) d) * (L (eU a)).v d
      = s a b * (L (eU b)).v d + s b a * (L (eU a)).v d := by
  have h := congrArg (fun z => A.v z d) (H.J_eq (eU a) (eU b)); rw [J_units a b e, H.add, H.smul, H.smul] at h
  simp only [J, mulC, AN.add, AN.smul] at h; grind

theorem om_add (x y : A α n) : om (add x y) = om x + om y := by unfold om; rw [← fsum_add]; rfl
theorem om_smul (c : α) (x : A α n) : om (smul c x) = c * om x := by unfold om; rw [← fsum_mul]; rfl
theorem om_one : om (one : A α n) = 0 := fsum_zero _ (fun _ => rfl)

/-- The same two for the column sums, for an antisymmetric rule. -/
theorem SqSym.w1 (H : SqSym s L) (h2 : (2 : α) ≠ 0) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) (a : Fin n) : om (L (eU a)) * (2 * (L (eU a)).r) = 0 := by
  have t2 : ∀ z : α, z + z = 0 → z = 0 := fun z hz => (nzd 2 z (by grind)).resolve_left h2
  have h := om_J t2 s ha (L (eU a)) (L (eU a))
  have e : J s (L (eU a)) (L (eU a)) = AN.smul (-2) one := by
    unfold J; rw [← H.sq, sq_unit, H.smul, H.map_one h2]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
  rw [e, om_smul, om_one] at h
  have := (nzd 2 _ (show 2 * (om (L (eU a)) * (2 * (L (eU a)).r)) = 0 by grind)).resolve_left h2; exact this
theorem SqSym.w2 (H : SqSym s L) (h2 : (2 : α) ≠ 0) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) {a b : Fin n} (e : a ≠ b) :
    (2 * (L (eU a)).r) * om (L (eU b)) + (2 * (L (eU b)).r) * om (L (eU a)) = s a b * om (L (eU b)) + s b a * om (L (eU a)) := by
  have t2 : ∀ z : α, z + z = 0 → z = 0 := fun z hz => (nzd 2 z (by grind)).resolve_left h2
  have h := om_J t2 s ha (L (eU a)) (L (eU b))
  rw [← H.J_eq, J_units a b e, H.add, H.smul, H.smul, om_add, om_smul, om_smul] at h; grind

/-- If the products of the units are kept, all products are. -/
theorem SqSym.keeps_of_units (H : SqSym s L) (h2 : (2 : α) ≠ 0)
    (hu : ∀ a b, a ≠ b → mulC s (L (eU a)) (L (eU b)) = AN.smul (s a b) (L (eU b))) (x y : A α n) : L (mulC s x y) = mulC s (L x) (L y) := by
  have hab : ∀ a b, L (mulC s (eU a) (eU b)) = mulC s (L (eU a)) (L (eU b)) := by
    intro a b
    by_cases e : a = b
    · rw [e]; exact H.sq _
    · have h' : a.val ≠ b.val := fun q => e (Fin.ext q)
      rw [hu a b e, ← H.smul]; congr 1; rw [mulC_eU, cross_eU, ite_eq_right h']
      apply A.ext'
      · simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right (Ne.symm e)]; grind
      · intro m; simp only [AN.smul, pl, AN.add, one, eU, dlS, ite_eq_right (Ne.symm e)]; grind
  have step : ∀ a y, L (mulC s (eU a) y) = mulC s (L (eU a)) (L y) := fun a y =>
    eq_on_units (L := fun y => L (mulC s (eU a) y)) (M := fun y => mulC s (L (eU a)) (L y))
      (fun x y => by rw [mulC_add_right, H.add]) (fun c x => by rw [mulC_smul_right, H.smul]) (fun x y => by rw [H.add, mulC_add_right])
      (fun c x => by rw [H.smul, mulC_smul_right]) (by rw [mulC_one_right, H.map_one h2, mulC_one_right]) (hab a) y
  exact eq_on_units (L := fun x => L (mulC s x y)) (M := fun x => mulC s (L x) (L y))
      (fun x z => by rw [mulC_add_left, H.add]) (fun c x => by rw [mulC_smul_left, H.smul]) (fun x z => by rw [H.add, mulC_add_left])
      (fun c x => by rw [H.smul, mulC_smul_left]) (by rw [mulC_one_left, H.map_one h2, mulC_one_left]) (fun a => step a y) x

/-- **One column sum left.** If only the a₀ column sum is non-zero, 1 + τ/4 = τ/4. -/
theorem SqSym.one_only (H : SqSym s L) (h2 : (2 : α) ≠ 0) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) {τ : α} (ht : ∀ a b, a ≠ b → s a b * s a b = τ)
    (h0 : τ ≠ 0) (h4 : τ ≠ 4) {a₀ b₀ : Fin n} (hne : b₀ ≠ a₀) (w0 : om (L (eU a₀)) ≠ 0) (rest : ∀ b, b ≠ a₀ → om (L (eU b)) = 0) : False := by
  have hs : ∀ a b, a ≠ b → s a b ≠ 0 := fun a b e q => h0 (by rw [← ht a b e, q]; grind)
  have q0 : (L (eU a₀)).r = 0 := by
    have := (nzd _ _ (H.w1 h2 ha a₀)).resolve_left w0; exact (nzd _ _ this).resolve_left h2
  have qb : ∀ b, b ≠ a₀ → 2 * (L (eU b)).r = s b a₀ := fun b e =>
    row_out nzd (w := fun a => om (L (eU a))) (H := fun a => 2 * (L (eU a)).r) (fun a => H.w1 h2 ha a) (fun a b e => H.w2 h2 ha e) (rest b e) w0
  have P0 : fsum (fun d => (L (eU a₀)).v d * (L (eU a₀)).v d) = 1 := by have := H.r1 h2 a₀; rw [q0] at this; grind
  have Pb : ∀ b, b ≠ a₀ → 4 * fsum (fun d => (L (eU a₀)).v d * (L (eU b)).v d) = τ := by
    intro b e; have h := H.r2 (Ne.symm e); rw [q0] at h
    have := qb b e; have := ha b a₀ e; have := ht b a₀ e; grind
  have Pbb : 4 * fsum (fun d => (L (eU b₀)).v d * (L (eU b₀)).v d) = 4 + τ := by
    have := H.r1 h2 b₀; have := qb b₀ hne; have := ht b₀ a₀ hne; grind
  have four : (4 : α) ≠ 0 := by intro q; exact h2 ((nzd 2 2 (by grind)).elim id id)
  -- g' = Σ u_d x_d after L is a multiple of the sum of the coordinates before it
  let c := om (L (eU a₀))
  let u : Fin n → α := fun d => 4 * c * (L (eU a₀)).v d - (4 - τ)
  let g : A α n → α := fun y => fsum (fun d => u d * y.v d)
  have g_add : ∀ x y, g (AN.add x y) = g x + g y := fun x y => by
    show fsum _ = fsum _ + fsum _; rw [← fsum_add]; congr 1; funext d; simp only [AN.add]; grind
  have g_smul : ∀ k x, g (AN.smul k x) = k * g x := fun k x => by
    show fsum _ = k * fsum _; rw [← fsum_mul]; congr 1; funext d; simp only [AN.smul]; grind
  have g_one : g one = 0 := fsum_zero _ (fun d => by simp only [one]; grind)
  have g_unit : ∀ d, g (eU d) = u d := fun d => by
    show fsum _ = _; rw [fsum_single _ d (by intro i hi; simp [eU, dlS, hi]; try grind)]; simp [eU, dlS]; try grind
  have gu : ∀ b, g (L (eU b)) = 4 * c * fsum (fun d => (L (eU a₀)).v d * (L (eU b)).v d) - (4 - τ) * om (L (eU b)) := by
    intro b; unfold om; rw [← fsum_mul]
    have : ∀ X Y : α, X - Y = X + (-1) * Y := by intro X Y; grind
    rw [this, ← fsum_mul, ← fsum_mul, ← fsum_add]; show fsum _ = _; congr 1; funext d; show u d * _ = _; simp only [u]; grind
  have key : ∀ x, g (L x) = c * τ * om x := by
    intro x
    let G : A α n → A α n := fun x => AN.smul (g (L x)) one
    let M : A α n → A α n := fun x => AN.smul (c * τ * om x) one
    have e : G x = M x := eq_on_units (L := G) (M := M)
      (fun x y => by simp only [G, H.add, g_add]; exact A.ext' (by simp only [AN.add, AN.smul, one]; grind) (fun m => by simp only [AN.add, AN.smul, one]; grind))
      (fun k x => by simp only [G, H.smul, g_smul]; exact A.ext' (by simp only [AN.smul, one]; grind) (fun m => by simp only [AN.smul, one]; grind))
      (fun x y => by simp only [M, om_add]; exact A.ext' (by simp only [AN.add, AN.smul, one]; grind) (fun m => by simp only [AN.add, AN.smul, one]; grind))
      (fun k x => by simp only [M, om_smul]; exact A.ext' (by simp only [AN.smul, one]; grind) (fun m => by simp only [AN.smul, one]; grind))
      (by simp only [G, M, H.map_one h2, g_one, om_one]; congr 1; grind)
      (fun b => by
        have : g (L (eU b)) = c * τ * om (eU b : A α n) := by
          rw [gu, om_eU]
          by_cases e : b = a₀
          · rw [e, P0]; show 4 * c * 1 - (4 - τ) * c = _; grind
          · have := Pb b e; rw [rest b e]; grind
        simp only [G, M, this]) x
    have := congrArg A.r e; simp only [G, M, AN.smul, one] at this; grind
  -- the row lemma for u, read on preimages y_d of the units
  have ex : ∀ d, ∃ y, L y = eU d := fun d => H.onto _
  let y : Fin n → A α n := fun d => Classical.choose (ex d)
  have hy : ∀ d, L (y d) = eU d := fun d => Classical.choose_spec (ex d)
  have t2 : ∀ z : α, z + z = 0 → z = 0 := fun z hz => (nzd 2 z (by grind)).resolve_left h2
  have uy : ∀ d, c * τ * om (y d) = u d := fun d => by rw [← key, hy, g_unit]
  have u0 : ∀ d, u d * (2 * (y d).r) = 0 := by
    intro d
    have h := key (J s (y d) (y d)); rw [H.J_eq, hy, om_J t2 s ha] at h
    have e : J s (eU d) (eU d) = AN.smul (-2) one := by
      unfold J; rw [sq_unit]; exact A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind)
    rw [e, g_smul, g_one] at h
    have := (nzd 2 _ (show 2 * (u d * (2 * (y d).r)) = 0 by rw [← uy d]; grind)).resolve_left h2; exact this
  have u1 : ∀ a b, a ≠ b → (2 * (y a).r) * u b + (2 * (y b).r) * u a = s a b * u b + s b a * u a := by
    intro a b e
    have h := key (J s (y a) (y b)); rw [H.J_eq, hy, hy, om_J t2 s ha, J_units a b e, g_add, g_smul, g_smul, g_unit, g_unit] at h
    rw [h, ← uy a, ← uy b]; grind
  -- so no entry of column a₀ is zero
  have full : ∀ d, (L (eU a₀)).v d ≠ 0 := by
    intro d₀ hd
    have ud : u d₀ = -(4 - τ) := by show 4 * c * (L (eU a₀)).v d₀ - (4 - τ) = _; rw [hd]; grind
    have udn : u d₀ ≠ 0 := by rw [ud]; grind
    have z : ∀ d, u d * (L (eU a₀)).v d = 0 := by
      intro d
      by_cases e : u d = 0
      · rw [e]; grind
      · have k := row_const nzd ha hs u0 u1 e udn; rw [ud] at k
        have k' : 4 * c * (L (eU a₀)).v d - (4 - τ) = -(4 - τ) := k
        have := (nzd (4 * c) _ (show 4 * c * (L (eU a₀)).v d = 0 by grind)).resolve_left (fun q => (nzd _ _ q).elim four w0)
        rw [this]; grind
    have h := key (eU a₀); rw [om_eU] at h
    have : g (L (eU a₀)) = 0 := fsum_zero _ z
    rw [this] at h
    exact (nzd c τ (by grind)).elim w0 h0
  -- so row by row N_db is N_da₀ or 0, and P_bb = P_a₀b
  have same : (fun d => (L (eU b₀)).v d * (L (eU b₀)).v d) = fun d => (L (eU a₀)).v d * (L (eU b₀)).v d := by
    funext d
    by_cases e : (L (eU b₀)).v d = 0
    · rw [e]; grind
    · have := row_const nzd ha hs (w := fun a => (L (eU a)).v d) (H := fun a => 2 * (L (eU a)).r + cross s (L (eU a)) d) (fun a => H.v1 h2 a d)
        (fun a b e => H.v2 e d) e (full d)
      try simp only at this
      rw [this]
  rw [same, Pb b₀ hne] at Pbb; grind
end units

section order
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {s : Fin n → Fin n → α} {L : A α n → A α n}
open Lean.Grind

theorem fsum_nn {n : Nat} (f : Fin n → α) (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f := by
  induction n with
  | zero => show (0 : α) ≤ 0; grind
  | succ n ih => have := ih (fun i => f i.castSucc) (fun i => h _); have := h (Fin.last n); show 0 ≤ fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n); grind
/-- A sum of terms ≥ 0 that is 0 has only zero terms. -/
theorem fsum_nn_zero {n : Nat} (f : Fin n → α) (h : ∀ i, 0 ≤ f i) (h0 : fsum f = 0) (i : Fin n) : f i = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have a := fsum_nn (fun i => f i.castSucc) (fun i => h _); have b := h (Fin.last n)
    have e : fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n) = 0 := h0
    by_cases hi : i.val < n
    · exact ih (fun i => f i.castSucc) (fun i => h _) (by grind) ⟨i.val, hi⟩
    · have : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [this]; grind

theorem sq_nn (x : α) : 0 ≤ x * x := by
  rcases Std.le_total (a := (0 : α)) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

/-- Two coordinates in one row have a product ≥ 0. -/
theorem SqSym.row_nn (H : SqSym s L) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) (hs : ∀ a b, a ≠ b → s a b ≠ 0) (a b d : Fin n) :
    0 ≤ (L (eU a)).v d * (L (eU b)).v d := by
  by_cases ea : (L (eU a)).v d = 0
  · rw [ea]; grind
  by_cases eb : (L (eU b)).v d = 0
  · rw [eb]; grind
  have := row_const nzd ha hs (w := fun a => (L (eU a)).v d) (H := fun a => 2 * (L (eU a)).r + cross s (L (eU a)) d) (fun a => H.v1 two_ne a d)
        (fun a b e => H.v2 e d) ea eb
  try simp only at this
  rw [this]; exact sq_nn _

/-- **Two column sums not zero, one zero:** impossible, because s_ab = −s_ba. -/
theorem SqSym.two_and_a_zero (H : SqSym s L) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) (hs : ∀ a b, a ≠ b → s a b ≠ 0) {a a' b : Fin n} (haa : a ≠ a')
    (wa : om (L (eU a)) ≠ 0) (wa' : om (L (eU a')) ≠ 0) (wb : om (L (eU b)) = 0) : False := by
  have ro : ∀ {x y : Fin n}, om (L (eU x)) = 0 → om (L (eU y)) ≠ 0 → 2 * (L (eU x)).r = s x y := fun hx hy =>
    row_out nzd (w := fun a => om (L (eU a))) (H := fun a => 2 * (L (eU a)).r) (fun a => H.w1 two_ne ha a) (fun a b e => H.w2 two_ne ha e) hx hy
  have q0 : ∀ x, om (L (eU x)) ≠ 0 → (L (eU x)).r = 0 := fun x hx => by
    have := (nzd _ _ (H.w1 two_ne ha x)).resolve_left hx; exact (nzd _ _ this).resolve_left two_ne
  have P0 : ∀ d, (L (eU a)).v d * (L (eU a')).v d = 0 := by
    apply fsum_nn_zero _ (fun d => H.row_nn ha hs a a' d)
    have h := H.r2 haa; rw [q0 a wa, q0 a' wa'] at h
    have := two_ne (α := α); exact (nzd 2 _ (by grind)).resolve_left this
  -- a row that is not zero at b and x (x = a or a') is zero at the other one, x'
  have get : ∀ x x', x ≠ x' → om (L (eU x)) ≠ 0 → (∀ d, (L (eU x)).v d * (L (eU x')).v d = 0) → s x' b = s x' x := by
    intro x x' _ hx hp
    have e : b ≠ x := by intro q; rw [q] at wb; exact hx wb
    have : fsum (fun d => (L (eU b)).v d * (L (eU x)).v d) ≠ 0 := by
      intro q; have h := H.r2 e; rw [q, q0 x hx] at h
      have r := ro wb hx; have := ha b x e; have := hs b x e; have := two_ne (α := α)
      have : s x b * (L (eU b)).r ≠ 0 := by
        intro k; rcases nzd _ _ k with k | k
        · grind
        · rw [k] at r; grind
      grind
    obtain ⟨d, hd⟩ := Classical.not_forall.1 (fun all => this (fsum_zero _ all))
    have h1 : (L (eU b)).v d ≠ 0 := by intro q; rw [q] at hd; grind
    have h2 : (L (eU x)).v d ≠ 0 := by intro q; rw [q] at hd; grind
    have h3 : (L (eU x')).v d = 0 := (nzd _ _ (hp d)).resolve_left h2
    have o : ∀ {y}, (L (eU y)).v d ≠ 0 → 2 * (L (eU x')).r + cross s (L (eU x')) d = s x' y := fun hy =>
      row_out nzd (w := fun a => (L (eU a)).v d) (H := fun a => 2 * (L (eU a)).r + cross s (L (eU a)) d) (fun a => H.v1 two_ne a d)
        (fun a b e => H.v2 e d) h3 hy
    rw [← o h1, ← o h2]
  have g1 := get a a' haa wa P0
  have g2 := get a' a (Ne.symm haa) wa' (fun d => by have := P0 d; grind)
  have m1 := ro wb wa; have m2 := ro wb wa'
  have e1 : b ≠ a := by intro q; rw [q] at wb; exact wa wb
  have e2 : b ≠ a' := by intro q; rw [q] at wb; exact wa' wb
  have := ha a a' haa; have := ha b a e1; have := ha b a' e2; have := hs a a' haa; have := two_ne (α := α)
  exact (nzd 2 (s a a') (by grind)).elim (by assumption) (by assumption)

/-- **No column sum zero:** then L keeps the real part and the lengths, and products. -/
theorem SqSym.keeps_of_imag (H : SqSym s L) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) (hs : ∀ a b, a ≠ b → s a b ≠ 0)
    (all : ∀ a, om (L (eU a)) ≠ 0) (x y : A α n) : L (mulC s x y) = mulC s (L x) (L y) := by
  have q0 : ∀ x, (L (eU x)).r = 0 := fun x => by
    have := (nzd _ _ (H.w1 two_ne ha x)).resolve_left (all x); exact (nzd _ _ this).resolve_left two_ne
  refine H.keeps_of_units two_ne (fun a b e => ?_) x y
  have P0 : fsum (fun d => (L (eU a)).v d * (L (eU b)).v d) = 0 := by
    have h := H.r2 e; rw [q0 a, q0 b] at h
    have := two_ne (α := α); exact (nzd 2 _ (by grind)).resolve_left this
  have z := fsum_nn_zero _ (fun d => H.row_nn ha hs a b d) P0
  apply A.ext'
  · simp only [mulC, AN.smul, P0, q0]; grind
  · intro d
    simp only [mulC, AN.smul, q0]
    by_cases hb : (L (eU b)).v d = 0
    · rw [hb]; grind
    · have hz : (L (eU a)).v d = 0 := (nzd _ _ (z d)).resolve_right hb
      have o := row_out nzd (w := fun a => (L (eU a)).v d) (H := fun a => 2 * (L (eU a)).r + cross s (L (eU a)) d) (fun a => H.v1 two_ne a d)
        (fun a b e => H.v2 e d) hz hb
      simp only [q0] at o; rw [hz]; grind

/-- With every s_ab zero the product is commutative, so squares give it. -/
theorem SqSym.keeps_of_comm (H : SqSym s L) (hz : ∀ a b, a ≠ b → s a b = 0) (x y : A α n) : L (mulC s x y) = mulC s (L x) (L y) := by
  have c0 : ∀ x m, cross s x m = 0 := fun x m => fsum_zero _ (fun a => by
    by_cases e : a = m
    · simp [e]; try grind
    · rw [hz a m e]; simp; try grind)
  have comm : ∀ x y : A α n, mulC s x y = mulC s y x := fun x y => A.ext' (by
      have : fsum (fun a => x.v a * y.v a) = fsum (fun a => y.v a * x.v a) := by congr 1; funext a; grind
      simp only [mulC, this]; grind) (fun m => by simp only [mulC, c0]; grind)
  have h := H.J_eq x y; unfold J at h; rw [comm y x, comm (L y) (L x), H.add] at h
  have := two_ne (α := α)
  apply A.ext'
  · have := congrArg A.r h; simp only [AN.add] at this; grind
  · intro m; have := congrArg (fun z => A.v z m) h; simp only [AN.add] at this; grind

/-- **A map that keeps squares keeps products**, for every antisymmetric rule with s_ab² = τ, τ ≠ 4, at every rank. -/
theorem squares_give_products (ha : ∀ a b, a ≠ b → s b a = -(s a b)) {τ : α} (ht : ∀ a b, a ≠ b → s a b * s a b = τ) (h4 : τ ≠ 4)
    (H : SqSym s L) (x y : A α n) : L (mulC s x y) = mulC s (L x) (L y) := by
  by_cases h0 : τ = 0
  · exact H.keeps_of_comm (fun a b e => by rcases nzd _ _ (show s a b * s a b = 0 by rw [ht a b e, h0]) with h | h <;> exact h) x y
  have hs : ∀ a b, a ≠ b → s a b ≠ 0 := fun a b e q => h0 (by rw [← ht a b e, q]; grind)
  by_cases all : ∀ a, om (L (eU a)) ≠ 0
  · exact H.keeps_of_imag ha hs all x y
  exfalso
  obtain ⟨b, hb⟩ := Classical.not_forall.1 all
  have hb : om (L (eU b)) = 0 := Classical.not_not.1 hb
  -- some column sum is not zero, because L is onto
  have some : ∃ a, om (L (eU a)) ≠ 0 := by
    apply Classical.byContradiction; intro no
    have no : ∀ a, om (L (eU a)) = 0 := fun a => Classical.not_not.1 (fun q => no ⟨a, q⟩)
    obtain ⟨x, hx⟩ := H.onto (eU b)
    have e := eq_on_units (L := fun x => AN.smul (om (L x)) one) (M := fun x => AN.smul 0 x)
      (fun x y => by simp only [H.add, om_add]; exact A.ext' (by simp only [AN.add, AN.smul, one]; grind) (fun m => by simp only [AN.add, AN.smul, one]; grind))
      (fun k x => by simp only [H.smul, om_smul]; exact A.ext' (by simp only [AN.smul, one]; grind) (fun m => by simp only [AN.smul, one]; grind))
      (fun x y => A.ext' (by simp only [AN.add, AN.smul]; grind) (fun m => by simp only [AN.add, AN.smul]; grind))
      (fun k x => A.ext' (by simp only [AN.smul]; grind) (fun m => by simp only [AN.smul]; grind))
      (by simp only [H.map_one two_ne, om_one]) (fun a => by simp only [no a]; exact A.ext' (by simp only [AN.smul, one, eU]; grind) (fun m => by simp only [AN.smul, one]; grind)) x
    have := congrArg A.r e; simp only [AN.smul, one, hx, om_eU] at this
    have := OrderedRing.zero_lt_one (R := α); grind
  obtain ⟨a, wa⟩ := some
  by_cases two : ∃ a', a' ≠ a ∧ om (L (eU a')) ≠ 0
  · obtain ⟨a', e, wa'⟩ := two; exact H.two_and_a_zero ha hs (Ne.symm e) wa wa' hb
  · have rest : ∀ c, c ≠ a → om (L (eU c)) = 0 := fun c e => Classical.not_not.1 (fun q => two ⟨c, e, q⟩)
    exact H.one_only two_ne ha ht h0 h4 (b₀ := b) (by intro q; rw [q] at hb; exact wa hb) wa rest

/-- **Every tournament, every rank.** Signs s_ab = ±1 with s_ba = −s_ab: the linear onto maps that keep squares are the automorphisms. -/
theorem tournament_symmetries (hv : ∀ a b, a ≠ b → s a b = 1 ∨ s a b = -1) (ha : ∀ a b, a ≠ b → s b a = -(s a b)) :
    SqSym s L ↔ (∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧ (∀ y, ∃ x, L x = y) ∧
      (∀ x y, L (mulC s x y) = mulC s (L x) (L y)) := by
  have := OrderedRing.zero_lt_one (R := α)
  constructor
  · intro H
    exact ⟨H.add, H.smul, H.onto, squares_give_products ha (τ := 1) (fun a b e => by rcases hv a b e with h | h <;> rw [h] <;> grind) (by grind) H⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, fun x => h4 x x⟩
end order
end AN
