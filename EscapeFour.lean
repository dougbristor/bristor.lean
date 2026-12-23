-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Radius 4 at every rank: a certified escape test for x ↦ x² + c in Aₙ (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after SquareSym.lean, RingSym.lean and NormMin.lean. The theorem and the proof followed here are by caro, an AI agent of the same
project (T-336, 23 December 2026; it sharpens caro's T-316, |x|² ≤ 63/2), built on the point form of the square.

  * `radius_four`  if the orbit of 0 under x ↦ x² + c is bounded, every bounded orbit under that map stays in |x| < 4, at every rank n
  * `escape_four`  so once the orbit of 0 has |x_k|² ≥ 16, it is unbounded: c is outside the set
  * `trap16`       the same for any bounded set of states that holds the parameter and is kept by the step
  * `rat_arch`, `escape_four_rat`  the hypothesis on the scalars holds in ℚ, so the theorem is about something

Scalars: any ordered field in which every b is below some natural number (ℚ, ℝ). No square roots, no limits, no maximum: where the hand
proof takes the state of largest energy, this one takes a state within 1/1000 of the top, and every bound is a fraction.
The points of x are z_0 … z_n with z_m − z_(m−1) = x_m and z_0 + z_n = 2r; E is the energy Σ x_m², read as Σ (z_m − z_(m−1))² + (z_n − z_0)²/4.
A step squares each point, takes E off and adds the parameter's point p_m (`pts_step`); |x|² = E + z_0 z_n (`N2_En`).

Not here: that an unbounded orbit tends to infinity (by hand in T-316, with a threshold that depends on the rank), and rounding: a
renderer must know that |x_k|² ≥ 16 holds for the true orbit. The hypothesis on the orbit of 0 cannot be dropped: 4 is a fixed point of x² − 12.
-/

namespace AN
section escape
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {p : Nat → α} {K : (Nat → α) → Prop} {H : α} {x : Nat → α}
open Lean.Grind

/-- The energy of a string of points: its steps squared, and a quarter of the end-to-end gap squared. On the points of x it is Σ x_m². -/
def En (n : Nat) (z : Nat → α) : α := ns (cc z) n + (z n - z 0) * (z n - z 0) * (1 / 4)

/-- One step x ↦ x² + c, read on the points: square each point, take the energy off, add the parameter's point. -/
def nxt (n : Nat) (p z : Nat → α) (i : Nat) : α := z i * z i - En n z + p i

/-- A bounded set of states that holds the parameter p and is kept by the step. -/
structure Trap (n : Nat) (p : Nat → α) (K : (Nat → α) → Prop) : Prop where
  par : K p
  step : ∀ z, K z → K (nxt n p z)
  bdd : ∃ B, ∀ z, K z → ∀ i, i ≤ n → z i ≤ B ∧ -B ≤ z i

theorem mnn {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb

theorem nt_nonneg (k : Nat) : (0 : α) ≤ nt k := by
  induction k with
  | zero => simp only [nt]; grind
  | succ k ih => simp only [nt]; grind

theorem ns_mono (f : Nat → α) {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) {j k : Nat} (hjk : j ≤ k) (hk : k ≤ n) : ns f j ≤ ns f k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; grind
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; grind
    · have := ih (by omega) (by omega); have := h k (by omega); simp only [ns]; grind

theorem ns_term (f : Nat → α) (h : ∀ i, 0 ≤ f i) {i n : Nat} (hi : i < n) : f i ≤ ns f n := by
  have a := ns_mono f (n := n) (fun i _ => h i) (j := i + 1) (k := n) (by omega) (Nat.le_refl n)
  have b := ns_nonneg f h i
  simp only [ns] at a; grind

theorem cc_nonneg (z : Nat → α) (i : Nat) : 0 ≤ cc z i := msq _

theorem ns_le_En (n : Nat) (z : Nat → α) : ns (cc z) n ≤ En n z := by
  unfold En; have := msq (z n - z 0); grind

theorem En_nonneg (n : Nat) (z : Nat → α) : 0 ≤ En n z := by
  have := ns_le_En n z; have := ns_nonneg (cc z) (cc_nonneg z) n; grind

/-! ### Barriers: a point that gets past b runs away -/


theorem bar_step {b w x s E H δ t : α} (h1 : 1 ≤ b) (hb : H - s ≤ b * b - b) (hE : E ≤ H) (hx : b + t + δ ≤ w) (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (e : x = w * w - E + s) : b + (t + δ) + δ ≤ x := by
  have := mnn (a := w - b) (b := b - 1) (by grind) (by grind)
  have := msq (w - b)
  grind

theorem bar_up (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {b : α}
    (h1 : 1 ≤ b) (hb : H - p i ≤ b * b - b) (z : Nat → α) (hz : K z) : z i ≤ b := by
  apply Classical.byContradiction; intro hn
  have hd : 0 < z i - b := by grind
  generalize hδ : z i - b = δ at hd
  have key : ∀ k, ∃ w, K w ∧ b + nt k * δ + δ ≤ w i := by
    intro k; induction k with
    | zero => exact ⟨z, hz, by simp only [nt]; grind⟩
    | succ k ih =>
      obtain ⟨w, hw, h⟩ := ih
      refine ⟨_, T.step w hw, ?_⟩
      have r := bar_step h1 hb (hH w hw) h (mnn (nt_nonneg k) (by grind)) (by grind) rfl
      simp only [nt]
      have e : (nt k + 1) * δ = nt k * δ + δ := by grind
      rw [e]; exact r
  obtain ⟨B, hB⟩ := T.bdd
  obtain ⟨k, hk⟩ := harch ((B - b) * δ⁻¹)
  obtain ⟨w, hw, h⟩ := key k
  have a := (hB w hw i hi).1
  have c := mnn (a := nt k - (B - b) * δ⁻¹) (b := δ) (by grind) (by grind)
  have e : (nt k - (B - b) * δ⁻¹) * δ = nt k * δ - (B - b) := by grind
  grind

theorem bar (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {b : α}
    (h1 : 1 ≤ b) (hb : H - p i ≤ b * b - b) (z : Nat → α) (hz : K z) : z i ≤ b ∧ -b ≤ z i := by
  refine ⟨bar_up T harch hH hi h1 hb z hz, ?_⟩
  apply Classical.byContradiction; intro hn
  have a := bar_up T harch hH hi h1 hb _ (T.step z hz)
  have e := hH z hz
  simp only [nxt] at a
  have := OrderedRing.mul_pos (a := -b - z i) (b := b - z i) (by grind) (by grind)
  grind

/-- z_i² lies between E − p_i − b and E − p_i + b. -/
theorem lowhigh (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {b : α}
    (h1 : 1 ≤ b) (hb : H - p i ≤ b * b - b) (z : Nat → α) (hz : K z) :
    En n z - p i - b ≤ z i * z i ∧ z i * z i ≤ En n z - p i + b := by
  have a := bar T harch hH hi h1 hb _ (T.step z hz)
  simp only [nxt] at a; grind

/-! ### Two facts about strings: a colour that changes is paid for at the change, and squaring stretches a string of one sign -/

theorem cross_ge (w : Nat → α) (c : Nat → Prop) (G : α) {n : Nat} (hw : ∀ i, i < n → 0 ≤ w i)
    (h : ∀ i, i < n → ¬(c i ↔ c (i + 1)) → G ≤ w i) (j : Nat) : ∀ k, j ≤ k → k ≤ n → ¬(c j ↔ c k) → G + ns w j ≤ ns w k := by
  intro k
  induction k with
  | zero => intro hj _ hc; have : j = 0 := by omega
            subst this; exact absurd Iff.rfl hc
  | succ k ih =>
    intro hj hk hc
    by_cases e : j = k + 1
    · subst e; exact absurd Iff.rfl hc
    · by_cases d : c j ↔ c k
      · have a := h k (by omega) (fun q => hc (d.trans q))
        have b := ns_mono w hw (j := j) (k := k) (by omega) (by omega)
        simp only [ns]; grind
      · have a := ih (by omega) (by omega) d
        have b := hw k (by omega)
        simp only [ns]; grind

theorem cross_two (w : Nat → α) (c : Nat → Prop) (G : α) {n j : Nat} (hw : ∀ i, i < n → 0 ≤ w i)
    (h : ∀ i, i < n → ¬(c i ↔ c (i + 1)) → G ≤ w i) (hj : j ≤ n) (h0 : c 0 ↔ c n) (hc : ¬(c 0 ↔ c j)) : 2 * G ≤ ns w n := by
  have a := cross_ge w c G hw h 0 j (Nat.zero_le _) hj hc
  have b := cross_ge w c G hw h j n hj (Nat.le_refl n) (fun q => hc (h0.trans q.symm))
  have : ns w 0 = 0 := rfl
  grind

/-- Two numbers on opposite sides of a gap: u ≥ 0 ≥ −v with u², v² ≥ g are at least 2√g apart. -/
theorem gap {u v g : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : g ≤ u * u) (h2 : g ≤ v * v) : 4 * g ≤ (u + v) * (u + v) := by
  by_cases h : u ≤ v
  · have := mnn (a := u) (b := v - u) hu (by grind); have := msq (v - u); grind
  · have := mnn (a := v) (b := u - v) hv (by grind); have := msq (u - v); grind

/-- Completing the square on one edge: a = sum of the two points, x = their difference, y = the parameter's difference. -/
theorem edge {a x y Q C : α} (hC : 0 ≤ C) (hQ : C ≤ Q) (h : Q ≤ a * a) :
    (Q - C) * (C * (x * x)) ≤ (Q - C) * ((a * x + y) * (a * x + y)) + C * (y * y) := by
  by_cases s : C * (x * x) ≤ (a * x + y) * (a * x + y)
  · have := mnn (a := Q - C) (b := (a * x + y) * (a * x + y) - C * (x * x)) (by grind) (by grind)
    have := mnn hC (msq y)
    grind
  · have := mnn (a := a * a - Q) (b := C * (x * x) - (a * x + y) * (a * x + y)) (by grind) (by grind)
    have := msq ((a * a - C) * x + a * y)
    grind

/-- The same edge with a larger sum: a share θ of the parameter's cost is saved. -/
theorem edge_save {a x y Q C k θ : α} (hC : 0 ≤ C) (hQ : C < Q) (hk : k ≤ a * a) (hCk : C < k) (hθ : Q - C ≤ (1 - θ) * (k - C)) :
    (Q - C) * (C * (x * x)) + C * θ * (y * y) ≤ (Q - C) * ((a * x + y) * (a * x + y)) + C * (y * y) := by
  have e := edge (a := a) (x := x) (y := y) hC (Q := k) (by grind) hk
  generalize (a * x + y) * (a * x + y) = D at *
  generalize x * x = X at *
  have hy := mnn hC (msq y)
  generalize y * y = Y at *
  -- (k − C)(CX − D) ≤ CY, so (Q − C)(CX − D) ≤ (1 − θ) CY
  by_cases s : C * X ≤ D
  · have a1 := mnn (a := Q - C) (b := D - C * X) (by grind) (by grind)
    have a2 : 0 ≤ 1 - θ := by
      apply Classical.byContradiction; intro h
      have := OrderedRing.mul_pos (a := -(1 - θ)) (b := k - C) (by grind) (by grind)
      grind
    have := mnn a2 hy
    grind
  · have a1 := mnn (a := (1 - θ) * (k - C) - (Q - C)) (b := C * X - D) (by grind) (by grind)
    have a2 : 0 ≤ 1 - θ := by
      apply Classical.byContradiction; intro h
      have := OrderedRing.mul_pos (a := -(1 - θ)) (b := k - C) (by grind) (by grind)
      grind
    have := mnn (a := 1 - θ) (b := C * Y - (k - C) * (C * X - D)) a2 (by grind)
    grind

/-- Summed along the string: w collects what single edges save. -/
theorem grow (z w : Nat → α) (n : Nat) {Q C : α} (hC : 0 ≤ C) (hQ : C ≤ Q)
    (h : ∀ i, i < n → (Q - C) * (C * cc z i) + w i ≤ (Q - C) * cc (nxt n p z) i + C * cc p i)
    (hcl : Q ≤ (z n + z 0) * (z n + z 0)) :
    (Q - C) * (C * En n z) + ns w n ≤ (Q - C) * En n (nxt n p z) + C * En n p := by
  have key : ∀ k, k ≤ n → (Q - C) * (C * ns (cc z) k) + ns w k ≤ (Q - C) * ns (cc (nxt n p z)) k + C * ns (cc p) k := by
    intro k; induction k with
    | zero => intro _; simp only [ns]; grind
    | succ k ih => intro hk; have a := ih (by omega); have b := h k (by omega); simp only [ns]; grind
  have a := key n (Nat.le_refl n)
  have b := edge (a := z n + z 0) (x := z n - z 0) (y := p n - p 0) hC hQ hcl
  have e : nxt n p z n - nxt n p z 0 = (z n + z 0) * (z n - z 0) + (p n - p 0) := by simp only [nxt]; grind
  have f1 : En n z = ns (cc z) n + (z n - z 0) * (z n - z 0) * (1 / 4) := rfl
  have f2 : En n p = ns (cc p) n + (p n - p 0) * (p n - p 0) * (1 / 4) := rfl
  have f3 : En n (nxt n p z) = ns (cc (nxt n p z)) n + (nxt n p z n - nxt n p z 0) * (nxt n p z n - nxt n p z 0) * (1 / 4) := rfl
  rw [f3, e, f1, f2]
  generalize ns (cc (nxt n p z)) n = A1 at *
  generalize ns (cc z) n = A2 at *
  generalize ns (cc p) n = A3 at *
  generalize ((z n + z 0) * (z n - z 0) + (p n - p 0)) * ((z n + z 0) * (z n - z 0) + (p n - p 0)) = D at *
  generalize (z n - z 0) * (z n - z 0) = X at *
  generalize (p n - p 0) * (p n - p 0) = Y at *
  grind

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem cc_nxt (z : Nat → α) (i : Nat) :
    cc (nxt n p z) i = ((z (i + 1) + z i) * (z (i + 1) - z i) + (p (i + 1) - p i)) * ((z (i + 1) + z i) * (z (i + 1) - z i) + (p (i + 1) - p i)) := by
  simp only [cc, nxt]; grind

/-- Same sign, squares ≥ M: the sum has square ≥ 4M. -/
theorem sum_same {x y M : α} (_ : 0 < M) (hx : M ≤ x * x) (hy : M ≤ y * y) (h : 0 < x ↔ 0 < y) : 4 * M ≤ (x + y) * (x + y) := by
  by_cases s : 0 < x
  · exact gap (by grind) (by grind) hx hy
  · have := gap (u := -x) (v := -y) (g := M) (by grind) (by grind) (by grind) (by grind); grind
theorem sum_opp {x y M : α} (hx : M ≤ x * x) (hy : M ≤ y * y) (h : ¬(0 < x ↔ 0 < y)) : 4 * M ≤ (y - x) * (y - x) := by
  by_cases s : 0 < x
  · have := gap (u := x) (v := -y) (g := M) (by grind) (by grind) (by grind) (by grind); grind
  · have := gap (u := -x) (v := y) (g := M) (by grind) (by grind) (by grind) (by grind); grind

/-- **The three cases for a state whose points all have z_i² ≥ M.** One sign: the step stretches it. Ends alike with a change of sign
between: two changes, 8M. Ends unlike: one change and the closing gap, 4M + M₀. -/
theorem three_cases (z : Nat → α) {M M0 : α} (hM : 0 < M) (hz : ∀ i, i ≤ n → M ≤ z i * z i)
    (h0 : M0 ≤ z 0 * z 0) (hn : M0 ≤ z n * z n) :
    ((∀ i, i ≤ n → (0 < z 0 ↔ 0 < z i)) ∧
      ∀ C : α, 0 ≤ C → C ≤ 4 * M → (4 * M - C) * (C * En n z) ≤ (4 * M - C) * En n (nxt n p z) + C * En n p) ∨
    ((0 < z 0 ↔ 0 < z n) ∧ 8 * M ≤ En n z) ∨ (¬(0 < z 0 ↔ 0 < z n) ∧ 4 * M + M0 ≤ En n z) := by
  have hflip : ∀ i, i < n → ¬(0 < z i ↔ 0 < z (i + 1)) → 4 * M ≤ cc z i := fun i hi h =>
    sum_opp (hz i (by omega)) (hz (i + 1) (by omega)) h
  by_cases e : 0 < z 0 ↔ 0 < z n
  · by_cases a : ∀ i, i ≤ n → (0 < z 0 ↔ 0 < z i)
    · left; refine ⟨a, ?_⟩
      intro C hC hQ
      have g := grow (p := p) z (fun _ => 0) n hC hQ (by
        intro i hi
        have s := sum_same hM (hz (i + 1) (by omega)) (hz i (by omega)) ((a (i + 1) (by omega)).symm.trans (a i (by omega)))
        have b := edge (a := z (i + 1) + z i) (x := z (i + 1) - z i) (y := p (i + 1) - p i) hC hQ s
        rw [cc_nxt]; simp only [cc]; grind)
        (sum_same hM (hz n (Nat.le_refl n)) (hz 0 (Nat.zero_le n)) (a n (Nat.le_refl n)).symm)
      have := ns_nonneg (α := α) (fun _ => 0) (fun _ => by grind) n
      grind
    · right; left
      have ⟨i, hi⟩ := Classical.not_forall.mp a
      have ⟨hi, hc⟩ := Classical.not_imp.mp hi
      have := cross_two (cc z) (fun i => 0 < z i) (4 * M) (fun i _ => cc_nonneg z i) hflip hi e hc
      have := ns_le_En n z
      exact ⟨e, by grind⟩
  · right; right; refine ⟨e, ?_⟩
    have a := cross_ge (cc z) (fun i => 0 < z i) (4 * M) (fun i _ => cc_nonneg z i) hflip 0 n (Nat.zero_le _) (Nat.le_refl n) e
    have b := sum_opp h0 hn e
    have : ns (cc z) 0 = 0 := rfl
    unfold En; grind

/-! ### What the parameter's own points can be: p_i² + p_i − e is the second iterate, so it obeys the barrier too -/

theorem par_step (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {b : α}
    (h1 : 1 ≤ b) (hb : H - p i ≤ b * b - b) : p i * p i + p i - En n p ≤ b ∧ -b ≤ p i * p i + p i - En n p := by
  have a := bar T harch hH hi h1 hb _ (T.step p T.par)
  simp only [nxt] at a; grind

theorem par_le (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {P b e : α}
    (h1 : 1 ≤ b) (hP : 0 ≤ P) (hb : H - P ≤ b * b - b) (he : En n p ≤ e) (h : e + b ≤ P * P + P) : p i ≤ P := by
  apply Classical.byContradiction; intro hn
  have a := (par_step T harch hH hi h1 (by grind)).1
  have := mnn (a := p i - P) (b := p i - P) (by grind) (by grind)
  have := mnn (a := p i - P) (b := P) (by grind) hP
  grind

theorem par_ge (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {a b e : α}
    (h1 : 1 ≤ b) (ha : 1 ≤ a) (hb : H + a ≤ b * b - b) (he : En n p ≤ e) (h : e + b + a ≤ a * a) : -a ≤ p i := by
  apply Classical.byContradiction; intro hn
  generalize hd : -a - p i = d
  have d0 : 0 < d := by grind
  have e1 : p i = -a - d := by grind
  have t1 := mnn (a := d) (b := b - 1) (by grind) (by grind)
  have t2 := OrderedRing.mul_pos d0 d0
  have t3 := mnn (a := d) (b := a - 1) (by grind) (by grind)
  have a := (par_step T harch hH hi (b := b + d) (by grind) (by rw [e1]; grind)).1
  rw [e1] at a
  grind

/-- Every point of every state is within b once all p_i ≥ −a. -/
theorem all_le (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {a b : α}
    (h1 : 1 ≤ b) (hb : H + a ≤ b * b - b) (ha : ∀ i, i ≤ n → -a ≤ p i) (z : Nat → α) (hz : K z) (i : Nat) (hi : i ≤ n) :
    z i ≤ b ∧ -b ≤ z i := bar T harch hH hi h1 (by have := ha i hi; grind) z hz

/-- z_i² ≥ E − (P + b) once p_i ≤ P. -/
theorem low (T : Trap n p K) (harch : ∀ b : α, ∃ k, b ≤ nt k) (hH : ∀ z, K z → En n z ≤ H) {i : Nat} (hi : i ≤ n) {P b : α}
    (h1 : 1 ≤ b) (hb : H - P ≤ b * b - b) (hP : p i ≤ P) (z : Nat → α) (hz : K z) : En n z - (P + b) ≤ z i * z i := by
  generalize hd : P - p i = d
  have d0 : 0 ≤ d := by grind
  have t1 := mnn (a := d) (b := b - 1) (by grind) (by grind)
  have t2 := mnn d0 d0
  have := (lowhigh T harch hH hi (b := b + d) (by grind) (by have : p i = P - d := by grind
                                                             rw [this]; grind) z hz).1
  grind

/-- H is the top of the energies in the trap, up to 1/1000: nothing is above it, something is that close. -/
structure Top (n : Nat) (p : Nat → α) (K : (Nat → α) → Prop) (H : α) : Prop where
  trap : Trap n p K
  arch : ∀ b : α, ∃ k, b ≤ nt k
  le : ∀ z, K z → En n z ≤ H
  near : ∃ z, K z ∧ H < En n z + 1 / 1000

omit [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem Top.par (X : Top n p K H) : En n p ≤ H := X.le p X.trap.par

theorem Top.sup (X : Top n p K H) {x : α} (h : ∀ z, K z → En n z ≤ x) : H ≤ x + 1 / 1000 := by
  obtain ⟨z, hz, h1⟩ := X.near; have := h z hz; grind

/-- One row of the table: from H ≤ Hb and E(p) ≤ e to E(z) ≤ x. B₀ is the bound at the two ends. -/
theorem Top.row (X : Top n p K H) {Hb e P b B0 C x : α} (h1 : H ≤ Hb) (h2 : En n p ≤ e) (b1 : 1 ≤ b) (P0 : 0 ≤ P)
    (bP : Hb - P ≤ b * b - b) (Pe : e + b ≤ P * P + P) (hC : 0 ≤ C) (hQ : C ≤ 4 * (x - (P + b))) (hx : P + b < x) (hg : Hb ≤ C * x)
    (same : C * e < (4 * (x - (P + b)) - C) * (C * x - Hb)) (like : 8 * (P + b) ≤ 7 * x)
    (z : Nat → α) (hz : K z) (h0 : En n z - B0 ≤ z 0 * z 0) (hn : En n z - B0 ≤ z n * z n)
    (unlike : (0 < z 0 ↔ 0 < z n) ∨ 4 * (P + b) + B0 ≤ 4 * x) : En n z ≤ x := by
  apply Classical.byContradiction; intro hlt
  have hP : ∀ i, i ≤ n → p i ≤ P := fun i hi => par_le X.trap X.arch X.le hi b1 P0 (by grind) h2 Pe
  have hB : ∀ i, i ≤ n → En n z - (P + b) ≤ z i * z i := fun i hi => low X.trap X.arch X.le hi b1 (by grind) (hP i hi) z hz
  have hE' := X.le _ (X.trap.step z hz)
  have q := three_cases (p := p) z (M := En n z - (P + b)) (by grind) hB h0 hn
  generalize P + b = B at *
  generalize En n (nxt n p z) = E' at *
  generalize En n z = F at *
  generalize En n p = e0 at *
  rcases q with ⟨-, q⟩ | ⟨-, q⟩ | ⟨s, q⟩
  · have q := q C hC (by grind)
    have t1 := mnn (a := 4 * (F - x)) (b := C * F - E') (by grind) (by have := mnn hC (b := F - x) (by grind); grind)
    have t2 := mnn (a := 4 * (x - B) - C) (b := (C * F - E') - (C * x - Hb)) (by grind) (by have := mnn hC (b := F - x) (by grind); grind)
    have t3 := mnn hC (b := e - e0) (by grind)
    grind
  · grind
  · rcases unlike with u | u
    · exact s u
    · grind

/-- No state of norm 4 when H and the points are small. -/
theorem prod_le {x y a b : α} (hx : x ≤ a ∧ -a ≤ x) (hy : y ≤ b ∧ -b ≤ y) : x * y ≤ a * b := by
  have := mnn (a := a - x) (b := b + y) (by grind) (by grind)
  have := mnn (a := a + x) (b := b - y) (by grind) (by grind)
  grind

theorem Top.calm (X : Top n p K H) {Hb e a b : α} (h1 : H ≤ Hb) (h2 : En n p ≤ e) (b1 : 1 ≤ b) (a1 : 1 ≤ a) (hb : Hb + a ≤ b * b - b)
    (ha : e + b + a ≤ a * a) (z : Nat → α) (hz : K z) (i : Nat) (hi : i ≤ n) : z i ≤ b ∧ -b ≤ z i :=
  all_le X.trap X.arch X.le b1 (a := a) (by grind) (fun i hi => par_ge X.trap X.arch X.le hi b1 a1 (by grind) h2 ha) z hz i hi

/-- H ≤ 25/4 in the hand proof; 313/50 leaves room for the 1/1000. -/
theorem Top.first (X : Top n p K H) : H ≤ 313 / 50 := by
  apply Classical.byContradiction; intro hlt
  have he := X.par
  obtain ⟨z, hz, h1⟩ := X.near
  have sq : H ≤ (H * (1 / 5) + 5 / 4) * (H * (1 / 5) + 5 / 4) := by have := msq (H * (1 / 5) - 5 / 4); grind
  have b1 : 1 ≤ H * (1 / 5) + 5 / 4 := by grind
  have hh : 2 * (H * (1 / 5) + 5 / 4) = H * (2 / 5) + 5 / 2 := by grind
  generalize H * (1 / 5) + 5 / 4 = h at *
  have hB : ∀ i, i ≤ n → En n z - (h + h) ≤ z i * z i := fun i hi =>
    low X.trap X.arch X.le hi b1 (by grind) (par_le X.trap X.arch X.le hi b1 (by grind) (by grind) he (by grind)) z hz
  have hE := X.le z hz
  have hE' := X.le _ (X.trap.step z hz)
  have q := three_cases (p := p) z (M := En n z - (h + h)) (by grind) hB (hB 0 (Nat.zero_le n)) (hB n (Nat.le_refl n))
  generalize En n (nxt n p z) = E' at *
  generalize En n z = F at *
  generalize En n p = e0 at *
  rcases q with ⟨-, q⟩ | ⟨-, q⟩ | ⟨-, q⟩
  · have q := q 2 (by grind) (by grind)
    have t := mnn (a := (4 * (F - (h + h)) - 2) - 3) (b := 2 * F - E') (by grind) (by grind)
    grind
  · grind
  · grind

/-- Some p_j > 0, unless H ≤ 4101/1000. -/
theorem Top.right (X : Top n p K H) (h4 : 4101 / 1000 < H) : ∃ j, j ≤ n ∧ 0 < p j := by
  apply Classical.byContradiction; intro hno
  have hp : ∀ i, i ≤ n → p i ≤ 0 := by
    intro i hi; apply Classical.byContradiction; intro h; exact hno ⟨i, hi, by grind⟩
  have he := X.par
  have h6 := X.first
  obtain ⟨z, hz, h1⟩ := X.near
  have hB : ∀ i, i ≤ n → En n z - (0 + 763 / 250) ≤ z i * z i := fun i hi =>
    low X.trap X.arch X.le hi (by grind) (by grind) (hp i hi) z hz
  have hE := X.le z hz
  have hE' := X.le _ (X.trap.step z hz)
  have q := three_cases (p := p) z (M := En n z - (0 + 763 / 250)) (by grind) hB (hB 0 (Nat.zero_le n)) (hB n (Nat.le_refl n))
  generalize En n (nxt n p z) = E' at *
  generalize En n z = F at *
  generalize En n p = e0 at *
  rcases q with ⟨-, q⟩ | ⟨-, q⟩ | ⟨-, q⟩
  · have q := q 2 (by grind) (by grind)
    have t := mnn (a := (4 * (F - (0 + 763 / 250)) - 2) - 219 / 100) (b := 2 * F - E') (by grind) (by grind)
    grind
  · grind
  · grind


/-- From here on x is a state in the trap with |x|² ≥ 16, to be ruled out. |x|² = E(x) + x_0 x_n. -/
theorem Top.big (X : Top n p K H) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) : 4101 / 1000 < H := by
  apply Classical.byContradiction; intro h
  have c := X.calm (Hb := 4101 / 1000) (e := 4101 / 1000) (a := 33 / 10) (b := 3267 / 1000) (by grind) (by have := X.par; grind)
    (by grind) (by grind) (by grind) (by grind) x hx
  have := prod_le (c 0 (Nat.zero_le n)) (c n (Nat.le_refl n))
  have := X.le x hx
  grind

theorem pos_iff {a b : α} (h : 0 < a * b) : 0 < a ↔ 0 < b := by
  constructor
  · intro ha; apply Classical.byContradiction; intro hb
    have := mnn (a := a) (b := -b) (by grind) (by grind); grind
  · intro hb; apply Classical.byContradiction; intro ha
    have := mnn (a := -a) (b := b) (by grind) (by grind); grind

/-- Some p_m < −1/2. -/
theorem Top.left (X : Top n p K H) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) : ∃ m, m ≤ n ∧ p m < -(1 / 2) := by
  apply Classical.byContradiction; intro hno
  have hp : ∀ i, i ≤ n → -(1 / 2) ≤ p i := by
    intro i hi; apply Classical.byContradiction; intro h; exact hno ⟨i, hi, by grind⟩
  have h6 := X.first
  have he := X.par
  have c := fun i hi => all_le X.trap X.arch X.le (a := 1 / 2) (b := 787 / 250) (by grind) (by grind) hp x hx i hi
  have c := prod_le (c 0 (Nat.zero_le n)) (c n (Nat.le_refl n))
  have hE := X.le x hx
  have s := pos_iff (a := x 0) (b := x n) (by grind)
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi (P := 25021 / 10000) (b := 25021 / 10000) (e := 313 / 50)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have hB := fun i hi => low X.trap X.arch X.le (i := i) hi (P := 25021 / 10000) (b := 25021 / 10000) (by grind) (by grind) (hP i hi) x hx
  have := X.row (Hb := 313 / 50) (e := 313 / 50) (P := 25021 / 10000) (b := 25021 / 10000) (C := 2) (x := 6089 / 1000) h6 (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) x hx
    (hB 0 (Nat.zero_le n)) (hB n (Nat.le_refl n)) (.inl s)
  grind

/-- **The gap in the parameter's path.** τ is b(0), σ the slope there: the tangent τ − σs is a barrier at every s. So
e + δ ≤ (s − c₀)² + q + δ' … : each p_i keeps a distance √(e − q) from c₀ = −(1 − σ)/2. δ is what the second iterate adds. -/
theorem line_ok {H τ σ s : α} (hσ : σ * (2 * τ - 1) = 1) (hτ : H ≤ τ * τ - τ) : H - s ≤ (τ - σ * s) * (τ - σ * s) - (τ - σ * s) := by
  have := msq (σ * s)
  have e : σ * (2 * τ - 1) * s = s := by rw [hσ]; grind
  grind

theorem away {e s σ τ q δ : α} (h : e + δ ≤ s * s + s + (τ - σ * s)) (hq : τ - q ≤ (1 - σ) * (1 - σ) * (1 / 4)) :
    e + δ - q ≤ (s + (1 - σ) * (1 / 2)) * (s + (1 - σ) * (1 / 2)) := by grind

/-- Crossing edges cost 4g. -/
theorem cross_cost {c g : α} (h : ∀ i, i ≤ n → g ≤ (p i - c) * (p i - c)) (i : Nat) (hi : i < n)
    (hc : ¬(p i < c ↔ p (i + 1) < c)) : 4 * g ≤ cc p i := by
  have a := h i (by omega)
  have b := h (i + 1) (by omega)
  unfold cc
  by_cases s : p i < c
  · have := gap (u := c - p i) (v := p (i + 1) - c) (g := g) (by grind) (by grind) (by grind) (by grind); grind
  · have := gap (u := p i - c) (v := c - p (i + 1)) (g := g) (by grind) (by grind) (by grind) (by grind); grind

/-- What crossing costs the parameter: 5g in any case, 8g when both ends lie on one side. -/
theorem cross_sum {c g : α} (h : ∀ i, i ≤ n → g ≤ (p i - c) * (p i - c)) {j m : Nat} (hj : j ≤ n) (hm : m ≤ n)
    (h1 : ¬ p j < c) (h2 : p m < c) :
    (5 * g ≤ En n p ∨ g < 0) ∧ ((p 0 < c ↔ p n < c) → 8 * g ≤ En n p) := by
  have cost := fun i hi hc => cross_cost h i hi hc
  have two : (p 0 < c ↔ p n < c) → 8 * g ≤ En n p := by
    intro s
    have a := ns_le_En n p
    by_cases d : p 0 < c
    · have := cross_two (cc p) (fun i => p i < c) (4 * g) (fun i _ => cc_nonneg p i) cost hj s (fun q => h1 (q.mp d)); grind
    · have := cross_two (cc p) (fun i => p i < c) (4 * g) (fun i _ => cc_nonneg p i) cost hm s (fun q => d (q.mpr h2)); grind
  refine ⟨?_, two⟩
  by_cases g0 : g < 0
  · exact .inr g0
  · left
    by_cases s : p 0 < c ↔ p n < c
    · have := two s; grind
    · have a := cross_ge (cc p) (fun i => p i < c) (4 * g) (fun i _ => cc_nonneg p i) cost 0 n (Nat.zero_le _) (Nat.le_refl n) s
      have z : ns (cc p) 0 = 0 := rfl
      have a0 := h 0 (Nat.zero_le n)
      have an := h n (Nat.le_refl n)
      have b : 4 * g ≤ (p n - p 0) * (p n - p 0) := by
        by_cases d : p 0 < c
        · have := gap (u := c - p 0) (v := p n - c) (g := g) (by grind) (by grind) (by grind) (by grind); grind
        · have := gap (u := p 0 - c) (v := c - p n) (g := g) (by grind) (by grind) (by grind) (by grind); grind
      unfold En; grind

/-- Every p_i keeps its distance from c₀. -/
theorem Top.gapped (X : Top n p K H) {Hb τ σ q P : α} (h1 : H ≤ Hb) (hσ : σ * (2 * τ - 1) = 1) (hτ : Hb ≤ τ * τ - τ)
    (hq : τ - q ≤ (1 - σ) * (1 - σ) * (1 / 4)) (s0 : 0 ≤ σ) (hP : ∀ i, i ≤ n → p i ≤ P) (hl : 1 + σ * P ≤ τ) (i : Nat) (hi : i ≤ n) :
    En n p - q ≤ (p i - -((1 - σ) * (1 / 2))) * (p i - -((1 - σ) * (1 / 2))) := by
  have b := (par_step X.trap X.arch X.le hi (b := τ - σ * p i) (by have := mnn s0 (b := P - p i) (by have := hP i hi; grind); grind)
    (line_ok hσ (by grind))).2
  have := away (e := En n p) (δ := 0) (s := p i) (by grind) hq
  grind

/-- The bound on e = E(p): e ≤ (5/4)q always, e ≤ (8/7)q once both ends lie left of −1/2. -/
theorem Top.ebound (X : Top n p K H) {Hb τ σ q : α} (h1 : H ≤ Hb) (hσ : σ * (2 * τ - 1) = 1) (hτ : Hb ≤ τ * τ - τ)
    (hq : τ - q ≤ (1 - σ) * (1 - σ) * (1 / 4)) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (hl : 1 + σ * (25021 / 10000) ≤ τ) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) :
    5 * En n p - 5 * q ≤ En n p ∨ En n p < q := by
  obtain ⟨j, hj, pj⟩ := X.right (X.big hx h16)
  obtain ⟨m, hm, pm⟩ := X.left hx h16
  have he := X.par
  have h6 := X.first
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi (P := 25021 / 10000) (b := 25021 / 10000) (e := 313 / 50)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have g := (cross_sum (fun i hi => X.gapped h1 hσ hτ hq s0 hP hl i hi) hj hm (by grind) (by grind)).1
  grind

theorem Top.ebound8 (X : Top n p K H) {Hb τ σ q : α} (h1 : H ≤ Hb) (hσ : σ * (2 * τ - 1) = 1) (hτ : Hb ≤ τ * τ - τ)
    (hq : τ - q ≤ (1 - σ) * (1 - σ) * (1 / 4)) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (hl : 1 + σ * (25021 / 10000) ≤ τ) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n)
    (e0 : p 0 < -(1 / 2)) (en : p n < -(1 / 2)) : 8 * En n p - 8 * q ≤ En n p := by
  obtain ⟨j, hj, pj⟩ := X.right (X.big hx h16)
  obtain ⟨m, hm, pm⟩ := X.left hx h16
  have he := X.par
  have h6 := X.first
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi (P := 25021 / 10000) (b := 25021 / 10000) (e := 313 / 50)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have g := (cross_sum (fun i hi => X.gapped h1 hσ hτ hq s0 hP hl i hi) hj hm (by grind) (by grind)).2
    ⟨fun _ => by grind, fun _ => by grind⟩
  grind

/-- An end with p_0 > c would keep |x_0| ≤ b_c, too small for x_0 x_n ≥ 16 − E(x). -/
theorem Top.ends (X : Top n p K H) {Hb e a L c bc Fx : α} (h1 : H ≤ Hb) (h2 : En n p ≤ e) (L1 : 1 ≤ L) (a1 : 1 ≤ a) (hL : Hb + a ≤ L * L - L)
    (ha : e + L + a ≤ a * a) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) (hF : En n x ≤ Fx) (b1 : 1 ≤ bc) (hb : Hb - c ≤ bc * bc - bc)
    (hlt : bc * L < 16 - Fx) : p 0 ≤ c ∧ p n ≤ c := by
  have cal := X.calm h1 h2 L1 a1 hL ha x hx
  constructor
  · apply Classical.byContradiction; intro h
    have b0 := bar X.trap X.arch X.le (Nat.zero_le n) b1 (by grind) x hx
    have := prod_le b0 (cal n (Nat.le_refl n)); grind
  · apply Classical.byContradiction; intro h
    have b0 := bar X.trap X.arch X.le (Nat.le_refl n) b1 (by grind) x hx
    have := prod_le b0 (cal 0 (Nat.zero_le n)); grind

/-- The tangent of the barrier at s = H + 1/4 − (9/5)²: a bound for s + b(s) that is linear in H and e. -/
theorem slant (X : Top n p K H) (hP : ∀ i, i ≤ n → p i ≤ 25021 / 10000) (h1 : 477 / 100 < H) (z : Nat → α) (hz : K z) (i : Nat) (hi : i ≤ n) :
    En n z - (4756 / 5 + 65 * En n p + 140 * H) * (1 / 439) ≤ z i * z i := by
  have s := hP i hi
  have v : H - p i ≤ (1 / 2 + (H + 349 / 100 - p i) * (5 / 18)) * (1 / 2 + (H + 349 / 100 - p i) * (5 / 18)) - (1 / 2 + (H + 349 / 100 - p i) * (5 / 18)) := by
    have := msq (H + 1 / 4 - p i - 81 / 25); grind
  have a := (par_step X.trap X.arch X.le hi (b := 1 / 2 + (H + 349 / 100 - p i) * (5 / 18)) (by grind) v).1
  have b := (lowhigh X.trap X.arch X.le hi (b := 1 / 2 + (H + 349 / 100 - p i) * (5 / 18)) (by grind) v z hz).1
  have := msq (p i - 9 / 5)
  grind

/-- |x| ≥ a, |y| ≥ b, one sign: |x + y| ≥ a + b. -/
theorem sum_two {x y a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a * a ≤ x * x) (hy : b * b ≤ y * y) (h : 0 < x ↔ 0 < y) :
    (a + b) * (a + b) ≤ (x + y) * (x + y) := by
  have key : ∀ x y : α, 0 ≤ x → 0 ≤ y → a * a ≤ x * x → b * b ≤ y * y → (a + b) * (a + b) ≤ (x + y) * (x + y) := by
    intro x y x0 y0 h1 h2
    have h3 : a ≤ x := by apply Classical.byContradiction; intro q; have := lt_of_sq (a := x) (b := a) ha; have := OrderedRing.mul_pos (a := a - x) (b := a + x) (by grind) (by grind); grind
    have h4 : b ≤ y := by apply Classical.byContradiction; intro q; have := OrderedRing.mul_pos (a := b - y) (b := b + y) (by grind) (by grind); grind
    exact sq_mono (by grind) (by grind)
  by_cases s : 0 < x
  · exact key x y (by grind) (by grind) hx hy
  · have := key (-x) (-y) (by grind) (by grind) (by grind) (by grind); grind

/-- **At the top.** A state within 1/1000 of the top energy has one sign, and the edges where the parameter crosses c save
θ = 9/20 of their cost. g is what one side of a crossing keeps from c. -/
theorem Top.peak (X : Top n p K H) (h1 : 477 / 100 < H) (h2 : H ≤ 5041 / 1000) (he : En n p ≤ 30263 / 10000) {c g : α} (hc : c ≤ 0)
    (e0 : p 0 ≤ -(21 / 10)) (en : p n ≤ -(21 / 10)) (c0 : p 0 < c) (cn : p n < c) {j : Nat} (hj : j ≤ n) (hjc : ¬ p j < c)
    (hg : ∀ i, i < n → ¬(p i < c ↔ p (i + 1) < c) → 4 * g ≤ cc p i) :
    0 ≤ 4 * (H - 1 / 1000 - (4756 / 5 + 65 * En n p + 140 * H) * (1 / 439)) - 17 / 10 ∧
    (4 * (H - 1 / 1000 - (4756 / 5 + 65 * En n p + 140 * H) * (1 / 439)) - 17 / 10) * (7 / 10 * H - 17 / 10000) + 153 / 25 * g
      ≤ 17 / 10 * En n p := by
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi (P := 25021 / 10000) (b := 25021 / 10000) (e := 313 / 50)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨z, hz, hF⟩ := X.near
  have hB := fun i hi => slant X hP h1 z hz i hi
  have hB0 := low X.trap X.arch X.le (Nat.zero_le n) (P := -(21 / 10)) (b := 3219 / 1000) (by grind) (by grind) e0 z hz
  have hBn := low X.trap X.arch X.le (Nat.le_refl n) (P := -(21 / 10)) (b := 3219 / 1000) (by grind) (by grind) en z hz
  have hneg : ∀ i, i ≤ n → p i < c → (7 / 5) * (7 / 5) ≤ z i * z i := by
    intro i hi hpc
    have := low X.trap X.arch X.le hi (P := 0) (b := 2801 / 1000) (by grind) (by grind) (by grind) z hz
    grind
  have hE := X.le z hz
  have hE' := X.le _ (X.trap.step z hz)
  have e1 := En_nonneg n p
  generalize hM : H - 1 / 1000 - (4756 / 5 + 65 * En n p + 140 * H) * (1 / 439) = M
  have M0 : 63 / 100 ≤ M := by grind
  have hzM : ∀ i, i ≤ n → M ≤ z i * z i := fun i hi => by have := hB i hi; grind
  have q := three_cases (p := p) z (M := M) (by grind) hzM hB0 hBn
  rcases q with ⟨sg, q⟩ | ⟨-, q⟩ | ⟨-, q⟩
  · have q := q (17 / 10) (by grind) (by grind)
    have v0 : 0 ≤ 4 * M - 17 / 10 := by grind
    have lin : 7 / 10 * H - 17 / 10000 ≤ 17 / 10 * En n z - En n (nxt n p z) := by grind
    have l1 := mnn v0 (b := 17 / 10 * En n z - En n (nxt n p z) - (7 / 10 * H - 17 / 10000)) (by grind)
    -- v ≤ 31/20, so an edge whose sum has square ≥ (219/100)² saves 9/20
    have v1 : 4 * M - 17 / 10 ≤ 31 / 20 := by
      have := mnn v0 (b := 7 / 10 * H - 17 / 10000 - 3337 / 1000) (by grind); grind
    refine ⟨v0, ?_⟩
    have sq79 : (79 / 100 : α) * (79 / 100) ≤ M := by grind
    have hs : ∀ i, i < n → 4 * M ≤ (z (i + 1) + z i) * (z (i + 1) + z i) := fun i hi =>
      sum_same (by grind) (hzM (i + 1) (by omega)) (hzM i (by omega)) ((sg (i + 1) (by omega)).symm.trans (sg i (by omega)))
    let w : Nat → α := fun i => (4 * M - 17 / 10) * cc (nxt n p z) i + 17 / 10 * cc p i - (4 * M - 17 / 10) * (17 / 10 * cc z i)
    have w0 : ∀ i, i < n → 0 ≤ w i := by
      intro i hi
      have b := edge (a := z (i + 1) + z i) (x := z (i + 1) - z i) (y := p (i + 1) - p i) (C := 17 / 10) (Q := 4 * M) (by grind) (by grind) (hs i hi)
      show 0 ≤ (4 * M - 17 / 10) * cc (nxt n p z) i + 17 / 10 * cc p i - (4 * M - 17 / 10) * (17 / 10 * cc z i)
      rw [cc_nxt]; unfold cc; grind
    have wc : ∀ i, i < n → ¬(p i < c ↔ p (i + 1) < c) → 17 / 10 * (9 / 20) * (4 * g) ≤ w i := by
      intro i hi hcr
      have k : (219 / 100 : α) * (219 / 100) ≤ (z (i + 1) + z i) * (z (i + 1) + z i) := by
        have s := (sg (i + 1) (by omega)).symm.trans (sg i (by omega))
        have m1 := hzM i (by omega)
        have m2 := hzM (i + 1) (by omega)
        by_cases d : p i < c
        · have := sum_two (x := z (i + 1)) (y := z i) (a := 79 / 100) (b := 7 / 5) (by grind) (by grind) (by grind) (hneg i (by omega) d) s; grind
        · have d' : p (i + 1) < c := by
            apply Classical.byContradiction; intro d'; exact hcr ⟨fun a => absurd a d, fun a => absurd a d'⟩
          have := sum_two (x := z (i + 1)) (y := z i) (a := 7 / 5) (b := 79 / 100) (by grind) (by grind) (hneg (i + 1) (by omega) d') (by grind) s; grind
      have b := edge_save (a := z (i + 1) + z i) (x := z (i + 1) - z i) (y := p (i + 1) - p i) (C := 17 / 10) (Q := 4 * M) (θ := 9 / 20)
        (by grind) (by grind) k (by grind) (by grind)
      have hh := hg i hi hcr
      show 17 / 10 * (9 / 20) * (4 * g) ≤ (4 * M - 17 / 10) * cc (nxt n p z) i + 17 / 10 * cc p i - (4 * M - 17 / 10) * (17 / 10 * cc z i)
      rw [cc_nxt]; unfold cc at *; grind
    have two := cross_two w (fun i => p i < c) (17 / 10 * (9 / 20) * (4 * g)) w0 wc hj ⟨fun _ => cn, fun _ => c0⟩ (fun q => hjc (q.mp c0))
    have gr := grow (p := p) z w n (C := 17 / 10) (Q := 4 * M) (by grind) (by grind) (by intro i hi; show _ + ((4 * M - 17 / 10) * cc (nxt n p z) i + 17 / 10 * cc p i - (4 * M - 17 / 10) * (17 / 10 * cc z i)) ≤ _; grind)
      (sum_same (by grind) (hzM n (Nat.le_refl n)) (hzM 0 (Nat.zero_le n)) (sg n (Nat.le_refl n)).symm)
    clear hB hB0 hBn hneg hzM hs w0 wc hP hg
    generalize ns w n = W at *
    generalize 4 * M - 17 / 10 = v at *
    grind
  · exfalso; grind
  · exfalso; grind

/-! ### The second iterate y = p² + p − e, whose ends are positive -/

/-- A step of the parameter cannot jump from the left branch of s² + s > e to the right one: the step is at most √e. -/
theorem branch {u v e : α} (e2 : 2 ≤ e) (hu : u ≤ -2) (hv : 0 < v * v + v - e) (hu' : 0 < u * u + u - e) (hs : (v - u) * (v - u) ≤ e) : v ≤ -2 := by
  apply Classical.byContradiction; intro h
  have v1 : 1 < v := by
    apply Classical.byContradiction; intro h1
    have := mnn (a := v + 2) (b := 1 - v) (by grind) (by grind); grind
  have := mnn (a := v) (b := -u) (by grind) (by grind)
  have := msq v
  grind

/-- **The energy of the second iterate.** If its ends are positive on the left branch and it dips to y_i ≤ 0, two edges each cost
D, where D ≤ y² at every point with p ≤ −2. -/
theorem dip_cost {e D : α} (e2 : 2 ≤ e) (hs : ∀ i, i < n → cc p i ≤ e) (y : Nat → α) (hy : ∀ i, i ≤ n → y i = p i * p i + p i - e)
    (hD : ∀ i, i ≤ n → p i ≤ -2 → D ≤ y i * y i) (e0 : p 0 ≤ -2) (en : p n ≤ -2) (y0 : 0 < y 0) (yn : 0 < y n) {i : Nat} (hi : i ≤ n) (hneg : y i ≤ 0) :
    2 * D ≤ ns (cc y) n := by
  have left : ∀ k, k ≤ n → (y k ≤ 0 → D ≤ ns (cc y) k) ∧ (0 < y k → p k ≤ -2 ∨ D ≤ ns (cc y) k) := by
    intro k; induction k with
    | zero => intro _; exact ⟨fun h => by grind, fun _ => .inl e0⟩
    | succ k ih =>
      intro hk
      have ⟨a, b⟩ := ih (by omega)
      have c0 := cc_nonneg y k
      have st := hs k (by omega)
      have q1 := hy k (by omega)
      have q2 := hy (k + 1) hk
      simp only [ns]
      by_cases s : y k ≤ 0
      · have := a s; exact ⟨fun _ => by grind, fun _ => .inr (by grind)⟩
      · rcases b (by grind) with l | l
        · constructor
          · intro h
            have d := hD k (by omega) l
            have n0 := ns_nonneg (cc y) (cc_nonneg y) k
            have := mnn (a := y k) (b := -y (k + 1)) (by grind) (by grind)
            have := msq (y (k + 1))
            unfold cc at *; grind
          · intro h; left
            exact branch (u := p k) (v := p (k + 1)) e2 l (by grind) (by grind) (by unfold cc at st; exact st)
        · exact ⟨fun _ => by grind, fun _ => .inr (by grind)⟩
  have right : ∀ l i, i + l = n → (y i ≤ 0 → D + ns (cc y) i ≤ ns (cc y) n) ∧ (0 < y i → p i ≤ -2 ∨ D + ns (cc y) i ≤ ns (cc y) n) := by
    intro l; induction l with
    | zero => intro i h; have : i = n := by omega
              subst this; exact ⟨fun h => by grind, fun _ => .inl en⟩
    | succ l ih =>
      intro i h
      have ⟨a, b⟩ := ih (i + 1) (by omega)
      have c0 := cc_nonneg y i
      have st := hs i (by omega)
      have q1 := hy i (by omega)
      have q2 := hy (i + 1) (by omega)
      simp only [ns] at a b
      by_cases s : y (i + 1) ≤ 0
      · have := a s; exact ⟨fun _ => by grind, fun _ => .inr (by grind)⟩
      · rcases b (by grind) with r | r
        · constructor
          · intro h
            have d := hD (i + 1) (by omega) r
            have mo := ns_mono (cc y) (n := n) (fun i _ => cc_nonneg y i) (j := i + 1) (k := n) (by omega) (Nat.le_refl n)
            simp only [ns] at mo
            have := mnn (a := y (i + 1)) (b := -y i) (by grind) (by grind)
            have := msq (y i)
            unfold cc at *; grind
          · intro h; left
            exact branch (u := p (i + 1)) (v := p i) e2 r (by grind) (by grind) (by unfold cc at st; grind)
        · exact ⟨fun _ => by grind, fun _ => .inr (by grind)⟩
  have a := (left i hi).1 hneg
  have b := (right (n - i) i (by omega)).1 hneg
  grind

/-- **The second iterate stays 37/100 above its lower barrier**, once 477/100 < H ≤ 122/25, e ≥ 2 and the ends are left of −27/10. -/
theorem Top.lift (X : Top n p K H) (h1 : 477 / 100 < H) (h2 : H ≤ 122 / 25) (e2 : 2 ≤ En n p) (he : En n p ≤ 29866 / 10000)
    (e0 : p 0 ≤ -(27 / 10)) (en : p n ≤ -(27 / 10)) {i : Nat} (hi : i ≤ n) {b : α} (b1 : 1 ≤ b) (b2 : b ≤ 69 / 20) (hb : H - p i ≤ b * b - b) :
    En n p + 37 / 100 ≤ p i * p i + p i + b := by
  have ky := X.trap.step p X.trap.par
  have yi : ∀ i, nxt n p p i = p i * p i + p i - En n p := fun i => by simp only [nxt]; grind
  have hs : ∀ i, i < n → cc p i ≤ En n p := fun i hi => by
    have := ns_term (cc p) (cc_nonneg p) hi; have := ns_le_En n p; grind
  have pos : ∀ s : α, s ≤ -(27 / 10) → 0 < s * s + s - En n p := by
    intro s hs; have := mnn (a := -(27 / 10) - s) (b := 17 / 10 - s) (by grind) (by grind); grind
  have hD : ∀ i, i ≤ n → p i ≤ -2 → En n (nxt n p p) - (-2 + 3171 / 1000) ≤ nxt n p p i * nxt n p p i := fun i hi hp =>
    low X.trap X.arch X.le hi (P := -2) (b := 3171 / 1000) (by grind) (by grind) hp _ ky
  have up := (lowhigh X.trap X.arch X.le hi b1 hb _ ky).2
  by_cases s : nxt n p p i ≤ 0
  · have d := dip_cost e2 hs (nxt n p p) (fun i _ => yi i) hD (by grind) (by grind) (by rw [yi]; exact pos _ e0) (by rw [yi]; exact pos _ en) hi s
    have := ns_le_En n (nxt n p p)
    rw [yi] at up s
    generalize En n (nxt n p p) = Y at *
    generalize En n p = e at *
    apply Classical.byContradiction; intro h
    have := mnn (a := -(p i * p i + p i - e) - (b - 37 / 100)) (b := -(p i * p i + p i - e) + (b - 37 / 100)) (by grind) (by grind)
    grind
  · rw [yi] at s; grind

/-- A row for the whole trap: H ≤ x + 1/1000. The two ends have p ≤ c. -/
theorem Top.rowH (X : Top n p K H) {Hb e P b c bc C x : α} (h1 : H ≤ Hb) (h2 : En n p ≤ e) (b1 : 1 ≤ b) (P0 : 0 ≤ P)
    (bP : Hb - P ≤ b * b - b) (Pe : e + b ≤ P * P + P) (hC : 0 ≤ C) (hQ : C ≤ 4 * (x - (P + b))) (hx : P + b < x) (hg : Hb ≤ C * x)
    (same : C * e < (4 * (x - (P + b)) - C) * (C * x - Hb)) (like : 8 * (P + b) ≤ 7 * x) (hc : p 0 ≤ c ∧ p n ≤ c) (c1 : 1 ≤ bc)
    (hbc : Hb - c ≤ bc * bc - bc) (unlike : 4 * (P + b) + (c + bc) ≤ 4 * x) : H ≤ x + 1 / 1000 :=
  X.sup fun z hz => X.row h1 h2 b1 P0 bP Pe hC hQ hx hg same like z hz
    (low X.trap X.arch X.le (Nat.zero_le n) c1 (by grind) hc.1 z hz) (low X.trap X.arch X.le (Nat.le_refl n) c1 (by grind) hc.2 z hz) (.inr unlike)

theorem Top.row0 (X : Top n p K H) {Hb e P b C x : α} (h1 : H ≤ Hb) (h2 : En n p ≤ e) (b1 : 1 ≤ b) (P0 : 0 ≤ P)
    (bP : Hb - P ≤ b * b - b) (Pe : e + b ≤ P * P + P) (hC : 0 ≤ C) (hQ : C ≤ 4 * (x - (P + b))) (hx : P + b < x) (hg : Hb ≤ C * x)
    (same : C * e < (4 * (x - (P + b)) - C) * (C * x - Hb)) (like : 5 * (P + b) ≤ 4 * x) : H ≤ x + 1 / 1000 :=
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi b1 P0 (by grind) h2 Pe
  X.rowH h1 h2 b1 P0 bP Pe hC hQ hx hg same (by grind) ⟨hP 0 (Nat.zero_le n), hP n (Nat.le_refl n)⟩ b1 bP (by grind)

/-- The descent, first part: three rows, then the state x itself. H ≤ 5591/1000 and both ends of the parameter lie left of −67/100. -/
theorem Top.descentA (X : Top n p K H) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) :
    H ≤ 5591 / 1000 ∧ (p 0 ≤ -(67 / 100) ∧ p n ≤ -(67 / 100)) := by
  have h1 := X.first
  have e1 := X.ebound (τ := 763 / 250) (σ := 125 / 638) (q := 3613 / 1250) h1 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16
  have h2 := X.row0 (e := 3613 / 1000) (P := 409 / 200) (b := 1307 / 500) (C := 13 / 5) (x := 583 / 100) h1 (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have e2 := X.ebound (Hb := 5831 / 1000) (τ := 1483 / 500) (σ := 250 / 1233) (q := 3509 / 1250) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16
  have h3 := X.row0 (Hb := 5831 / 1000) (e := 3509 / 1000) (P := 1003 / 500) (b := 2519 / 1000) (C := 5 / 2) (x := 283 / 50) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have e3 := X.ebound (Hb := 5661 / 1000) (τ := 733 / 250) (σ := 125 / 608) (q := 27743 / 10000) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16
  have h4 := X.row0 (Hb := 5661 / 1000) (e := 27743 / 8000) (P := 199 / 100) (b := 2481 / 1000) (C := 12 / 5) (x := 559 / 100) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have h4 : H ≤ 5591 / 1000 := by grind
  have e4 := X.ebound (τ := 2917 / 1000) (σ := 500 / 2417) (q := 13799 / 5000) h4 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16
  have e4 : En n p ≤ 13799 / 4000 := by grind
  -- the state x itself, whose ends have one sign
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi (P := 1983 / 1000) (b := 493 / 200) (by grind) (by grind) (by grind) e4 (by grind)
  have hB := fun i hi => low X.trap X.arch X.le (i := i) hi (P := 1983 / 1000) (b := 493 / 200) (by grind) (by grind) (hP i hi) x hx
  have hE := X.le x hx
  have Fx := X.row (Hb := 5591 / 1000) (e := 13799 / 4000) (P := 1983 / 1000) (b := 493 / 200) (C := 19 / 10) (x := 53 / 10) h4 e4
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) x hx
    (hB 0 (Nat.zero_le n)) (hB n (Nat.le_refl n)) (.inl (pos_iff (by grind)))
  have ends := X.ends (a := 637 / 200) (L := 701 / 200) (c := -(67 / 100)) (bc := 763 / 250) h4 e4 (by grind) (by grind) (by grind) (by grind) hx h16 Fx (by grind) (by grind) (by grind)
  exact ⟨h4, ends⟩

/-- Second part: with both ends on one side the parameter pays 8g, not 5g. Three more rows. -/
theorem Top.descentB (X : Top n p K H) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) (h4 : H ≤ 5591 / 1000)
    (ends : p 0 ≤ -(67 / 100) ∧ p n ≤ -(67 / 100)) : H ≤ 5041 / 1000 ∧ En n p ≤ 30263 / 10000 := by
  have e0 : p 0 < -(1 / 2) := by have := ends.1; grind
  have en : p n < -(1 / 2) := by have := ends.2; grind
  have e5 := X.ebound8 (τ := 2917 / 1000) (σ := 500 / 2417) (q := 13799 / 5000) h4 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16 e0 en
  have h5 := X.rowH (e := 13799 / 4375) (P := 963 / 500) (b := 2479 / 1000) (C := 19 / 10) (x := 523 / 100) (c := -(67 / 100)) (bc := 763 / 250) h4 (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ends (by grind) (by grind) (by grind)
  have h5 : H ≤ 5231 / 1000 := by grind
  have e6 := X.ebound8 (τ := 1421 / 500) (σ := 250 / 1171) (q := 13437 / 5000) h5 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16 e0 en
  have h6 := X.rowH (e := 13437 / 4375) (P := 1891 / 1000) (b := 479 / 200) (C := 9 / 5) (x := 509 / 100) (c := -(67 / 100)) (bc := 763 / 250) h5 (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ends (by grind) (by grind) (by grind)
  have h6 : H ≤ 5091 / 1000 := by grind
  have e7 := X.ebound8 (τ := 703 / 250) (σ := 125 / 578) (q := 5317 / 2000) h6 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16 e0 en
  have h7 := X.rowH (e := 5317 / 1750) (P := 939 / 500) (b := 2361 / 1000) (C := 9 / 5) (x := 126 / 25) (c := -(67 / 100)) (bc := 763 / 250) h6 (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) ends (by grind) (by grind) (by grind)
  have h7 : H ≤ 5041 / 1000 := by grind
  have e8 := X.ebound8 (τ := 2801 / 1000) (σ := 500 / 2301) (q := 26479 / 10000) h7 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16 e0 en
  have e8 : En n p ≤ 30263 / 10000 := by grind
  exact ⟨h7, e8⟩

/-- **The descent**: H ≤ 5041/1000, e ≤ 30263/10000, both ends left of −21/10, and H > 477/100. -/
theorem Top.descent (X : Top n p K H) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) :
    H ≤ 5041 / 1000 ∧ En n p ≤ 30263 / 10000 ∧ (p 0 ≤ -(21 / 10) ∧ p n ≤ -(21 / 10)) ∧ 477 / 100 < H := by
  obtain ⟨h4, ends⟩ := X.descentA hx h16
  obtain ⟨h7, e8⟩ := X.descentB hx h16 h4 ends
  have hE := X.le x hx
  have e0 : p 0 < -(1 / 2) := by have := ends.1; grind
  have en : p n < -(1 / 2) := by have := ends.2; grind
  refine ⟨h7, e8, ?_, ?_⟩
  · exact X.ends (a := 3083 / 1000) (L := 1697 / 500) (c := -(21 / 10)) (bc := 3219 / 1000) h7 e8 (by grind) (by grind) (by grind) (by grind) hx h16
      (Fx := 5041 / 1000) (by grind) (by grind) (by grind) (by grind)
  · apply Classical.byContradiction; intro h
    have h8 : H ≤ 477 / 100 := by grind
    have e9 := X.ebound8 (τ := 2741 / 1000) (σ := 500 / 2241) (q := 12951 / 5000) h8 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16 e0 en
    have cal := X.calm (e := 29603 / 10000) (a := 153 / 50) (b := 3343 / 1000) h8 (by grind) (by grind) (by grind) (by grind) (by grind) x hx
    have := prod_le (cal 0 (Nat.zero_le n)) (cal n (Nat.le_refl n))
    grind

/-- **No state of the trap has |x| ≥ 4.** -/
theorem Top.absurd (X : Top n p K H) (hx : K x) (h16 : 16 ≤ En n x + x 0 * x n) : False := by
  obtain ⟨h1, e1, ⟨a0, an⟩, h2⟩ := X.descent hx h16
  obtain ⟨j, hj, pj⟩ := X.right (X.big hx h16)
  have hP := fun i hi => par_le X.trap X.arch X.le (i := i) hi (P := 25021 / 10000) (b := 25021 / 10000) (e := 313 / 50)
    (by grind) (by grind) (by grind) (by have := X.par; grind) (by grind)
  have ep := En_nonneg n p
  have zero : ∀ c : α, ∀ i, i < n → ¬(p i < c ↔ p (i + 1) < c) → 4 * (0 : α) ≤ cc p i := fun c i _ _ => by have := cc_nonneg p i; grind
  -- first use of the jump: H ≤ 122/25
  have h3 : H ≤ 122 / 25 := by
    apply Classical.byContradiction; intro h
    have gp := fun i hi => X.gapped (τ := 2801 / 1000) (σ := 500 / 2301) (q := 26479 / 10000) h1 (by grind) (by grind) (by grind) (by grind) hP (by grind) i hi
    have A := X.peak h2 h1 e1 (c := -((1 - 500 / 2301) * (1 / 2))) (g := En n p - 26479 / 10000) (by grind) a0 an (by grind) (by grind) hj (by grind)
      (fun i hi hc => cross_cost gp i hi hc)
    have B := X.peak h2 h1 e1 (c := -((1 - 500 / 2301) * (1 / 2))) (g := 0) (by grind) a0 an (by grind) (by grind) hj (by grind) (zero _)
    have := mnn A.1 (b := 7 / 10 * H - 17 / 10000 - 34143 / 10000) (by grind)
    grind
  have e2 := X.ebound8 (τ := 553 / 200) (σ := 100 / 453) (q := 6533 / 2500) h3 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) hx h16 (by grind) (by grind)
  have e2 : En n p ≤ 29866 / 10000 := by grind
  obtain ⟨b0, bn⟩ := X.ends (a := 307 / 100) (L := 841 / 250) (c := -(27 / 10)) (bc := 3299 / 1000) (Fx := 122 / 25) h3 e2 (by grind) (by grind) (by grind) (by grind)
    hx h16 (by have := X.le x hx; grind) (by grind) (by grind) (by grind)
  have B := X.peak h2 h1 e1 (c := -((1 - 100 / 453) * (1 / 2))) (g := 0) (by grind) a0 an (by grind) (by grind) hj (by grind) (zero _)
  have t := mnn B.1 (b := 7 / 10 * H - 17 / 10000 - 3337 / 1000) (by grind)
  by_cases two : 2 ≤ En n p
  · -- second use: the second iterate lifts the gap by 37/100
    have gp : ∀ i, i ≤ n → En n p + 37 / 100 - 6533 / 2500 ≤ (p i - -((1 - 100 / 453) * (1 / 2))) * (p i - -((1 - 100 / 453) * (1 / 2))) := by
      intro i hi
      have p1 := hP i hi
      have p2 := par_ge X.trap X.arch X.le hi (a := 307 / 100) (b := 841 / 250) (by grind) (by grind) (by grind) e2 (by grind)
      have l := X.lift h2 h3 two e2 b0 bn hi (b := 553 / 200 - 100 / 453 * p i) (by grind) (by grind) (line_ok (by grind) (by grind))
      have := away (q := 6533 / 2500) l (by grind)
      grind
    have A := X.peak h2 h1 e1 (c := -((1 - 100 / 453) * (1 / 2))) (g := En n p + 37 / 100 - 6533 / 2500) (by grind) a0 an (by grind) (by grind) hj (by grind)
      (fun i hi hc => cross_cost gp i hi hc)
    grind
  · grind

theorem least_nat (P : Nat → Prop) (h0 : ¬P 0) : ∀ k, P k → ∃ m, P (m + 1) ∧ ¬P m := by
  intro k; induction k with
  | zero => intro h; exact False.elim (h0 h)
  | succ k ih => intro h; by_cases q : P k
                 · exact ih q
                 · exact ⟨k, h, q⟩

/-- **Radius 4 for a trap.** Any bounded set of states that holds the parameter and is kept by the step stays inside |x| < 4. -/
theorem trap16 (T : Trap n p K) (arch : ∀ b : α, ∃ k, b ≤ nt k) (x : Nat → α) (hx : K x) : En n x + x 0 * x n < 16 := by
  apply Classical.byContradiction; intro h
  have h16 : 16 ≤ En n x + x 0 * x n := by grind
  by_cases P0 : ∀ z, K z → En n z ≤ 0
  · exact Top.absurd (H := 0) ⟨T, arch, P0, p, T.par, by have := En_nonneg n p; grind⟩ hx h16
  obtain ⟨B, hB⟩ := T.bdd
  have hE : ∀ z, K z → En n z ≤ B * B + 2 * B := by
    intro z hz
    have a := hB z hz 0 (Nat.zero_le n)
    have b := hB _ (T.step z hz) 0 (Nat.zero_le n)
    have c := hB p T.par 0 (Nat.zero_le n)
    have := mnn (a := B - z 0) (b := B + z 0) (by grind) (by grind)
    simp only [nxt] at b; grind
  obtain ⟨k, hk⟩ := arch ((B * B + 2 * B) * 1000)
  obtain ⟨m, h1, h2⟩ := least_nat (fun k => ∀ z, K z → En n z ≤ nt k * (1 / 1000)) (by simp only [nt]; intro q; exact P0 (fun z hz => by have := q z hz; grind))
    k (fun z hz => by have := hE z hz; grind)
  obtain ⟨z, hz⟩ := Classical.not_forall.mp h2
  obtain ⟨hz, hlt⟩ := Classical.not_imp.mp hz
  exact Top.absurd (H := nt (m + 1) * (1 / 1000)) ⟨T, arch, h1, z, hz, by simp only [nt]; grind⟩ hx h16

def zero : A α n := ⟨0, fun _ => 0⟩

/-- x_0 = x0, x_{k+1} = x_k² + c. -/
def orbit (c x0 : A α n) : Nat → A α n
  | 0 => x0
  | k + 1 => add (mul (orbit c x0 k) (orbit c x0 k)) c

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem ns_congr (f g : Nat → α) (k : Nat) (h : ∀ i, i < k → f i = g i) : ns f k = ns g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ns]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem En_congr {z w : Nat → α} (h : ∀ i, i ≤ n → z i = w i) : En n z = En n w := by
  unfold En
  rw [ns_congr (cc z) (cc w) n (fun i hi => by unfold cc; rw [h i (by omega), h (i + 1) (by omega)]), h n (Nat.le_refl n), h 0 (Nat.zero_le n)]

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem pts_at (x : A α n) {i : Nat} (hi : i ≤ n) : pts x i = pt x ⟨i, by omega⟩ := by
  have : i < n + 1 := by omega
  simp only [pts, this, dite_true]

theorem pts_sum (x : A α n) : pts x 0 + pts x n = 2 * x.r := by
  rw [pts_at x (Nat.zero_le n), pts_at x (Nat.le_refl n)]; exact pt_ends two_ne' x

theorem En_pts (x : A α n) : En n (pts x) = E (pt x) := by
  have hh := hf_eq (two_ne' (α := α))
  have a : fsum (fun m : Fin n => (pt x m.succ - pt x m.castSucc) * (pt x m.succ - pt x m.castSucc)) = ns (cc (pts x)) n := by
    rw [← fsum_ns]; congr 1; funext i; have := i.isLt
    unfold cc; rw [pts_at x (i := i.val) (by omega), pts_at x (i := i.val + 1) (by omega)]; rfl
  unfold En E; rw [a, pts_at x (Nat.zero_le n), pts_at x (Nat.le_refl n)]
  show _ = hf * hf * ((pt x ⟨n, _⟩ - pt x ⟨0, _⟩) * (pt x ⟨n, _⟩ - pt x ⟨0, _⟩)) + _
  grind

/-- |x|² = E + z_0 z_n on the points. -/
theorem N2_En (x : A α n) : N2 x = En n (pts x) + pts x 0 * pts x n := by
  have a := (N2_pts (two_ne' (α := α)) x).1
  have b := pts_sum x
  have c : (pts x 0 + pts x n) * (pts x 0 + pts x n) = 4 * (x.r * x.r) := by rw [b]; grind
  rw [a]; unfold En; grind

/-- One step of the orbit, read on the points. -/
theorem pts_step (x c : A α n) {i : Nat} (hi : i ≤ n) : pts (add (mul x x) c) i = pts x i * pts x i - En n (pts x) + pts c i := by
  rw [pts_at _ hi, pts_at x hi, pts_at c hi, pt_add, pt_sq two_ne', En_pts]

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α] in
theorem pts_zero {i : Nat} (hi : i ≤ n) : pts (zero : A α n) i = 0 := by
  rw [pts_at _ hi]; unfold pt; rw [fsum_zero]
  · simp only [zero]; grind
  · intro a; simp only [zero]; split <;> grind

theorem root_le {a B : α} (h : a * a ≤ B) : a ≤ 1 + B ∧ -(1 + B) ≤ a := by
  have := msq (a - 1); have := msq (a + 1); have := msq a; grind

/-- A bound on |x|² bounds every point (the bound may depend on the rank; only that there is one is used). -/
theorem pts_bdd (x : A α n) {B : α} (h : N2 x ≤ B) (i : Nat) (hi : i ≤ n) :
    pts x i ≤ (1 + B) + 2 * (nt n * (1 + B)) ∧ -((1 + B) + 2 * (nt n * (1 + B))) ≤ pts x i := by
  have a := (N2_pts (two_ne' (α := α)) x).1
  have r2 := msq x.r
  have s0 := ns_nonneg (cc (pts x)) (cc_nonneg _) n
  have B0 : 0 ≤ 1 + B := by grind
  have hr := root_le (a := x.r) (B := B) (by grind)
  have key : ∀ i, i ≤ n → pts x i - pts x 0 ≤ nt i * (1 + B) ∧ -(nt i * (1 + B)) ≤ pts x i - pts x 0 := by
    intro i; induction i with
    | zero => intro _; simp only [nt]; grind
    | succ i ih =>
      intro hi
      have b := ih (by omega)
      have c := ns_term (cc (pts x)) (cc_nonneg _) (i := i) (n := n) (by omega)
      have d := root_le (a := pts x (i + 1) - pts x i) (B := B) (by unfold cc at *; grind)
      simp only [nt]; grind
  have k1 := key i hi
  have k2 := key n (Nat.le_refl n)
  have e := pts_sum x
  have m := mnn (a := nt n - nt i) (b := 1 + B) (by have := nt_mono (α := α) hi; grind) B0
  have m2 := mnn (nt_nonneg (α := α) n) B0
  grind

/-- **Radius 4 at every rank.** If the orbit of 0 under x ↦ x² + c is bounded, every bounded orbit under the same map (from any start x0,
0 among them) stays strictly inside |x| < 4. Any ordered field without infinite elements: ℚ, ℝ. -/
theorem radius_four (arch : ∀ b : α, ∃ k, b ≤ nt k) (c x0 : A α n) (h0 : ∃ B, ∀ k, N2 (orbit c zero k) ≤ B)
    (h : ∃ B, ∀ k, N2 (orbit c x0 k) ≤ B) (k : Nat) : N2 (orbit c x0 k) < 16 := by
  obtain ⟨B1, h1⟩ := h0
  obtain ⟨B2, h2⟩ := h
  let S : A α n → Prop := fun w => (∃ k, w = orbit c zero (k + 1)) ∨ ∃ k, w = orbit c x0 k
  have hS : ∀ w, S w → S (add (mul w w) c) := by
    intro w hw
    rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact .inl ⟨k + 1, rfl⟩
    · exact .inr ⟨k + 1, rfl⟩
  have n1 : ∀ w : A α n, 0 ≤ N2 w := N2_nonneg
  have hB : ∀ w, S w → N2 w ≤ B1 + B2 := by
    intro w hw
    have := h1 0; have := h2 0; have := n1 (orbit c zero 0); have := n1 (orbit c x0 0)
    rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have := h1 (k + 1); grind
    · have := h2 k; grind
  have T : Trap n (pts c) (fun z => ∃ w, S w ∧ ∀ i, i ≤ n → z i = pts w i) := by
    refine ⟨⟨orbit c zero 1, .inl ⟨0, rfl⟩, ?_⟩, ?_, ?_⟩
    · intro i hi
      have e : En n (pts (zero : A α n)) = 0 := by
        rw [En_congr (w := fun _ => 0) (fun i hi => pts_zero hi)]
        have : ns (cc (fun _ => (0 : α))) n = 0 := by
          rw [ns_congr _ (fun _ => 0) n (fun i _ => by unfold cc; grind), ns_const (fun _ => (0 : α)) 0 n (fun _ _ => rfl)]; grind
        unfold En; rw [this]; grind
      show pts c i = pts (add (mul zero zero) c) i
      rw [pts_step _ _ hi, pts_zero hi, e]; grind
    · rintro z ⟨w, hw, hz⟩
      refine ⟨_, hS w hw, ?_⟩
      intro i hi
      rw [pts_step _ _ hi, ← En_congr hz, ← hz i hi]; rfl
    · refine ⟨(1 + (B1 + B2)) + 2 * (nt n * (1 + (B1 + B2))), ?_⟩
      rintro z ⟨w, hw, hz⟩ i hi
      rw [hz i hi]; exact pts_bdd w (hB w hw) i hi
  rw [N2_En]
  exact trap16 T arch (pts (orbit c x0 k)) ⟨_, .inr ⟨k, rfl⟩, fun _ _ => rfl⟩

/-- **The test a renderer uses.** Once the orbit of 0 reaches |x| ≥ 4 it is unbounded: c is outside the set. -/
theorem escape_four (arch : ∀ b : α, ∃ k, b ≤ nt k) (c : A α n) (k : Nat) (h : 16 ≤ N2 (orbit c zero k)) :
    ¬ ∃ B, ∀ k, N2 (orbit c zero k) ≤ B := by
  intro hb; have := radius_four arch c zero hb hb k; grind

/-- The hypothesis holds in ℚ, so the theorem is about something. -/
theorem rat_arch (b : Rat) : ∃ k, b ≤ nt k := by
  have key : ∀ m : Nat, (nt m : Rat) = (m : Rat) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [nt, ih]; grind
  refine ⟨b.ceil.toNat, ?_⟩
  rw [key]
  have a := Rat.le_ceil (x := b)
  have c : (b.ceil : Rat) ≤ (b.ceil.toNat : Rat) := by
    have : b.ceil ≤ (b.ceil.toNat : Int) := Int.self_le_toNat _
    exact_mod_cast this
  exact Rat.le_trans a c

theorem escape_four_rat {n : Nat} (c : A Rat n) (k : Nat) (h : 16 ≤ N2 (orbit c zero k)) : ¬ ∃ B, ∀ k, N2 (orbit c zero k) ≤ B :=
  escape_four rat_arch c k h

end escape
end AN
