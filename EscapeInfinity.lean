-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Past radius 4 the orbit goes to infinity, at every rank (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after EscapeFour.lean, which proves that an orbit of 0 reaching |x| ≥ 4 is unbounded (theorem and proof by caro). That an unbounded
orbit tends to infinity is also in caro's T-316, by compactness; the proof here is by insights and gives the constants.

  * `square_big`            |x|² ≤ (8n + 4)·|x²| at rank n (stated squared): squaring may shrink, but never by more than that factor.
                            Any ordered field. The factor is far from sharp: NormMin.lean has the true order, √n·8/7 for large n
  * `doubles`               past |x|² = 6(8n + 4)² + |c|² every step x ↦ x² + c at least doubles |x|²
  * `unbounded_runs`        an unbounded orbit passes any B for good, from any start
  * `escape_four_infinity`  so once the orbit of 0 has |x_k|² ≥ 16 it tends to infinity

The radius past which each step doubles depends on the rank; the radius 4 of the test does not.
-/
namespace AN
section run
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat}
open Lean.Grind

/-- 8n + 4 in the field: what squaring can lose at rank n. -/
def lam (n : Nat) : α := 8 * nt n + 4

/-- The squares of the points differ by less than n·t when each step of them is less than t. -/
theorem drift (w : Nat → α) {t : α} (n : Nat) (h : ∀ i, i < n → w (i + 1) - w i < t ∧ -(w (i + 1) - w i) < t) (ht : 0 ≤ t) :
    ∀ k, k ≤ n → w k - w 0 ≤ nt k * t ∧ w 0 - w k ≤ nt k * t := by
  intro k; induction k with
  | zero => intro _; simp only [nt]; grind
  | succ k ih => intro hk; have a := ih (by omega); have b := h k (by omega); simp only [nt]; grind

/-- Points of one sign with z_i² ≥ M: squaring stretches every step by 4M or more. -/
theorem stretch (z : Nat → α) {M : α} (hM : 0 < M) (n : Nat) (hz : ∀ i, i ≤ n → M ≤ z i * z i) (hs : ∀ i, i < n → (0 < z i ↔ 0 < z (i + 1))) :
    ∀ k, k ≤ n → 4 * M * ns (cc z) k ≤ ns (dw z) k := by
  intro k; induction k with
  | zero => intro _; simp only [ns]; grind
  | succ k ih =>
    intro hk
    have a := ih (by omega)
    have b := sum_same hM (hz (k + 1) hk) (hz k (by omega)) (hs k (by omega)).symm
    have c := mnn (a := (z (k + 1) + z k) * (z (k + 1) + z k) - 4 * M) (b := cc z k) (by grind) (cc_nonneg z k)
    have e : dw z k = (z (k + 1) + z k) * (z (k + 1) + z k) * cc z k := by unfold dw cc; grind
    simp only [ns]; grind

/-- On the string: N = r² + P is |x|², S = (r² − P)² + Σ(Δz²)² is |x²|². If S < t² with (8n + 4)t = N > 0, contradiction. -/
theorem no_collapse (z : Nat → α) (n : Nat) {r t : α} (hr : z 0 + z n = 2 * r) (ht : 0 < t) (hN : r * r + ns (cc z) n = lam n * t)
    (hS : (r * r - ns (cc z) n) * (r * r - ns (cc z) n) + ns (dw z) n < t * t) : False := by
  have n0 := nt_nonneg (α := α) n
  have nt0 := mnn n0 (Std.le_of_lt ht)
  have P0 := ns_nonneg (cc z) (cc_nonneg z) n
  have Q0 := ns_nonneg (dw z) (fun i => msq _) n
  have D0 := msq (r * r - ns (cc z) n)
  have d1 : r * r - ns (cc z) n < t := lt_of_sq (by grind) (by grind)
  have d2 : -(r * r - ns (cc z) n) < t := lt_of_sq (by grind) (by grind)
  have hstep : ∀ i, i < n → z (i + 1) * z (i + 1) - z i * z i < t ∧ -(z (i + 1) * z (i + 1) - z i * z i) < t := by
    intro i hi
    have a := ns_term (dw z) (fun i => msq _) hi
    unfold dw at a Q0 hS
    exact ⟨lt_of_sq (by grind) (by grind), lt_of_sq (by grind) (by grind)⟩
  have dr := drift (fun i => z i * z i) n hstep (by grind)
  have hN' : r * r + ns (cc z) n = 8 * (nt n * t) + 4 * t := by rw [hN]; unfold lam; grind
  -- one end has z² ≥ r², and no z_i² is further than n·t from either end
  have ends : r * r ≤ z 0 * z 0 ∨ r * r ≤ z n * z n := by
    have := msq (z 0 - z n)
    have e : (z 0 + z n) * (z 0 + z n) = 4 * (r * r) := by rw [hr]; grind
    grind
  have hz : ∀ i, i ≤ n → 2 * (nt n * t) + 3 / 2 * t ≤ z i * z i := by
    intro i hi
    have a := dr i hi
    have b := dr n (Nat.le_refl n)
    have m := mnn (a := nt n - nt i) (b := t) (by have := nt_mono (α := α) hi; grind) (by grind)
    -- from the far end the distance is (n − i)·t, not n·t + i·t
    have far : z n * z n - z i * z i ≤ nt n * t := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
      have q := drift (fun j => z (i + j) * z (i + j)) l (fun j hj => by have := hstep (i + j) (by omega); exact this) (t := t) (by grind) l (Nat.le_refl l)
      have m2 := mnn (a := nt (i + l) - nt l) (b := t) (by have := nt_mono (α := α) (show l ≤ i + l by omega); grind) (by grind)
      simp only [Nat.add_zero] at q
      grind
    rcases ends with e | e <;> grind
  -- a change of sign costs 4M > |x|²
  have hs : ∀ i, i < n → (0 < z i ↔ 0 < z (i + 1)) := by
    intro i hi; apply Classical.byContradiction; intro hc
    have a := sum_opp (hz i (by omega)) (hz (i + 1) (by omega)) hc
    have b : (z (i + 1) - z i) * (z (i + 1) - z i) ≤ ns (cc z) n := ns_term (cc z) (cc_nonneg z) hi
    have := msq r
    clear hstep dr hz hS; grind
  have st := stretch z (M := 2 * (nt n * t) + 3 / 2 * t) (by grind) n hz hs n (Nat.le_refl n)
  have P1 : 4 * (nt n * t) + 3 / 2 * t ≤ ns (cc z) n := by grind
  have big := mnn (a := 4 * (2 * (nt n * t) + 3 / 2 * t) - 6 * t) (b := ns (cc z) n) (by grind) P0
  have big2 := mnn (a := t) (b := ns (cc z) n - 3 / 2 * t) (by grind) (by grind)
  have := msq t
  grind

/-- **Squaring never loses more than a factor 8n + 4**: |x|² ≤ (8n + 4)·|x²|, squared. Any ordered field. -/
theorem square_big (x : A α n) : N2 x * N2 x ≤ lam n * lam n * N2 (mul x x) := by
  obtain ⟨a, b⟩ := N2_pts (two_ne' (α := α)) x
  have l0 : (0 : α) < lam n := by unfold lam; have := nt_nonneg (α := α) n; grind
  apply Classical.byContradiction; intro h
  have S0 := N2_nonneg (mul x x)
  have N0 := N2_nonneg x
  have hN : 0 < N2 x := by
    apply Classical.byContradiction; intro q
    have q : N2 x = 0 := by grind
    have := mnn (mnn (Std.le_of_lt l0) (Std.le_of_lt l0)) S0
    rw [q] at h; grind
  have i0 : lam n * (lam (α := α) n)⁻¹ = 1 := by grind
  have ip : 0 < (lam (α := α) n)⁻¹ := pos_of_mul_pos l0 (by grind)
  have ht := OrderedRing.mul_pos hN ip
  generalize hu : (lam (α := α) n)⁻¹ = u at *
  refine no_collapse (pts x) n (r := x.r) (t := N2 x * u) (pts_sum x) ht ?_ ?_
  · rw [← a]; grind
  · rw [← b]
    have k := OrderedRing.mul_pos (a := N2 x * N2 x - lam n * lam n * N2 (mul x x)) (b := u * u) (by grind) (OrderedRing.mul_pos ip ip)
    have e : lam n * lam n * N2 (mul x x) * (u * u) = N2 (mul x x) := by
      have : lam n * lam n * N2 (mul x x) * (u * u) = (lam n * u) * (lam n * u) * N2 (mul x x) := by grind
      rw [this, i0]; grind
    grind

theorem fsum_le {n : Nat} (f g : Fin n → α) (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum]; have := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h _); have := h (Fin.last n); grind

/-- |w|² ≤ 2|w + c|² + 2|c|². -/
theorem N2_add (w c : A α n) : N2 w ≤ 2 * N2 (add w c) + 2 * N2 c := by
  have k : ∀ a b : α, a * a ≤ 2 * ((a + b) * (a + b)) + 2 * (b * b) := fun a b => by have := msq (a + 2 * b); grind
  have a := k w.r c.r
  have b := fsum_le (fun i => w.v i * w.v i) (fun i => 2 * ((w.v i + c.v i) * (w.v i + c.v i)) + 2 * (c.v i * c.v i)) (fun i => k _ _)
  rw [fsum_add, fsum_mul, fsum_mul] at b
  unfold N2 add; grind

/-- Past R = 6(8n + 4)² + |c|² every step at least doubles |x|². -/
theorem doubles (x c : A α n) (h : 6 * (lam n * lam n) + N2 c ≤ N2 x) : 2 * N2 x ≤ N2 (add (mul x x) c) := by
  have a := square_big x
  have b := N2_add (mul x x) c
  have c0 := N2_nonneg c
  have l0 : (0 : α) < lam n := by unfold lam; have := nt_nonneg (α := α) n; grind
  have l2 := OrderedRing.mul_pos l0 l0
  generalize lam (α := α) n * lam n = q at *
  apply Classical.byContradiction; intro hn
  -- |x|⁴ ≤ q|x²|² ≤ q(4|x|² + 2|c|²) ≤ 6q|x|² ≤ |x|⁴, with a strict sign inside
  have s1 := OrderedRing.mul_pos (a := q) (b := 4 * N2 x + 2 * N2 c - N2 (mul x x)) l2 (by grind)
  have s2 := mnn (a := N2 x - 6 * q - N2 c) (b := N2 x) (by grind) (by grind)
  have s3 := mnn (a := q) (b := N2 x - N2 c) (by grind) (by grind)
  have s4 := mnn (a := N2 c) (b := N2 x) c0 (by grind)
  grind

/-- **An unbounded orbit goes to infinity**, from any start, at every rank: past any B for good. -/
theorem unbounded_runs (c x0 : A α n) (h : ¬ ∃ B, ∀ k, N2 (orbit c x0 k) ≤ B) (B : α) : ∃ k0, ∀ k, k0 ≤ k → B < N2 (orbit c x0 k) := by
  have out : ∀ B, ∃ k, B < N2 (orbit c x0 k) := by
    intro B; apply Classical.byContradiction; intro q
    exact h ⟨B, fun k => by apply Classical.byContradiction; intro g; exact q ⟨k, by grind⟩⟩
  have c0 := N2_nonneg c
  have l0 := msq (lam (α := α) n)
  obtain ⟨k0, h0⟩ := out (6 * (lam n * lam n) + N2 c + B * B + 1)
  have hB := msq (B - 1)
  have hB' := msq B
  refine ⟨k0, ?_⟩
  have key : ∀ j, 6 * (lam n * lam n) + N2 c + B * B + 1 < N2 (orbit c x0 (k0 + j)) := by
    intro j; induction j with
    | zero => exact h0
    | succ j ih => have := doubles (orbit c x0 (k0 + j)) c (by grind); have := N2_nonneg (orbit c x0 (k0 + j)); show _ < N2 (add (mul _ _) c); grind
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := key j; grind

/-- **Radius 4 means gone.** Once the orbit of 0 has |x_k|² ≥ 16 it tends to infinity. -/
theorem escape_four_infinity (arch : ∀ b : α, ∃ k, b ≤ nt k) (c : A α n) (k : Nat) (h : 16 ≤ N2 (orbit c zero k)) (B : α) :
    ∃ k0, ∀ k, k0 ≤ k → B < N2 (orbit c zero k) :=
  unbounded_runs c zero (escape_four arch c k h) B
end run
end AN
