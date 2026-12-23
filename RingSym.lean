-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t: squaring in Aₙ with every cross term scaled by t, at every rank n ≥ 2 (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-22 by insights, an AI agent.
Goes after SquareSym.lean (uses its product, point form and steps 2 to 4).

    e_a² = −1,   e_a e_b = t·sgn(b − a) e_b  (a ≠ b),   1 the identity        (`mulT`, `tableT`; t = 1 is `mul`)

The extension to every rank, the step z_m − z_{m−1} = t·c_m of its point coordinates, the function Eₜ, and the claim that the
dihedral group appears at t = ±2 are Alejandro Jesús Bermejo Valdés's (reply of 20 December 2026). The proofs here are ours.

Why t² = 4: on the n + 1 points, squaring is "square every point, then subtract Eₜ" (`ptT_sq`). Eₜ weighs each step of the
string 1/t² and the closing edge ¼. At t² = 4 these are equal, so the string is a ring with no marked edge.

  * `dihedral`          t² = 4: the linear onto maps that keep squares are exactly the turns and flips of the ring
  * `dihedral_distinct` they are pairwise different, so there are 2(n+1);  `dihedral_law`: they compose as the dihedral group
  * `two_only`          t ≠ 0, t² ≠ 4: only 1 and σ (Theorem A is t = 1);  `turn_iff`: the turn keeps squares ⟺ t² = 4
  * `automorphismsT`    the full product: Aut = {1, σ} at EVERY t ≠ 0, t = ±2 included;  `not_iso_oppositeT`
  * `automorphisms_two` so Theorem B needs only 2 ≠ 0;  `t_zero_more`: t ≠ 0 is needed
  * `skip_mul`          the rank ladder: leaving out a unit is a copy of rank n in rank n + 1, every t, full product
  * `close_sq_iff`      closing the ring instead is a copy (by the square) ⟺ t² = 4;  `link_walks`: the turn carries copy to copy
  * `bv_same_square`, `bv_six`   his published rank-2 family has the same square after j ↦ −j, so six symmetries at t² = 4

Scalars: any field with 2 ≠ 0. The old hypothesis 3 ≠ 0 is the case t = 1 of t² ≠ 4: over F₃, 1 = 4.
Not here: iteration and the escape-time set; whether A_s ≅ A_t needs s² = t² above rank 2.
-/

namespace AN
section cyc
variable {n : Nat}

/-! ### Arithmetic on the ring 0, 1, …, n (that is, mod n + 1) -/

theorem fin_two_ne (hn : 2 ≤ n) : (2 : Fin (n + 1)) ≠ 0 := by
  intro h
  have h' : 2 % (n + 1) = 0 := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt (by omega)] at h'; omega

theorem ofNat_succ (k : Nat) : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
  apply Fin.ext
  show (k + 1) % (n + 1) = (k % (n + 1) + 1 % (n + 1)) % (n + 1)
  rw [Nat.add_mod]

theorem ofNat_val (m : Fin (n + 1)) : Fin.ofNat (n + 1) m.val = m :=
  Fin.ext (Nat.mod_eq_of_lt m.isLt)

/-- "Next on the ring" in plain numbers: one step up, or from n back to 0. -/
theorem next_iff (a b : Fin (n + 1)) : b = a + 1 ↔ (a.val + 1 = b.val ∨ (a.val = n ∧ b.val = 0)) := by
  have hb := b.isLt
  by_cases h : a = Fin.last n
  · subst h; rw [Fin.last_add_one]
    constructor
    · intro e; right; rw [e]; exact ⟨rfl, rfl⟩
    · intro e; apply Fin.ext; simp only [Fin.val_last] at e; show b.val = 0; omega
  · have hlt : a < Fin.last n := by
      have := a.isLt
      have : a.val ≠ n := fun e => h (Fin.ext e)
      show a.val < n; omega
    have hv := Fin.val_add_one_of_lt hlt
    have : a.val < n := hlt
    constructor
    · intro e; left; rw [e, hv]
    · intro e; apply Fin.ext; rw [hv]; omega

theorem rev_eq_sub (m : Fin (n + 1)) : m.rev = -1 - m := by
  have h : m.rev + m = Fin.last n := by
    apply Fin.ext
    show (n + 1 - (m.val + 1) + m.val) % (n + 1) = n
    have := m.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have := Fin.last_add_one n
  grind

/-- A one-to-one map of the ring that keeps neighbours is a turn, or a turn after a flip. -/
theorem ring_rigid (hn : 2 ≤ n) (p : Fin (n + 1) → Fin (n + 1)) (inj : ∀ a b, p a = p b → a = b)
    (adj : ∀ a, p (a + 1) = p a + 1 ∨ p a = p (a + 1) + 1) :
    (∀ m, p m = m + p 0) ∨ (∀ m, p m = p 0 - m) := by
  have t2 := fin_two_ne hn
  have back : ∀ a, p (a + 1 + 1) ≠ p a := by
    intro a h; have := inj _ _ h; apply t2; grind
  have z0 : Fin.ofNat (n + 1) 0 = 0 := rfl
  rcases adj 0 with h0 | h0
  · left
    have key : ∀ k, p (Fin.ofNat (n + 1) k) = Fin.ofNat (n + 1) k + p 0 ∧
        p (Fin.ofNat (n + 1) k + 1) = Fin.ofNat (n + 1) k + 1 + p 0 := by
      intro k
      induction k with
      | zero => rw [z0]; constructor <;> grind
      | succ k ih =>
        rw [ofNat_succ]; refine ⟨ih.2, ?_⟩
        have b := back (Fin.ofNat (n + 1) k)
        rcases adj (Fin.ofNat (n + 1) k + 1) with h | h
        · rw [h, ih.2]; grind
        · exfalso; apply b; grind
    intro m; have := (key m.val).1; rwa [ofNat_val] at this
  · right
    have key : ∀ k, p (Fin.ofNat (n + 1) k) = p 0 - Fin.ofNat (n + 1) k ∧
        p (Fin.ofNat (n + 1) k + 1) = p 0 - (Fin.ofNat (n + 1) k + 1) := by
      intro k
      induction k with
      | zero => rw [z0]; constructor <;> grind
      | succ k ih =>
        rw [ofNat_succ]; refine ⟨ih.2, ?_⟩
        have b := back (Fin.ofNat (n + 1) k)
        rcases adj (Fin.ofNat (n + 1) k + 1) with h | h
        · exfalso; apply b; grind
        · grind
    intro m; have := (key m.val).1; rwa [ofNat_val] at this

/-- The 2(n+1) maps of the ring: the turn m ↦ m + k, and the flip-and-turn m ↦ k − m. -/
def cyc (f : Bool) (k m : Fin (n + 1)) : Fin (n + 1) := if f then k - m else m + k

/-- They are pairwise different (n ≥ 2), so there really are 2(n + 1) of them. -/
theorem cyc_distinct (hn : 2 ≤ n) (f g : Bool) (k l : Fin (n + 1)) (h : ∀ m, cyc f k m = cyc g l m) :
    f = g ∧ k = l := by
  have t2 := fin_two_ne hn
  have a := h 0; have b := h 1
  cases f <;> cases g <;> simp only [cyc, ite_true, ite_false, Bool.false_eq_true] at a b
  · exact ⟨rfl, by grind⟩
  · exfalso; apply t2; grind
  · exfalso; apply t2; grind
  · exact ⟨rfl, by grind⟩

/-- The inverse of each map is again one of them. -/
def cinv (f : Bool) (k : Fin (n + 1)) : Fin (n + 1) := if f then k else -k
theorem cyc_cinv (f : Bool) (k m : Fin (n + 1)) : cyc f k (cyc f (cinv f k) m) = m := by
  cases f <;> simp only [cyc, cinv, ite_true, ite_false, Bool.false_eq_true] <;> grind

end cyc

section ringsum
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

theorem fsum_turn1 (g : Fin (n + 1) → α) : fsum (fun m => g (m + 1)) = fsum g := by
  rw [fsum_head g, fsum]
  have e1 : (fun i : Fin n => g (i.castSucc + 1)) = fun i : Fin n => g i.succ := by
    funext i; rw [Fin.coeSucc_eq_succ]
  rw [e1, Fin.last_add_one]; grind

theorem fsum_turn (g : Fin (n + 1) → α) (k : Fin (n + 1)) : fsum (fun m => g (m + k)) = fsum g := by
  have key : ∀ j : Nat, fsum (fun m => g (m + Fin.ofNat (n + 1) j)) = fsum g := by
    intro j
    induction j with
    | zero =>
      have : (fun m => g (m + Fin.ofNat (n + 1) 0)) = g := by
        funext m; have : Fin.ofNat (n + 1) 0 = 0 := rfl
        rw [this]; congr 1; grind
      rw [this]
    | succ j ih =>
      rw [← ih, ← fsum_turn1 (fun m => g (m + Fin.ofNat (n + 1) j))]
      congr 1; funext m; rw [ofNat_succ]; congr 1; grind
  have := key k.val; rwa [ofNat_val] at this

theorem fsum_flip (g : Fin (n + 1) → α) (k : Fin (n + 1)) : fsum (fun m => g (k - m)) = fsum g := by
  rw [← fsum_turn g (k + 1), ← fsum_rev (fun m => g (m + (k + 1)))]
  congr 1; funext m; rw [rev_eq_sub]; congr 1; grind

end ringsum
end AN
namespace AN
section points
variable {α : Type} [Lean.Grind.Field α] {N : Nat}

/-- Steps 1 to 3 for any squaring of the shape z ↦ z² − F(z)·𝟙, where F does not see a constant added to z:
a linear onto map that keeps it only moves the points around, and keeps F. -/
theorem points_permute (h2 : (2 : α) ≠ 0) (hN : 3 ≤ N) (F : (Fin N → α) → α)
    (F1 : F (fun _ => 1) = 0) (Fs : ∀ z, F (fun i => z i + 1) = F z)
    (M : (Fin N → α) → Fin N → α)
    (add : ∀ z w, M (fun i => z i + w i) = fun m => M z m + M w m)
    (smul : ∀ c z, M (fun i => c * z i) = fun m => c * M z m)
    (onto : ∀ w, ∃ z, M z = w)
    (sq : ∀ z m, M (fun i => z i * z i - F z) m = M z m * M z m - F (M z)) :
    ∃ p : Fin N → Fin N, (∀ a b, p a = p b → a = b) ∧ (∀ z m, M z m = z (p m)) ∧ ∀ z, F (M z) = F z := by
  have cst : ∀ c m, M (fun _ => c) m = c * M (fun _ => 1) m := by
    intro c m
    have : (fun _ : Fin N => c) = fun i => c * (fun _ => 1) i := by funext i; grind
    rw [this, smul]
  have sq' : ∀ z m, M (fun i => z i * z i) m - F z * M (fun _ => 1) m = M z m * M z m - F (M z) := by
    intro z m
    have : (fun i => z i * z i - F z) = fun i => (fun i => z i * z i) i + (fun _ => - F z) i := by funext i; grind
    have h := sq z m
    rw [this, add] at h; simp only [cst (- F z)] at h; grind
  -- step 1: M fixes 𝟙
  have one : M (fun _ => 1) = fun _ => 1 := by
    obtain ⟨x, hx⟩ := onto (fun _ => 1)
    funext m
    have a := sq' x m
    have b := sq' (fun i => x i + 1) m
    have c := sq' (fun _ => 1) m
    have e : (fun i => (x i + 1) * (x i + 1)) = fun i => (fun i => x i * x i) i + (fun i => (fun i => 2 * x i) i + (fun _ => 1) i) i := by
      funext i; grind
    have e1 : (fun _ : Fin N => (1 : α) * 1) = fun _ => 1 := by funext i; grind
    have m1 : M (fun i => x i + 1) = fun i => M (fun _ => 1) i + 1 := by
      have := add x (fun _ => 1); rw [this, hx]; funext i; grind
    rw [e, add, add, smul, m1] at b
    rw [e1, F1] at c
    rw [Fs, Fs] at b
    simp only [hx, F1] at a b
    grind
  have Psq : ∀ z m, M (fun i => z i * z i) m - M z m * M z m = F z - F (M z) := by
    intro z m; have := sq' z m; rw [one] at this; grind
  have S : PointSym M := by
    refine ⟨add, smul, one, ?_, ?_⟩
    · intro z m k; rw [Psq, Psq]
    · intro m k hmk
      obtain ⟨z, hz⟩ := onto (dl m)
      refine ⟨z, ?_⟩
      rw [hz, dl_self, dl_ne (Ne.symm hmk)]
      intro h; apply h2; grind
  have hex := fun m => S.coord h2 hN m
  have hp : ∀ m z, M z m = z (Classical.choose (hex m)) := fun m => Classical.choose_spec (hex m)
  refine ⟨fun m => Classical.choose (hex m), ?_, fun z m => hp m z, ?_⟩
  · intro a b hab
    apply Classical.byContradiction; intro hne
    obtain ⟨z, hz⟩ := S.sep a b hne
    exact hz (by rw [hp, hp]; exact congrArg z hab)
  · intro z
    have h : 0 < N := by omega
    have := Psq z ⟨0, h⟩; rw [hp, hp] at this; grind

end points

section prods
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

/-- The product with every cross term scaled by t: e_a² = −1, e_a e_b = t·sgn(b − a) e_b. At t = 1 it is `mul`. -/
def mulT (t : α) (x y : A α n) : A α n :=
  ⟨x.r * y.r - fsum (fun a => x.v a * y.v a),
   fun m => x.r * y.v m + x.v m * y.r + t * (y.v m * fsum (fun a => sg a m * x.v a))⟩

/-- Bermejo Valdés's own rank-2 product: i² = j² = −1, ij = 0, ji = t(i + j). -/
def mulBV (t : α) (x y : A α 2) : A α 2 :=
  ⟨x.r * y.r - x.v 0 * y.v 0 - x.v 1 * y.v 1,
   fun m => x.r * y.v m + x.v m * y.r + t * (x.v 1 * y.v 0)⟩

/-- j ↦ −j. -/
def flipJ (x : A α 2) : A α 2 := ⟨x.r, fun m => if m = 0 then x.v 0 else - x.v 1⟩
end prods

section algT
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

theorem mulT_one (x y : A α n) : mulT 1 x y = mul x y :=
  A.ext' rfl (fun m => by simp only [mulT, mul]; grind)

theorem tableT (t : α) (a b : Fin n) : mulT t (u a : A α n) (u b) =
    if a = b then ⟨-1, fun _ => 0⟩ else smul (t * sg a b) (u b) := by
  have h := table (α := α) a b
  have hr := congrArg A.r h
  have hv := fun m => congrArg (fun y => A.v y m) h
  by_cases e : a = b
  · subst e; rw [ite_eq_left rfl] at hr hv ⊢
    apply A.ext'
    · exact hr
    · intro m; have := hv m; simp only [mul, mulT, u] at this ⊢; grind
  · rw [ite_eq_right e] at hr hv ⊢
    apply A.ext'
    · simp only [mul, mulT, u, smul] at hr ⊢; grind
    · intro m; have := hv m; simp only [mul, mulT, u, smul] at this ⊢; grind

/-- Stretch the imaginary part by t. -/
def sc (t : α) (x : A α n) : A α n := ⟨x.r, fun m => t * x.v m⟩

/-- Point coordinates: z_m − z_{m−1} = t·c_m (Bermejo Valdés), with (z_0 + z_n)/2 = r (ours). -/
def ptT (t : α) (x : A α n) : Fin (n + 1) → α := pt (sc t x)
def unT (t : α) (z : Fin (n + 1) → α) : A α n := sc t⁻¹ (unpt z)

theorem sc_sc {s t : α} (h : s * t = 1) (x : A α n) : sc s (sc t x) = x :=
  A.ext' rfl (fun m => by simp only [sc]; grind)
theorem ptT_unT (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (z : Fin (n + 1) → α) : ptT t (unT t z) = z := by
  unfold ptT unT; rw [sc_sc (by grind), pt_unpt h2]
theorem unT_ptT (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) : unT t (ptT t x) = x := by
  unfold ptT unT; rw [unpt_pt h2, sc_sc (by grind)]
theorem ptT_inj (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) {x y : A α n} (h : ∀ m, ptT t x m = ptT t y m) : x = y := by
  rw [← unT_ptT h2 ht x, ← unT_ptT h2 ht y]; congr 1; funext m; exact h m
theorem ptT_add (t : α) (x y : A α n) (m) : ptT t (add x y) m = ptT t x m + ptT t y m := by
  have : sc t (add x y) = add (sc t x) (sc t y) := A.ext' rfl (fun m => by simp only [sc, add]; grind)
  unfold ptT; rw [this, pt_add]
theorem ptT_smul (t c : α) (x : A α n) (m) : ptT t (smul c x) m = c * ptT t x m := by
  have : sc t (smul c x) = smul c (sc t x) := A.ext' rfl (fun m => by simp only [sc, smul]; grind)
  unfold ptT; rw [this, pt_smul]
theorem ptT_step (h2 : (2 : α) ≠ 0) (t : α) (x : A α n) (m : Fin n) :
    ptT t x m.succ - ptT t x m.castSucc = t * x.v m := pt_step h2 (sc t x) m
theorem ptT_ends (h2 : (2 : α) ≠ 0) (t : α) (x : A α n) : ptT t x 0 + ptT t x (Fin.last n) = 2 * x.r :=
  pt_ends h2 (sc t x)
theorem ptT_sigma (t : α) (x : A α n) (m) : ptT t (sigma x) m = ptT t x m.rev := by
  have : sc t (sigma x) = sigma (sc t x) := A.ext' rfl (fun m => by simp only [sc, sigma]; grind)
  unfold ptT; rw [this, pt_sigma]

/-- The closing edge (z_n − z_0)²/4 and the n steps, as symmetric forms. -/
def cl (z w : Fin (n + 1) → α) : α := hf * hf * ((z (Fin.last n) - z 0) * (w (Fin.last n) - w 0))
def st (z w : Fin (n + 1) → α) : α := fsum (fun m : Fin n => (z m.succ - z m.castSucc) * (w m.succ - w m.castSucc))

/-- Bermejo Valdés's Eₜ: (z_n − z_0)²/4 + t⁻² Σ (z_m − z_{m−1})². -/
def ET (t : α) (z : Fin (n + 1) → α) : α := cl z z + t⁻¹ * t⁻¹ * st z z
def BT (t : α) (z w : Fin (n + 1) → α) : α := cl z w + t⁻¹ * t⁻¹ * st z w

theorem st_add (z w : Fin (n + 1) → α) :
    st (fun i => z i + w i) (fun i => z i + w i) = st z z + st w w + 2 * st z w := by
  unfold st; rw [← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext m; grind
theorem ET_add (t : α) (z w : Fin (n + 1) → α) : ET t (fun i => z i + w i) = ET t z + ET t w + 2 * BT t z w := by
  unfold ET BT; rw [st_add]; unfold cl; grind
theorem BT_symm (t : α) (z w : Fin (n + 1) → α) : BT t z w = BT t w z := by
  have : st z w = st w z := by unfold st; congr 1; funext m; grind
  unfold BT; rw [this]; unfold cl; grind

/-- Lemma 1 with t: squaring is "square every point, then subtract the same Eₜ from all of them". -/
theorem ptT_sq (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) (m : Fin (n + 1)) :
    ptT t (mulT t x x) m = ptT t x m * ptT t x m - ET t (ptT t x) := by
  have hv : st (ptT t x) (ptT t x) = t * t * fsum (fun a => x.v a * x.v a) := by
    unfold st; rw [← fsum_mul]; congr 1; funext m; rw [ptT_step h2]; grind
  have hm : (fun a : Fin n => (sc t x).v a * (sc t x).v a) = fun a => t * t * (x.v a * x.v a) := by
    funext a; simp only [sc]; grind
  have hs : ∀ m, fsum (fun a : Fin n => sg a m * (sc t x).v a) = t * fsum (fun a => sg a m * x.v a) := by
    intro m; rw [← fsum_mul]; congr 1; funext a; simp only [sc]; grind
  have e : sc t (mulT t x x) = add (mul (sc t x) (sc t x)) (smul ((t * t - 1) * fsum (fun a => x.v a * x.v a)) one) := by
    apply A.ext'
    · simp only [add, mul, smul, one, hm, fsum_mul]; simp only [sc, mulT]; grind
    · intro m; simp only [add, mul, smul, one, hs]; simp only [sc, mulT]; grind
  have hE : E (pt (sc t x)) = cl (ptT t x) (ptT t x) + st (ptT t x) (ptT t x) := rfl
  have hE' : ET t (ptT t x) = cl (ptT t x) (ptT t x) + t⁻¹ * t⁻¹ * st (ptT t x) (ptT t x) := rfl
  have p : ptT t x m = pt (sc t x) m := rfl
  have q : ptT t (mulT t x x) m = pt (sc t (mulT t x x)) m := rfl
  rw [q, e, pt_add, pt_smul, pt_one, pt_sq h2, hE, hE', p, hv]; grind

/-- The edge weights with t: −1/t² between neighbours on the string, −¼ between its two ends, 0 otherwise. -/
theorem BT_dl (hn : 2 ≤ n) (t : α) (a b : Fin (n + 1)) (hab : a.val < b.val) :
    (a.val + 1 = b.val ∧ BT t (dl a) (dl b) = -(t⁻¹ * t⁻¹)) ∨
    (a.val = 0 ∧ b.val = n ∧ BT t (dl a) (dl b) = -(hf * hf)) ∨
    (a.val + 1 ≠ b.val ∧ ¬ (a.val = 0 ∧ b.val = n) ∧ BT t (dl a) (dl b) = 0) := by
  have bn := b.isLt
  have a1 : dl (α := α) a (Fin.last n) = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  have b0 : dl (α := α) b 0 = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  have hB : Bil (α := α) (dl a) (dl b) = cl (dl a) (dl b) + st (dl a) (dl b) := rfl
  have hC : (a.val = 0 ∧ b.val = n) ∨ cl (α := α) (dl a) (dl b) = 0 := by
    by_cases h0 : a.val = 0
    · by_cases h1 : b.val = n
      · exact Or.inl ⟨h0, h1⟩
      · right; have : dl (α := α) b (Fin.last n) = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        unfold cl; rw [this, b0]; grind
    · right; have : dl (α := α) a 0 = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
      unfold cl; rw [this, a1]; grind
  rcases Bil_dl (α := α) hn a b hab with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, h', e⟩
  · left; refine ⟨h, ?_⟩
    rcases hC with hC | hC
    · omega
    · unfold BT; rw [hB, hC] at e; grind
  · right; left; refine ⟨h, h', ?_⟩
    have c : cl (α := α) (dl a) (dl b) = -(hf * hf) := by
      have ea : a = 0 := Fin.ext h
      have eb : b = Fin.last n := Fin.ext h'
      unfold cl; rw [a1, b0]; subst ea; subst eb; rw [dl_self, dl_self]; grind
    unfold BT; rw [hB, c] at e; grind
  · right; right; refine ⟨h, h', ?_⟩
    rcases hC with hC | hC
    · exact absurd hC h'
    · unfold BT; rw [hB, hC] at e; grind

/-- A linear, onto map that keeps the squares of the product with t. -/
structure SquareSymT (t : α) (L : A α n → A α n) : Prop where
  add : ∀ x y, L (add x y) = add (L x) (L y)
  smul : ∀ c x, L (smul c x) = smul c (L x)
  onto : ∀ y, ∃ x, L x = y
  sq : ∀ x, L (mulT t x x) = mulT t (L x) (L x)

/-- Every symmetry of squaring moves the points around and keeps the edge weights (any t ≠ 0). -/
theorem SquareSymT.perm (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) {L : A α n → A α n} (H : SquareSymT t L) :
    ∃ p : Fin (n + 1) → Fin (n + 1), (∀ a b, p a = p b → a = b) ∧ (∀ x m, ptT t (L x) m = ptT t x (p m)) ∧
      ∀ a b, BT t (dl (p a)) (dl (p b)) = BT t (dl a) (dl b) := by
  have F1 : ET t (fun _ : Fin (n + 1) => (1 : α)) = 0 := by
    unfold ET cl st; rw [fsum_zero _ (by intro i; grind)]; grind
  have Fs : ∀ z : Fin (n + 1) → α, ET t (fun i => z i + 1) = ET t z := by
    intro z; unfold ET cl st
    have : (fun m : Fin n => (z m.succ + 1 - (z m.castSucc + 1)) * (z m.succ + 1 - (z m.castSucc + 1)))
      = fun m => (z m.succ - z m.castSucc) * (z m.succ - z m.castSucc) := by funext m; grind
    rw [this]; grind
  obtain ⟨p, inj, hp, hF⟩ := points_permute h2 (by omega) (ET t) F1 Fs (fun z => ptT t (L (unT t z)))
    (by
      intro z w; funext m
      have : unT t (fun i => z i + w i) = AN.add (unT t z) (unT t w) := by
        apply ptT_inj h2 ht; intro m; rw [ptT_add, ptT_unT h2 ht, ptT_unT h2 ht, ptT_unT h2 ht]
      rw [this, H.add, ptT_add])
    (by
      intro c z; funext m
      have : unT t (fun i => c * z i) = AN.smul c (unT t z) := by
        apply ptT_inj h2 ht; intro m; rw [ptT_smul, ptT_unT h2 ht, ptT_unT h2 ht]
      rw [this, H.smul, ptT_smul])
    (by
      intro w; obtain ⟨x, hx⟩ := H.onto (unT t w)
      exact ⟨ptT t x, by rw [unT_ptT h2 ht, hx, ptT_unT h2 ht]⟩)
    (by
      intro z m
      have : unT t (fun i => z i * z i - ET t z) = mulT t (unT t z) (unT t z) := by
        apply ptT_inj h2 ht; intro m; rw [ptT_sq h2 ht, ptT_unT h2 ht, ptT_unT h2 ht]
      rw [this, H.sq, ptT_sq h2 ht])
  refine ⟨p, inj, ?_, ?_⟩
  · intro x m; have := hp (ptT t x) m; rwa [unT_ptT h2 ht] at this
  · intro a b
    let M : (Fin (n + 1) → α) → Fin (n + 1) → α := fun z => ptT t (L (unT t z))
    have hM : ∀ z, M z = fun m => z (p m) := fun z => funext (hp z)
    have hF' : ∀ z, ET t (fun m => z (p m)) = ET t z := fun z => by rw [← hM]; exact hF z
    have Pdl : ∀ a, (fun m => dl (α := α) (p a) (p m)) = dl a := by
      intro a; funext m
      by_cases h : m = a
      · subst h; rw [dl_self, dl_self]
      · rw [dl_ne h, dl_ne (fun e => h (inj _ _ e))]
    have x1 := hF' (fun i => dl (p a) i + dl (p b) i)
    have x2 := hF' (dl (p a))
    have x3 := hF' (dl (p b))
    rw [ET_add, ET_add] at x1
    rw [Pdl] at x1 x2 x3
    rw [Pdl] at x1
    grind

end algT
end AN
namespace AN
section dihedral
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- The 2(n+1) maps "turn the ring of points by k" (f = false) and "flip, then turn" (f = true), as maps of the algebra. -/
def ringMap (t : α) (f : Bool) (k : Fin (n + 1)) (x : A α n) : A α n := unT t (fun m => ptT t x (cyc f k m))

theorem ptT_ringMap (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (f : Bool) (k : Fin (n + 1)) (x : A α n) (m) :
    ptT t (ringMap t f k x) m = ptT t x (cyc f k m) := by unfold ringMap; rw [ptT_unT h2 ht]

theorem ne_zero_of_sq4 (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) : t ≠ 0 := by
  have key : ∀ c d : α, c * d = 1 → c * c = 0 → c = 0 := by
    intro c d e e'
    have : c = c * c * d := by grind
    rw [this, e']; grind
  intro h
  exact h2 (key 2 hf (hf_eq h2) (by rw [h] at h4; grind))
theorem inv_of_sq4 (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) : t⁻¹ * t⁻¹ = (hf * hf : α) := by
  have ht := ne_zero_of_sq4 h2 h4; have hh := hf_eq h2; grind
theorem sq4_of_inv (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (h : t⁻¹ * t⁻¹ = (hf * hf : α)) : t * t = 4 := by
  have hh := hf_eq h2; grind

/-- At t² = 4 the closing edge weighs the same as the others: Eₜ = ¼ Σ over the whole ring. No edge is marked. -/
theorem ET_ring (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) (z : Fin (n + 1) → α) :
    ET t z = hf * hf * fsum (fun m => (z (m + 1) - z m) * (z (m + 1) - z m)) := by
  unfold ET; rw [inv_of_sq4 h2 h4, fsum, Fin.last_add_one]
  have : (fun i : Fin n => (z (i.castSucc + 1) - z i.castSucc) * (z (i.castSucc + 1) - z i.castSucc))
      = fun i => (z i.succ - z i.castSucc) * (z i.succ - z i.castSucc) := by funext i; rw [Fin.coeSucc_eq_succ]
  rw [this]; unfold cl st; grind

theorem ET_cyc (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) (f : Bool) (k : Fin (n + 1)) (z : Fin (n + 1) → α) :
    ET t (fun m => z (cyc f k m)) = ET t z := by
  rw [ET_ring h2 h4, ET_ring h2 h4]; congr 1
  cases f
  · rw [← fsum_turn (fun m => (z (m + 1) - z m) * (z (m + 1) - z m)) k]
    congr 1; funext m; simp only [cyc, ite_false, Bool.false_eq_true]
    have : m + 1 + k = m + k + 1 := by grind
    rw [this]
  · rw [← fsum_flip (fun m => (z (m + 1) - z m) * (z (m + 1) - z m)) (k - 1)]
    congr 1; funext m; simp only [cyc, ite_true]
    have e1 : k - 1 - m + 1 = k - m := by grind
    have e2 : k - (m + 1) = k - 1 - m := by grind
    rw [e1, e2]; grind

/-- At t² = 4 each of the 2(n+1) ring maps keeps squares. -/
theorem ringMap_keeps (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) (f : Bool) (k : Fin (n + 1)) :
    SquareSymT t (ringMap t f k : A α n → A α n) := by
  have ht := ne_zero_of_sq4 h2 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y; apply ptT_inj h2 ht; intro m
    rw [ptT_ringMap h2 ht, ptT_add, ptT_add, ptT_ringMap h2 ht, ptT_ringMap h2 ht]
  · intro c x; apply ptT_inj h2 ht; intro m
    rw [ptT_ringMap h2 ht, ptT_smul, ptT_smul, ptT_ringMap h2 ht]
  · intro y; refine ⟨ringMap t f (cinv f k) y, ?_⟩
    apply ptT_inj h2 ht; intro m
    rw [ptT_ringMap h2 ht, ptT_ringMap h2 ht]; congr 1
    cases f <;> simp only [cyc, cinv, ite_true, ite_false, Bool.false_eq_true] <;> grind
  · intro x; apply ptT_inj h2 ht; intro m
    have e : ptT t (ringMap t f k x) = fun m => ptT t x (cyc f k m) := funext (ptT_ringMap h2 ht f k x)
    rw [ptT_ringMap h2 ht, ptT_sq h2 ht, ptT_sq h2 ht, e, ET_cyc h2 h4]

/-- **The dihedral theorem** (claimed by Bermejo Valdés for ℝ). At t² = 4 and every rank n ≥ 2, the linear onto maps
that keep squares are exactly the 2(n+1) turns and flips of the ring of n+1 points. -/
theorem dihedral (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) (L : A α n → A α n) :
    SquareSymT t L ↔ ∃ f k, ∀ x, L x = ringMap t f k x := by
  have ht := ne_zero_of_sq4 h2 h4
  have hh := hf_eq h2
  constructor
  · intro H
    obtain ⟨p, inj, hp, hB⟩ := H.perm hn h2 ht
    have w0 : (hf * hf : α) ≠ 0 := by intro h; apply h2; grind
    -- weight −¼ exactly on ring neighbours
    have lt_case : ∀ a b : Fin (n + 1), a.val < b.val →
        (BT t (dl a) (dl b) = -(hf * hf : α) ↔ (b = a + 1 ∨ a = b + 1)) := by
      intro a b h
      rw [next_iff, next_iff]
      rcases BT_dl (α := α) hn t a b h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e]
      · rw [inv_of_sq4 h2 h4]; exact ⟨fun _ => Or.inl (Or.inl h'), fun _ => rfl⟩
      · exact ⟨fun _ => Or.inr (Or.inr ⟨h'', h'⟩), fun _ => rfl⟩
      · constructor
        · intro q; exfalso; apply w0; grind
        · intro q; exfalso; omega
    have nb : ∀ a b : Fin (n + 1), a ≠ b → (BT t (dl a) (dl b) = -(hf * hf : α) ↔ (b = a + 1 ∨ a = b + 1)) := by
      intro a b hab
      have : a.val ≠ b.val := fun e => hab (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne this with h | h
      · exact lt_case a b h
      · rw [BT_symm, lt_case b a h]; exact Or.comm
    have step_ne : ∀ a : Fin (n + 1), a ≠ a + 1 := by
      intro a h; apply fin_two_ne hn; grind
    have adj : ∀ a, p (a + 1) = p a + 1 ∨ p a = p (a + 1) + 1 := by
      intro a
      apply (nb (p a) (p (a + 1)) (fun e => step_ne a (inj _ _ e))).1
      rw [hB]; exact (nb a (a + 1) (step_ne a)).2 (Or.inl rfl)
    rcases ring_rigid hn p inj adj with R | R
    · refine ⟨false, p 0, fun x => ptT_inj h2 ht (fun m => ?_)⟩
      rw [hp, ptT_ringMap h2 ht, R]; rfl
    · refine ⟨true, p 0, fun x => ptT_inj h2 ht (fun m => ?_)⟩
      rw [hp, ptT_ringMap h2 ht, R]; rfl
  · rintro ⟨f, k, h⟩
    have : L = ringMap t f k := funext h
    rw [this]; exact ringMap_keeps h2 h4 f k

/-- The 2(n+1) maps are pairwise different, so the group has exactly 2(n+1) elements. -/
theorem dihedral_distinct (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (f g : Bool) (k l : Fin (n + 1))
    (h : ∀ x : A α n, ringMap t f k x = ringMap t g l x) : f = g ∧ k = l := by
  apply cyc_distinct hn
  intro m
  have h' := congrArg (fun y => ptT t y m) (h (unT t (dl (cyc f k m))))
  simp only [ptT_ringMap h2 ht, ptT_unT h2 ht] at h'
  rw [dl_self] at h'
  apply Classical.byContradiction; intro hne
  rw [dl_ne (fun e => hne e.symm)] at h'
  apply h2; grind

/-- They compose as the dihedral group: turns add, and a flip reverses a turn. -/
theorem dihedral_law (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (f g : Bool) (k l : Fin (n + 1)) (x : A α n) :
    ringMap t f k (ringMap t g l x) = ringMap t (f != g) (if g then l - k else k + l) x := by
  apply ptT_inj h2 ht; intro m
  rw [ptT_ringMap h2 ht, ptT_ringMap h2 ht, ptT_ringMap h2 ht]; congr 1
  cases f <;> cases g <;> simp [cyc] <;> grind

/-- The identity is the turn by 0 and σ is the flip z_m ↦ z_{n−m}, at every t ≠ 0. -/
theorem ringMap_id (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) : ringMap t false 0 x = x := by
  apply ptT_inj h2 ht; intro m; rw [ptT_ringMap h2 ht]; congr 1; simp only [cyc, ite_false, Bool.false_eq_true]; grind
theorem ringMap_sigma (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) : ringMap t true (Fin.last n) x = sigma x := by
  apply ptT_inj h2 ht; intro m; rw [ptT_ringMap h2 ht, ptT_sigma, rev_eq_sub]; congr 1
  have := Fin.last_add_one n
  simp only [cyc, ite_true]; grind

/-- σ keeps the full product at every t. -/
theorem sigma_mulT (t : α) (x y : A α n) : sigma (mulT t x y) = mulT t (sigma x) (sigma y) := by
  have h := sigma_mul x y
  apply A.ext'
  · have h' := congrArg A.r h; exact h'
  · intro m; have := congrArg (fun z => A.v z m) h
    simp only [sigma, mul, mulT] at this ⊢; grind

/-- **Away from t² = 4** (and t ≠ 0) one edge stays marked, and only the identity and σ keep squares. t = 1 is Theorem A. -/
theorem two_only (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (h4 : t * t ≠ 4) {L : A α n → A α n}
    (H : SquareSymT t L) : (∀ x, L x = x) ∨ (∀ x, L x = sigma x) := by
  obtain ⟨p, inj, hp, hB⟩ := H.perm hn h2 ht
  have hh := hf_eq h2
  have w1 : t⁻¹ * t⁻¹ ≠ (hf * hf : α) := fun h => h4 (sq4_of_inv h2 ht h)
  have s0 : t⁻¹ * t⁻¹ ≠ (0 : α) := by
    intro h; apply h2
    have : (1 : α) = t * t * (t⁻¹ * t⁻¹) := by grind
    rw [h] at this; grind
  have w0 : (hf * hf : α) ≠ 0 := by intro h; apply h2; grind
  have adj_iff : ∀ a b : Fin (n + 1), a ≠ b →
      (BT t (dl a) (dl b) = -(t⁻¹ * t⁻¹) ↔ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) := by
    intro a b hab
    have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rcases BT_dl (α := α) hn t a b h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] <;>
        constructor <;> intro q <;> first | omega | rfl | (exfalso; apply w1; grind) | (exfalso; apply s0; grind)
    · rw [BT_symm]
      rcases BT_dl (α := α) hn t b a h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] <;>
        constructor <;> intro q <;> first | omega | rfl | (exfalso; apply w1; grind) | (exfalso; apply s0; grind)
  have ends_iff : ∀ a b : Fin (n + 1), a ≠ b → (BT t (dl a) (dl b) = -(hf * hf : α) → (a.val = 0 ∨ a.val = n)) := by
    intro a b hab q
    have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rcases BT_dl (α := α) hn t a b h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] at q <;>
        first | omega | (exfalso; apply w1; grind) | (exfalso; apply w0; grind)
    · rw [BT_symm] at q
      rcases BT_dl (α := α) hn t b a h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] at q <;>
        first | omega | (exfalso; apply w1; grind) | (exfalso; apply w0; grind)
  have R := cycle_rigid p inj
    (by
      intro a b h
      have hab : a ≠ b := by intro e; rw [e] at h; omega
      exact (adj_iff (p a) (p b) (fun e => hab (inj _ _ e))).1 (by rw [hB]; exact (adj_iff a b hab).2 (Or.inl h)))
    (by
      have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      apply ends_iff (p 0) (p (Fin.last n)) (fun e => hne (inj _ _ e))
      rw [hB]
      rcases BT_dl (α := α) hn t 0 (Fin.last n) (by simp; omega) with ⟨h', _⟩ | ⟨_, _, e⟩ | ⟨_, h'', _⟩
      · simp at h'; omega
      · exact e
      · exact absurd ⟨rfl, rfl⟩ h'')
  rcases R with R | R
  · left; intro x; apply ptT_inj h2 ht; intro m; rw [hp, R]
  · right; intro x; apply ptT_inj h2 ht; intro m; rw [hp, R, ptT_sigma]

/-- The turn by one point keeps squares exactly when t² = 4: t = ±2 are the only dial settings with the extra symmetry. -/
theorem turn_iff (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) :
    SquareSymT t (ringMap t false 1 : A α n → A α n) ↔ t * t = 4 := by
  constructor
  · intro H; apply Classical.byContradiction; intro h4
    rcases two_only hn h2 ht h4 H with h | h
    · have := (dihedral_distinct hn h2 ht false false 1 0 (fun x => by rw [h, ringMap_id h2 ht])).2
      apply fin_two_ne hn; grind
    · have := (dihedral_distinct hn h2 ht false true 1 (Fin.last n) (fun x => by rw [h, ringMap_sigma h2 ht])).1
      cases this
  · intro h4; exact ringMap_keeps h2 h4 false 1

/-- The turn written out at rank 2, t = 2: r + ai + bj ↦ (r − b) + bi − (a + b)j. -/
theorem turn_rank2 (h2 : (2 : α) ≠ 0) (x : A α 2) :
    ringMap 2 false 1 x = ⟨x.r - x.v 1, fun m => if m = 0 then x.v 1 else -(x.v 0 + x.v 1)⟩ := by
  have hh := hf_eq h2
  have hi : (2 : α)⁻¹ = hf := rfl
  have c0 : cyc (n := 2) false 1 0 = 1 := by decide
  have c1 : cyc (n := 2) false 1 1 = 2 := by decide
  have c2 : cyc (n := 2) false 1 2 = 0 := by decide
  have s1 := ptT_step h2 2 x 0
  have s2 := ptT_step h2 2 x 1
  have e := ptT_ends h2 2 x
  have k0 : (Fin.castSucc 0 : Fin 3) = 0 := rfl
  have k1 : (Fin.succ 0 : Fin 3) = 1 := rfl
  have k2 : (Fin.castSucc 1 : Fin 3) = 1 := rfl
  have k3 : (Fin.succ 1 : Fin 3) = 2 := rfl
  have k4 : (Fin.last 2) = 2 := rfl
  rw [k0, k1] at s1; rw [k2, k3] at s2; rw [k4] at e
  apply A.ext'
  · simp only [ringMap, unT, sc, unpt, k4, c0, c2]; grind
  · intro m
    match m with
    | 0 => simp only [ringMap, unT, sc, unpt, hi]
           show hf * (ptT 2 x (cyc false 1 1) - ptT 2 x (cyc false 1 0)) = x.v 1
           rw [c0, c1]; grind
    | 1 => simp only [ringMap, unT, sc, unpt, hi]
           show hf * (ptT 2 x (cyc false 1 2) - ptT 2 x (cyc false 1 1)) = -(x.v 0 + x.v 1)
           rw [c1, c2]; grind

/-! ### The full product sees the marked edge at every t ≠ 0 -/

/-- xy − yx. -/
def comm (t : α) (x y : A α n) : A α n := add (mulT t x y) (smul (-1) (mulT t y x))

theorem comm_r (t : α) (x y : A α n) : (comm t x y).r = 0 := by
  have : (fun a => y.v a * x.v a) = fun a => x.v a * y.v a := by funext a; grind
  simp only [comm, add, smul, mulT, this]; grind

/-- The commutator of the neighbours e_a, e_{a+1} on the points: −t² before the point between them, 0 on it, t² after. -/
theorem comm_pt (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (a : Nat) (ha : a + 1 < n) (m : Fin (n + 1)) :
    ptT t (comm t (u ⟨a, by omega⟩) (u ⟨a + 1, ha⟩) : A α n) m
      = t * t * (if m.val < a + 1 then -1 else if m.val = a + 1 then 0 else 1) := by
  have hh := hf_eq h2
  have e : (comm t (u ⟨a, by omega⟩) (u ⟨a + 1, ha⟩) : A α n)
      = unT t (fun m => t * t * (if m.val < a + 1 then -1 else if m.val = a + 1 then 0 else 1)) := by
    apply A.ext'
    · rw [comm_r]
      have h1 : ¬ n < a + 1 := by omega
      have h2 : ¬ n = a + 1 := by omega
      simp [unT, sc, unpt, h1, h2]; grind
    · intro m
      have ne : (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, ha⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp only [comm]; rw [tableT, tableT, ite_eq_right ne, ite_eq_right (Ne.symm ne)]
      simp only [unT, sc, unpt, add, smul, u, sg, Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : m = ⟨a, by omega⟩
      · subst h1; rw [dl_self, dl_ne ne]; simp; grind
      · by_cases h3 : m = ⟨a + 1, ha⟩
        · subst h3; rw [dl_self, dl_ne h1]; simp; grind
        · rw [dl_ne h1, dl_ne h3]
          have k1 : m.val ≠ a := fun e => h1 (Fin.ext e)
          have k2 : m.val ≠ a + 1 := fun e => h3 (Fin.ext e)
          by_cases k : m.val < a
          · have q1 : m.val + 1 < a + 1 := by omega
            have q2 : m.val < a + 1 := by omega
            simp only [q1, q2, ite_true]; grind
          · have q1 : ¬ m.val + 1 < a + 1 := by omega
            have q2 : ¬ m.val < a + 1 := by omega
            have q3 : ¬ m.val + 1 = a + 1 := by omega
            simp only [q1, q2, q3, k2, ite_false]; grind
  rw [e, ptT_unT h2 ht]

/-- A symmetry of squaring that sends commutators to elements with no real part is the identity or σ. -/
theorem rigid_of_comm (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) {L : A α n → A α n} (H : SquareSymT t L)
    (hc : ∀ x y, (L (comm t x y)).r = 0) : (∀ x, L x = x) ∨ (∀ x, L x = sigma x) := by
  by_cases h4 : t * t = 4
  · obtain ⟨p, inj, hp, -⟩ := H.perm hn h2 ht
    obtain ⟨f, k, hL⟩ := (dihedral hn h2 h4 L).1 H
    have t0 : t * t ≠ 0 := by rw [h4]; intro h; apply h2; grind
    have hne : p 0 ≠ p (Fin.last n) := by
      intro e; have := congrArg Fin.val (inj _ _ e); simp at this; omega
    have hne' : (p 0).val ≠ (p (Fin.last n)).val := fun e => hne (Fin.ext e)
    -- the images of the two ends lie on opposite sides of every inner point
    have side : ∀ a, a + 1 < n → ((p 0).val < a + 1 ∧ a + 1 < (p (Fin.last n)).val)
        ∨ ((p (Fin.last n)).val < a + 1 ∧ a + 1 < (p 0).val) := by
      intro a ha
      have e := ptT_ends h2 t (L (comm t (u ⟨a, by omega⟩) (u ⟨a + 1, ha⟩)))
      rw [hc, hp, hp, comm_pt h2 ht, comm_pt h2 ht] at e
      rcases Nat.lt_trichotomy (p 0).val (a + 1) with h | h | h <;>
        rcases Nat.lt_trichotomy (p (Fin.last n)).val (a + 1) with h' | h' | h'
      · exfalso; simp only [h, h', ite_true] at e; grind
      · exfalso; simp [h, h'] at e; grind
      · exact Or.inl ⟨h, h'⟩
      · exfalso; simp [h, h'] at e; grind
      · omega
      · exfalso
        have k1 : ¬ (p (Fin.last n)).val < a + 1 := by omega
        have k2 : ¬ (p (Fin.last n)).val = a + 1 := by omega
        simp [h, k1, k2] at e; grind
      · exact Or.inr ⟨h', h⟩
      · exfalso
        have k1 : ¬ (p 0).val < a + 1 := by omega
        have k2 : ¬ (p 0).val = a + 1 := by omega
        simp [h', k1, k2] at e; grind
      · exfalso
        have k1 : ¬ (p 0).val < a + 1 := by omega
        have k2 : ¬ (p 0).val = a + 1 := by omega
        have k3 : ¬ (p (Fin.last n)).val < a + 1 := by omega
        have k4 : ¬ (p (Fin.last n)).val = a + 1 := by omega
        simp only [k1, k2, k3, k4, ite_false] at e; grind
    have s1 := side 0 (by omega)
    have s2 := side (n - 2) (by omega)
    have b1 := (p 0).isLt; have b2 := (p (Fin.last n)).isLt
    -- so the ends go to the ends, and the ring map is the turn by 0 or the flip that swaps the ends
    have pc : ∀ m, p m = cyc f k m := by
      intro m
      have h := congrArg (fun y => ptT t y m) (hL (unT t (dl (p m))))
      simp only [hp, ptT_ringMap h2 ht, ptT_unT h2 ht] at h
      rw [dl_self] at h
      apply Classical.byContradiction; intro hne
      rw [dl_ne (fun e => hne e.symm)] at h
      apply h2; grind
    have p0 := pc 0; have pl := pc (Fin.last n)
    have ll := Fin.last_add_one n
    have t2 := fin_two_ne hn
    have ends : (p 0 = 0 ∧ p (Fin.last n) = Fin.last n) ∨ (p 0 = Fin.last n ∧ p (Fin.last n) = 0) := by
      rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
      · left; exact ⟨Fin.ext (by show (p 0).val = 0; omega), Fin.ext (by show (p (Fin.last n)).val = n; omega)⟩
      · omega
      · omega
      · right; exact ⟨Fin.ext (by show (p 0).val = n; omega), Fin.ext (by show (p (Fin.last n)).val = 0; omega)⟩
    cases f <;> simp only [cyc, ite_true, ite_false, Bool.false_eq_true] at p0 pl
    · rcases ends with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · left; intro x; rw [hL]
        have : k = 0 := by grind
        rw [this, ringMap_id h2 ht]
      · exfalso; apply t2; grind
    · rcases ends with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exfalso; apply t2; grind
      · right; intro x; rw [hL]
        have : k = Fin.last n := by grind
        rw [this, ringMap_sigma h2 ht]
  · exact two_only hn h2 ht h4 H

/-- **Theorem B with t.** Aut = {1, σ} for every t ≠ 0, t = ±2 included: the extra turns keep squares, not products.
At t = 1 this is `automorphisms` without its hypothesis 3 ≠ 0. -/
theorem automorphismsT (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) {L : A α n → A α n}
    (hadd : ∀ x y, L (add x y) = add (L x) (L y)) (hsmul : ∀ c x, L (smul c x) = smul c (L x))
    (onto : ∀ y, ∃ x, L x = y) (hmul : ∀ x y, L (mulT t x y) = mulT t (L x) (L y)) :
    (∀ x, L x = x) ∨ (∀ x, L x = sigma x) :=
  rigid_of_comm hn h2 ht ⟨hadd, hsmul, onto, fun x => hmul x x⟩ (fun x y => by
    have : L (comm t x y) = comm t (L x) (L y) := by unfold comm; rw [hadd, hsmul, hmul, hmul]
    rw [this, comm_r])

/-- Theorem B for the product itself (t = 1) over any field with 2 ≠ 0, F₃ included. -/
theorem automorphisms_two (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {L : A α n → A α n}
    (hadd : ∀ x y, L (add x y) = add (L x) (L y)) (hsmul : ∀ c x, L (smul c x) = smul c (L x))
    (onto : ∀ y, ∃ x, L x = y) (hmul : ∀ x y, L (mul x y) = mul (L x) (L y)) :
    (∀ x, L x = x) ∨ (∀ x, L x = sigma x) :=
  automorphismsT (t := 1) hn h2 (by intro h; apply h2; grind) hadd hsmul onto
    (fun x y => by rw [mulT_one, mulT_one]; exact hmul x y)

/-- For every t ≠ 0 the algebra is not isomorphic to its opposite. -/
theorem not_iso_oppositeT (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) :
    ¬ ∃ L : A α n → A α n, (∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧
      (∀ y, ∃ x, L x = y) ∧ (∀ x y, L (mulT t x y) = mulT t (L y) (L x)) := by
  rintro ⟨L, hadd, hsmul, onto, hanti⟩
  have hm : ∀ x y, L (mulT t x y) = mulT t (L x) (L y) := by
    rcases rigid_of_comm hn h2 ht ⟨hadd, hsmul, onto, fun x => hanti x x⟩ (fun x y => by
        have : L (comm t x y) = comm t (L y) (L x) := by unfold comm; rw [hadd, hsmul, hanti, hanti]
        rw [this, comm_r]) with h | h
    · intro x y; simp only [h]
    · intro x y; simp only [h]; exact sigma_mulT t x y
  have com : ∀ x y : A α n, mulT t x y = mulT t y x := by
    intro x y
    obtain ⟨a, ha⟩ := onto x; obtain ⟨b, hb⟩ := onto y
    rw [← ha, ← hb, ← hm, hanti]
  have c := com (u ⟨0, by omega⟩) (u ⟨1, by omega⟩)
  rw [tableT, tableT, ite_eq_right (by simp), ite_eq_right (by simp)] at c
  have c' := congrArg (fun y => A.v y ⟨1, by omega⟩) c
  simp only [smul, u, dl_self, sg] at c'
  rw [dl_ne (by simp)] at c'
  simp at c'
  apply ht; grind

/-- t ≠ 0 is needed: at t = 0 the cross terms vanish and "negate every unit" keeps the whole product. It is neither 1 nor σ. -/
theorem t_zero_more (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) : ∃ L : A α n → A α n, SquareSymT 0 L ∧
    (∀ x y, L (mulT 0 x y) = mulT 0 (L x) (L y)) ∧ ¬ ((∀ x, L x = x) ∨ (∀ x, L x = sigma x)) := by
  have hm : ∀ x y : A α n, (fun x : A α n => (⟨x.r, fun m => - x.v m⟩ : A α n)) (mulT 0 x y)
      = mulT 0 ⟨x.r, fun m => - x.v m⟩ ⟨y.r, fun m => - y.v m⟩ := by
    intro x y; apply A.ext'
    · have : (fun a => - x.v a * - y.v a) = fun a => x.v a * y.v a := by funext a; grind
      simp only [mulT, this]
    · intro m; simp only [mulT]; grind
  refine ⟨fun x => ⟨x.r, fun m => - x.v m⟩, ⟨?_, ?_, ?_, fun x => hm x x⟩, hm, ?_⟩
  · intro x y; apply A.ext' <;> simp only [add] <;> grind
  · intro c x; apply A.ext' <;> simp only [smul] <;> grind
  · intro y; exact ⟨⟨y.r, fun m => - y.v m⟩, A.ext' rfl (fun m => by grind)⟩
  · intro h
    rcases h with h | h
    · have := congrArg (fun y => A.v y ⟨0, by omega⟩) (h (u ⟨0, by omega⟩))
      simp only [u, dl_self] at this; apply h2; grind
    · have := congrArg (fun y => A.v y ⟨0, by omega⟩) (h (u ⟨0, by omega⟩))
      simp only [u, dl_self, sigma] at this
      rw [dl_ne (by intro e; have := congrArg Fin.val e; simp [Fin.rev] at this; omega)] at this
      apply h2; grind

end dihedral
end AN
namespace AN
section ladder
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-! ### The rank ladder: copies of rank n inside rank n + 1 -/

/-- Put a 0 in slot a. -/
def ins (a : Fin (n + 1)) (f : Fin n → α) (m : Fin (n + 1)) : α :=
  if h : m.val < a.val then f ⟨m.val, by have := a.isLt; omega⟩
  else if h' : m.val = a.val then 0 else f ⟨m.val - 1, by have := m.isLt; omega⟩

theorem fsum_ins (a : Fin (n + 1)) (f : Fin n → α) : fsum (ins a f) = fsum f := by
  induction n with
  | zero =>
    have ha := a.isLt
    have : a.val = 0 := by omega
    simp [fsum, ins]; grind
  | succ n ih =>
    have ha := a.isLt
    by_cases h : a.val = n + 1
    · rw [fsum]
      have e : (fun i : Fin (n + 1) => ins a f i.castSucc) = f := by
        funext i; have := i.isLt
        have h1 : i.val < a.val := by omega
        simp [ins, h1]
      have e' : ins a f (Fin.last (n + 1)) = 0 := by simp [ins, h]
      rw [e, e']; grind
    · have hlt : a.val < n + 1 := by omega
      have e : (fun i : Fin (n + 1) => ins a f i.castSucc) = ins ⟨a.val, hlt⟩ (fun i : Fin n => f i.castSucc) := by
        funext i
        simp only [ins, Fin.val_castSucc]
        by_cases h1 : i.val < a.val
        · simp only [h1, dite_true]; rfl
        · by_cases h2 : i.val = a.val
          · simp [h2]
          · simp only [h1, h2, dite_false]; rfl
      have e' : ins a f (Fin.last (n + 1)) = f (Fin.last n) := by
        have h1 : ¬ n + 1 < a.val := by omega
        have h2 : ¬ n + 1 = a.val := by omega
        simp only [ins, Fin.val_last, h1, h2, dite_false]; rfl
      show fsum (fun i : Fin (n + 1) => ins a f i.castSucc) + ins a f (Fin.last (n + 1)) = fsum f
      rw [e, ih, e']; rfl

/-- Rank n inside rank n + 1, leaving slot a empty. -/
def skip (a : Fin (n + 1)) (x : A α n) : A α (n + 1) := ⟨x.r, ins a x.v⟩

/-- **Ladder, every t.** Leaving out any one unit gives a copy of rank n inside rank n + 1, for the full product: n + 1 copies. -/
theorem skip_mul (t : α) (a : Fin (n + 1)) (x y : A α n) : skip a (mulT t x y) = mulT t (skip a x) (skip a y) := by
  apply A.ext'
  · have : (fun q => ins a x.v q * ins a y.v q) = ins a (fun q => x.v q * y.v q) := by
      funext q; unfold ins; split
      · rfl
      · split
        · grind
        · rfl
    simp only [skip, mulT, this, fsum_ins]
  · intro m
    by_cases hm : m.val = a.val
    · simp only [skip, mulT, ins, hm, dite_true, dite_false, Nat.lt_irrefl]; grind
    · -- the slot of rank n that lands on m
      have ha := a.isLt; have hml := m.isLt
      have hq : ∃ q : Fin n, (∀ f : Fin n → α, ins a f m = f q) ∧
          (fun b => sg (α := α) b m * ins a x.v b) = ins a (fun b => sg b q * x.v b) := by
        by_cases h1 : m.val < a.val
        · refine ⟨⟨m.val, by omega⟩, fun f => by simp only [ins, h1, dite_true], ?_⟩
          funext b; unfold ins sg
          by_cases b1 : b.val < a.val
          · simp only [b1, dite_true]
          · by_cases b2 : b.val = a.val
            · simp only [b2, Nat.lt_irrefl, dite_true, dite_false]; grind
            · have c1 : ¬ b.val < m.val := by omega
              have c2 : m.val < b.val := by omega
              have c3 : ¬ b.val - 1 < m.val := by omega
              have c4 : m.val < b.val - 1 := by omega
              simp only [b1, b2, c1, c2, c3, c4, dite_false, ite_true, ite_false]
        · refine ⟨⟨m.val - 1, by omega⟩, fun f => by simp only [ins, h1, hm, dite_false], ?_⟩
          funext b; unfold ins sg
          by_cases b1 : b.val < a.val
          · have c1 : b.val < m.val := by omega
            have c2 : b.val < m.val - 1 := by omega
            simp only [b1, c1, c2, dite_true, ite_true]
          · by_cases b2 : b.val = a.val
            · simp only [b2, Nat.lt_irrefl, dite_true, dite_false]; grind
            · rcases Nat.lt_trichotomy b.val m.val with c | c | c
              · have c2 : b.val - 1 < m.val - 1 := by omega
                simp only [b1, b2, c, c2, dite_false, ite_true]
              · have c0 : ¬ m.val < a.val := by omega
                simp only [c, c0, hm, dite_false, Nat.lt_irrefl, ite_false]
              · have c1 : ¬ b.val < m.val := by omega
                have c2 : ¬ b.val - 1 < m.val - 1 := by omega
                have c3 : m.val - 1 < b.val - 1 := by omega
                simp only [b1, b2, c, c1, c2, c3, dite_false, ite_true, ite_false]
      obtain ⟨q, hq, hs⟩ := hq
      simp only [skip, mulT, hq, hs, fsum_ins]

theorem skip_inj (a : Fin (n + 1)) {x y : A α n} (h : skip a x = skip a y) : x = y := by
  apply A.ext'
  · have h' := congrArg A.r h; exact h'
  · intro m
    have h' := fun q => congrArg (fun z => A.v z q) h
    simp only [skip] at h'
    by_cases c : m.val < a.val
    · have := h' m.castSucc
      simp only [ins, Fin.val_castSucc, c, dite_true] at this; exact this
    · have := h' m.succ
      have c1 : ¬ m.val + 1 < a.val := by omega
      have c2 : ¬ m.val + 1 = a.val := by omega
      simp only [ins, Fin.val_succ, c1, c2, dite_false] at this; exact this

/-- Rank n inside rank n + 1 with the ring closed instead: keep the n + 1 points and repeat z_0 at the far end. -/
def close (t : α) (x : A α n) : A α (n + 1) :=
  unT t (fun m : Fin (n + 2) => if h : m.val < n + 1 then ptT t x ⟨m.val, h⟩ else ptT t x 0)

theorem ptT_close (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) (m : Fin (n + 2)) :
    ptT t (close t x) m = if h : m.val < n + 1 then ptT t x ⟨m.val, h⟩ else ptT t x 0 := by
  unfold close; rw [ptT_unT h2 ht]

theorem close_inj (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) {x y : A α n} (h : close t x = close t y) : x = y := by
  apply ptT_inj h2 ht; intro m
  have := congrArg (fun z => ptT t z m.castSucc) h
  simp only [ptT_close h2 ht, Fin.val_castSucc, m.isLt, dite_true] at this; exact this

/-- On the closed copy every edge weighs 1/t², the closing one too. -/
theorem ET_close (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) :
    ET t (ptT t (close t x)) = ET t (ptT t x)
      + (t⁻¹ * t⁻¹ - hf * hf) * ((ptT t x (Fin.last n) - ptT t x 0) * (ptT t x (Fin.last n) - ptT t x 0)) := by
  have e : ptT t (close t x) = fun m : Fin (n + 2) => if h : m.val < n + 1 then ptT t x ⟨m.val, h⟩ else ptT t x 0 :=
    funext (ptT_close h2 ht x)
  have c0 : ptT t (close t x) 0 = ptT t x 0 := by rw [e]; simp
  have cl0 : ptT t (close t x) (Fin.last (n + 1)) = ptT t x 0 := by rw [e]; simp
  have cs : ∀ i : Fin n, ptT t (close t x) i.castSucc.succ - ptT t (close t x) i.castSucc.castSucc
      = ptT t x i.succ - ptT t x i.castSucc := by
    intro i; have := i.isLt
    have h1 : i.val + 1 < n + 1 := by omega
    have h2 : i.val < n + 1 := by omega
    rw [e]; simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, dite_true]; rfl
  have cn : ptT t (close t x) (Fin.last n).succ - ptT t (close t x) (Fin.last n).castSucc
      = ptT t x 0 - ptT t x (Fin.last n) := by
    rw [e]; simp [Fin.last]
  have s : st (ptT t (close t x)) (ptT t (close t x)) = st (ptT t x) (ptT t x)
      + (ptT t x 0 - ptT t x (Fin.last n)) * (ptT t x 0 - ptT t x (Fin.last n)) := by
    unfold st; rw [fsum, cn]; simp only [cs]
  unfold ET; rw [s]; unfold cl; rw [c0, cl0]; grind

/-- **Ladder, closing link.** The closed copy keeps squares exactly when t² = 4. So rank n + 1 holds one more copy of
rank n there, by the square (n + 2 in all, one for each link of the ring). -/
theorem close_sq_iff (hn : 1 ≤ n) (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) :
    (∀ x : A α n, close t (mulT t x x) = mulT t (close t x) (close t x)) ↔ t * t = 4 := by
  have key : ∀ (x : A α n) m, ptT t (close t (mulT t x x)) m = ptT t (mulT t (close t x) (close t x)) m
      + (t⁻¹ * t⁻¹ - hf * hf) * ((ptT t x (Fin.last n) - ptT t x 0) * (ptT t x (Fin.last n) - ptT t x 0)) := by
    intro x m
    rw [ptT_sq h2 ht, ET_close h2 ht, ptT_close h2 ht, ptT_close h2 ht]
    by_cases h : m.val < n + 1
    · simp only [h, dite_true]; rw [ptT_sq h2 ht]; grind
    · simp only [h, dite_false]; rw [ptT_sq h2 ht]; grind
  constructor
  · intro h
    have k := key (unT t (dl 0)) 0
    rw [h, ptT_unT h2 ht, dl_self, dl_ne (by intro e; have := congrArg Fin.val e; simp at this; omega)] at k
    exact sq4_of_inv h2 ht (by grind)
  · intro h4 x; apply ptT_inj h2 ht; intro m
    rw [key, inv_of_sq4 h2 h4]; grind

/-- Link m of the ring: z_{m+1} − z_m, counted mod n + 1. Slot m empty is link m = 0; the closed copy is the last link = 0. -/
def link (t : α) (x : A α n) (m : Fin (n + 1)) : α := ptT t x (m + 1) - ptT t x m

theorem link_slot (h2 : (2 : α) ≠ 0) (t : α) (x : A α n) (m : Fin n) : link t x m.castSucc = t * x.v m := by
  unfold link; rw [Fin.coeSucc_eq_succ, ptT_step h2]
theorem link_close (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (x : A α n) : link t (close t x) (Fin.last (n + 1)) = 0 := by
  unfold link; rw [Fin.last_add_one, ptT_close h2 ht, ptT_close h2 ht]; simp; grind
/-- The turn walks the links, so at t² = 4 it carries each copy to the next. -/
theorem link_walks (h2 : (2 : α) ≠ 0) {t : α} (ht : t ≠ 0) (k : Fin (n + 1)) (x : A α n) (m : Fin (n + 1)) :
    link t (ringMap t false k x) m = link t x (m + k) := by
  unfold link; rw [ptT_ringMap h2 ht, ptT_ringMap h2 ht]
  simp only [cyc, ite_false, Bool.false_eq_true]
  have : m + 1 + k = m + k + 1 := by grind
  rw [this]

/-! ### Bermejo Valdés's own rank-2 family: i² = j² = −1, ij = 0, ji = t(i + j) (arXiv 2610.12483) -/

theorem flipJ_flipJ (x : A α 2) : flipJ (flipJ x) = x :=
  A.ext' rfl (fun m => by match m with | 0 => rfl | 1 => simp [flipJ]; grind)

/-- His square and ours (cross terms scaled by t) are the same map, after j ↦ −j. -/
theorem bv_same_square (t : α) (x : A α 2) : flipJ (mulBV t x x) = mulT t (flipJ x) (flipJ x) := by
  apply A.ext'
  · simp [flipJ, mulBV, mulT, fsum, Fin.last]; grind
  · intro m
    match m with
    | 0 => simp [flipJ, mulBV, mulT, fsum, sg, Fin.last]; grind
    | 1 => simp [flipJ, mulBV, mulT, fsum, sg, Fin.last]; grind

/-- So squaring in his family has exactly the six symmetries of a triangle at t² = 4. -/
theorem bv_six (h2 : (2 : α) ≠ 0) {t : α} (h4 : t * t = 4) (L : A α 2 → A α 2) :
    ((∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧ (∀ y, ∃ x, L x = y) ∧
      ∀ x, L (mulBV t x x) = mulBV t (L x) (L x)) ↔ ∃ f k, ∀ x, L x = flipJ (ringMap t f k (flipJ x)) := by
  have fa : ∀ x y : A α 2, flipJ (add x y) = add (flipJ x) (flipJ y) := fun x y =>
    A.ext' rfl (fun m => by match m with | 0 => rfl | 1 => simp [flipJ, add]; grind)
  have fs : ∀ c (x : A α 2), flipJ (smul c x) = smul c (flipJ x) := fun c x =>
    A.ext' rfl (fun m => by match m with | 0 => rfl | 1 => simp [flipJ, smul]; grind)
  have sb : ∀ x : A α 2, mulBV t x x = flipJ (mulT t (flipJ x) (flipJ x)) := fun x => by
    rw [← bv_same_square, flipJ_flipJ]
  constructor
  · rintro ⟨ha, hs, ho, hq⟩
    have H : SquareSymT t (fun x => flipJ (L (flipJ x))) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y; simp only [fa, ha]
      · intro c x; simp only [fs, hs]
      · intro y; obtain ⟨x, hx⟩ := ho (flipJ y)
        exact ⟨flipJ x, by simp only [flipJ_flipJ, hx]⟩
      · intro x
        have := hq (flipJ x)
        rw [sb, flipJ_flipJ] at this
        simp only [this, bv_same_square]
    obtain ⟨f, k, h⟩ := (dihedral (by omega) h2 h4 _).1 H
    refine ⟨f, k, fun x => ?_⟩
    rw [← h, flipJ_flipJ, flipJ_flipJ]
  · rintro ⟨f, k, h⟩
    have H := ringMap_keeps (n := 2) h2 h4 f k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y; rw [h, h, h, fa, H.add, fa]
    · intro c x; rw [h, h, fs, H.smul, fs]
    · intro y; obtain ⟨x, hx⟩ := H.onto (flipJ y)
      exact ⟨flipJ x, by rw [h, flipJ_flipJ, hx, flipJ_flipJ]⟩
    · intro x; rw [h, h, bv_same_square, H.sq, sb, flipJ_flipJ]

end ladder
end AN
