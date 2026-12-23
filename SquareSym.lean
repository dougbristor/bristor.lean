-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# Theorems A and B: the symmetries of squaring in Aₙ, at every rank n ≥ 2 (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-22 by insights, an AI agent.
Alejandro Jesús Bermejo Valdés suggested that 1 and σ are the only linear symmetries of squaring at every rank, and that Aₙ is
never isomorphic to its opposite for n ≥ 2 (letter of 18 December 2026). The proof is ours (the point form, 18 December 2026), in
four steps, marked below; so are the corollaries Aut(Aₙ) = {1, σ} and `no_derivations`.

    e_a² = −1,   e_a e_b = sgn(b − a) e_b  (a ≠ b),   1 the identity        (canon i-roll: i·j = +j)

  * `theoremA`         a linear onto map with L(x²) = L(x)² is the identity or σ : e_m ↦ −e_{n+1−m}
  * `symmetries_exist` both of those do keep squares;  `sigma_ne_id`: they are different
  * `automorphisms`    so Aut(Aₙ) = {1, σ};  `sigma_mul`: σ keeps the whole product
  * `not_iso_opposite` Aₙ is not isomorphic to its opposite
  * `no_derivations`  D(x²) = D(x)x + xD(x) forces D = 0, at every rank (by coefficients)
  * `rank2`            rank 2 written out;  rank 3 for `B3.mul` itself is `theoremA_B3` in bridge_sq.lean
  * `table`, `one_mul`, `mul_one`, `mul_add_*`, `mul_smul_*`: `mul` IS the bilinear extension of the rule, at every rank

Scalars: any field with 2 ≠ 0 and 3 ≠ 0 (ℝ, ℚ, ℂ, F₅ …). 3 ≠ 0 is needed: over F₃ the light edge weighs ¼ = 1, the same
as the others, and the whole dihedral group of the (n+1)-cycle keeps squares (brute force: brute_sq.py).
"Onto" is all of "invertible" that is used, and it cannot be dropped (`onto_needed`).
Not here: Theorem C (NormMin.lean). The Eₜ family (cross terms scaled by t) is RingSym.lean, which also proves the F₃ case.
-/

namespace AN

section core
variable {α : Type} [Lean.Grind.Field α]

/-- The basis point δ_i: 1 at i, 0 elsewhere. -/
def dl {N : Nat} (i : Fin N) : Fin N → α := fun j => if j = i then 1 else 0

theorem dl_self {N : Nat} (i : Fin N) : dl (α := α) i i = 1 := by simp [dl]
theorem dl_ne {N : Nat} {i j : Fin N} (h : j ≠ i) : dl (α := α) i j = 0 := by simp [dl, h]

/-- A linear functional on Fin N → α that kills every δ_i is zero (the only finite-dimensional fact used). -/
theorem lin_ext {N : Nat} (f : (Fin N → α) → α)
    (hadd : ∀ z w, f (fun i => z i + w i) = f z + f w)
    (hsmul : ∀ c z, f (fun i => c * z i) = c * f z)
    (h0 : ∀ i, f (dl i) = 0) (z : Fin N → α) : f z = 0 := by
  have key : ∀ k : Nat, k ≤ N → f (fun j => if j.val < k then z j else 0) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h := hsmul 0 z
      have e : (fun j : Fin N => if j.val < 0 then z j else 0) = (fun i => 0 * z i) := by
        funext j; simp; grind
      rw [e, h]; grind
    | succ k ih =>
      intro hk
      have hkN : k < N := by omega
      have e : (fun j : Fin N => if j.val < k + 1 then z j else 0)
          = (fun i => (fun j : Fin N => if j.val < k then z j else 0) i
                + (fun j => z ⟨k, hkN⟩ * dl ⟨k, hkN⟩ j) i) := by
        funext j
        by_cases h1 : j.val < k
        · have : j ≠ ⟨k, hkN⟩ := by intro h; rw [h] at h1; simp at h1
          have h2 : j.val < k + 1 := by omega
          simp only [h1, h2, ite_true, dl_ne this]; grind
        · by_cases h3 : j.val = k
          · have : j = ⟨k, hkN⟩ := Fin.ext h3
            subst this
            simp only [dl_self]; simp; grind
          · have : j ≠ ⟨k, hkN⟩ := by intro h; exact h3 (by rw [h])
            have h2 : ¬ j.val < k + 1 := by omega
            simp only [h1, h2, ite_false, dl_ne this]; grind
      rw [e, hadd, hsmul, h0, ih (by omega)]; grind
  have h := key N (Nat.le_refl N)
  have e : (fun j : Fin N => if j.val < N then z j else 0) = z := by
    funext j; simp [j.isLt]
  rwa [e] at h

/-- What steps 2 and 3 need about P = the symmetry read on the points. -/
structure PointSym {N : Nat} (P : (Fin N → α) → Fin N → α) : Prop where
  add : ∀ z w, P (fun i => z i + w i) = fun m => P z m + P w m
  smul : ∀ c z, P (fun i => c * z i) = fun m => c * P z m
  one : P (fun _ => 1) = fun _ => 1
  sq : ∀ z m k, P (fun i => z i * z i) m - P z m * P z m = P (fun i => z i * z i) k - P z k * P z k
  sep : ∀ m k, m ≠ k → ∃ z, P z m ≠ P z k

variable {N : Nat} {P : (Fin N → α) → Fin N → α}

theorem PointSym.diag (H : PointSym P) (i m k : Fin N) :
    P (dl i) m - P (dl i) m * P (dl i) m = P (dl i) k - P (dl i) k * P (dl i) k := by
  have h := H.sq (dl i) m k
  have e : (fun j => dl (α := α) i j * dl i j) = dl i := by
    funext j; by_cases h : j = i
    · subst h; simp only [dl_self]; grind
    · simp only [dl_ne h]; grind
  rwa [e] at h

theorem PointSym.off (H : PointSym P) (h2 : (2 : α) ≠ 0) {i j : Fin N} (hij : i ≠ j) (m k : Fin N) :
    P (dl i) m * P (dl j) m = P (dl i) k * P (dl j) k := by
  have h := H.sq (fun l => dl i l + dl j l) m k
  have e : (fun l => (dl (α := α) i l + dl j l) * (dl i l + dl j l)) = fun l => dl i l + dl j l := by
    funext l; by_cases a : l = i
    · subst a; simp only [dl_self, dl_ne hij]; grind
    · by_cases b : l = j
      · subst b; simp only [dl_self, dl_ne a]; grind
      · simp only [dl_ne a, dl_ne b]; grind
  rw [e, H.add] at h
  have h1 := H.diag i m k
  have h3 := H.diag j m k
  simp only at h
  grind

/-- A row that lives on two indices is that combination of two coordinates. -/
theorem PointSym.row2 (H : PointSym P) (m i j : Fin N) (hij : i ≠ j)
    (hz : ∀ l, l ≠ i → l ≠ j → P (dl l) m = 0) (z : Fin N → α) :
    P z m = P (dl i) m * z i + P (dl j) m * z j := by
  have h := lin_ext (fun z => P z m - (P (dl i) m * z i + P (dl j) m * z j))
    (by intro z w; simp only [H.add]; grind) (by intro c z; simp only [H.smul]; grind)
    (by
      intro l
      by_cases h1 : l = i
      · subst h1; simp only [dl_self, dl_ne (Ne.symm hij)]; grind
      · by_cases h2 : l = j
        · subst h2; simp only [dl_self, dl_ne hij]; grind
        · simp only [hz l h1 h2, dl_ne (Ne.symm h1), dl_ne (Ne.symm h2)]; grind) z
  grind

/-- Step 2: two different rows live on the same two indices, and sum to z_i + z_j. -/
theorem PointSym.pair (H : PointSym P) (h2 : (2 : α) ≠ 0) (m k : Fin N) (hmk : m ≠ k) :
    ∃ i j, i ≠ j ∧ (∀ l, l ≠ i → l ≠ j → P (dl l) m = 0 ∧ P (dl l) k = 0) ∧
      P (dl i) m + P (dl i) k = 1 ∧ P (dl j) m + P (dl j) k = 1 ∧ P (dl i) m + P (dl j) m = 1 := by
  -- some column separates the two rows
  have hi : ∃ i, P (dl i) m ≠ P (dl i) k := by
    apply Classical.byContradiction
    intro hno
    obtain ⟨z, hz⟩ := H.sep m k hmk
    apply hz
    have h := lin_ext (fun z => P z m - P z k)
      (by intro z w; simp only [H.add]; grind) (by intro c z; simp only [H.smul]; grind)
      (by intro i
          have : P (dl i) m = P (dl i) k := Classical.byContradiction fun h => hno ⟨i, h⟩
          simp only [this]; grind) z
    grind
  obtain ⟨i, hi⟩ := hi
  -- where the rows agree (off i), both vanish
  have agree0 : ∀ l, l ≠ i → P (dl l) m = P (dl l) k → P (dl l) m = 0 := by
    intro l hl he
    have := H.off h2 (Ne.symm hl) m k
    grind
  -- a second column separates them, since each row sums to 1
  have hj : ∃ j, j ≠ i ∧ P (dl j) m ≠ P (dl j) k := by
    apply Classical.byContradiction
    intro hno
    have he : ∀ l, l ≠ i → P (dl l) m = P (dl l) k := fun l hl =>
      Classical.byContradiction fun h => hno ⟨l, hl, h⟩
    have one : ∀ q, (∀ l, l ≠ i → P (dl l) q = 0) → P (dl i) q = 1 := by
      intro q hq
      have h := lin_ext (fun z => P z q - P (dl i) q * z i)
        (by intro z w; simp only [H.add]; grind) (by intro c z; simp only [H.smul]; grind)
        (by intro l
            by_cases h1 : l = i
            · subst h1; simp only [dl_self]; grind
            · simp only [hq l h1, dl_ne (Ne.symm h1)]; grind) (fun _ => 1)
      simp only [H.one] at h; grind
    have h1 := one m (fun l hl => agree0 l hl (he l hl))
    have h3 := one k (fun l hl => by rw [← he l hl]; exact agree0 l hl (he l hl))
    exact hi (by rw [h1, h3])
  obtain ⟨j, hji, hj⟩ := hj
  have di := H.diag i m k
  have dj := H.diag j m k
  have oij := H.off h2 (Ne.symm hji) m k
  have si : P (dl i) m + P (dl i) k = 1 := by grind
  have sj : P (dl j) m + P (dl j) k = 1 := by grind
  have hz : ∀ l, l ≠ i → l ≠ j → P (dl l) m = 0 ∧ P (dl l) k = 0 := by
    intro l hli hlj
    have dlm := H.diag l m k
    have oil := H.off h2 (Ne.symm hli) m k
    have ojl := H.off h2 (Ne.symm hlj) m k
    have he : P (dl l) m = P (dl l) k := by
      apply Classical.byContradiction
      intro hne
      have sl : P (dl l) m + P (dl l) k = 1 := by grind
      grind
    have h0 := agree0 l hli he
    exact ⟨h0, by rw [← he]; exact h0⟩
  refine ⟨i, j, Ne.symm hji, hz, si, sj, ?_⟩
  have h := H.row2 m i j (Ne.symm hji) (fun l a b => (hz l a b).1) (fun _ => 1)
  simp only [H.one] at h; grind

/-- Step 3: with at least three points, each row is a single coordinate. -/
theorem PointSym.coord (H : PointSym P) (h2 : (2 : α) ≠ 0) (hN : 3 ≤ N) (m : Fin N) :
    ∃ p, ∀ z, P z m = z p := by
  have hkl : ∃ k l : Fin N, m ≠ k ∧ m ≠ l ∧ k ≠ l := by
    by_cases h0 : m.val = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro h; rw [h] at h0; simp at h0,
        by intro h; rw [h] at h0; simp at h0, by simp⟩
    · by_cases h1 : m.val = 1
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by intro h; rw [h] at h1; simp at h1,
          by intro h; rw [h] at h1; simp at h1, by simp⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; rw [h] at h0; simp at h0,
          by intro h; rw [h] at h1; simp at h1, by simp⟩
  obtain ⟨k, l, hmk, hml, hkl⟩ := hkl
  obtain ⟨i, j, hij, hz, si, sj, t⟩ := H.pair h2 m k hmk
  obtain ⟨i', j', hij', hz', si', sj', t'⟩ := H.pair h2 m l hml
  -- a row with a zero among its two indices is the other coordinate
  have fin1 : P (dl i) m = 0 → ∃ p, ∀ z, P z m = z p := fun h =>
    ⟨j, fun z => by rw [H.row2 m i j hij (fun l a b => (hz l a b).1) z]; grind⟩
  have fin2 : P (dl j) m = 0 → ∃ p, ∀ z, P z m = z p := fun h =>
    ⟨i, fun z => by rw [H.row2 m i j hij (fun l a b => (hz l a b).1) z]; grind⟩
  by_cases hi : i ≠ i' ∧ i ≠ j'
  · exact fin1 (hz' i hi.1 hi.2).1
  by_cases hj : j ≠ i' ∧ j ≠ j'
  · exact fin2 (hz' j hj.1 hj.2).1
  -- same pair twice: rows k and l agree, against `sep`
  exfalso
  have eqi : P (dl i) k = P (dl i) l := by
    by_cases h : i = i'
    · subst h; grind
    · have : i = j' := Classical.byContradiction fun h' => hi ⟨h, h'⟩
      subst this; grind
  have eqj : P (dl j) k = P (dl j) l := by
    by_cases h : j = i'
    · subst h; grind
    · have : j = j' := Classical.byContradiction fun h' => hj ⟨h, h'⟩
      subst this; grind
  have same : ∀ q, q ≠ i → q ≠ j → P (dl q) l = 0 := by
    intro q hqi hqj
    refine (hz' q ?_ ?_).2
    · intro h; subst h
      by_cases h1 : i = j'
      · by_cases h3 : j = j'
        · exact hij (h1.trans h3.symm)
        · exact hj ⟨fun h => hqj h.symm, h3⟩
      · exact hi ⟨fun h => hqi h.symm, h1⟩
    · intro h; subst h
      by_cases h1 : i = i'
      · by_cases h3 : j = i'
        · exact hij (h1.trans h3.symm)
        · exact hj ⟨h3, fun h => hqj h.symm⟩
      · exact hi ⟨h1, fun h => hqi h.symm⟩
  obtain ⟨z, hne⟩ := H.sep k l hkl
  apply hne
  rw [H.row2 k i j hij (fun q a b => (hz q a b).2) z, H.row2 l i j hij same z, eqi, eqj]

end core
end AN

namespace AN
section alg

/-- Finite sum over Fin n. -/
def fsum {α : Type} [Lean.Grind.CommRing α] : {n : Nat} → (Fin n → α) → α
  | 0, _ => 0
  | n + 1, f => fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

section ring
variable {α : Type} [Lean.Grind.CommRing α]

theorem fsum_add {n : Nat} (f g : Fin n → α) : fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_mul {n : Nat} (c : α) (f : Fin n → α) : fsum (fun i => c * f i) = c * fsum f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_zero {n : Nat} (f : Fin n → α) (h : ∀ i, f i = 0) : fsum f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum, ih _ (fun i => h i.castSucc), h]; grind

theorem fsum_single {n : Nat} (f : Fin n → α) (j : Fin n) (h : ∀ i, i ≠ j → f i = 0) : fsum f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [fsum]
    by_cases hj : j = Fin.last n
    · subst hj
      rw [fsum_zero _ (fun i => h i.castSucc (Fin.ne_of_lt (Fin.castSucc_lt_last i)))]; grind
    · have hlt : j.val < n := by
        have := j.isLt
        have : j.val ≠ n := fun e => hj (Fin.ext e)
        omega
      have hj' : j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [h (Fin.last n) (fun e => hj e.symm),
        ih (fun i => f i.castSucc) ⟨j.val, hlt⟩ (fun i hi => h _ (fun e => hi (by
          apply Fin.ext; have := congrArg Fin.val e; simpa using this)))]
      rw [← hj']; grind

theorem fsum_head {n : Nat} (f : Fin (n + 1) → α) : fsum f = f 0 + fsum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero => simp only [fsum]; have : Fin.last 0 = 0 := rfl; rw [this]; grind
  | succ n ih =>
    have h := ih (fun i => f i.castSucc)
    rw [fsum, h, fsum]
    have e1 : (fun i : Fin n => f (i.succ).castSucc) = (fun i : Fin n => f (i.castSucc).succ) := rfl
    have e2 : f (Fin.castSucc 0) = f 0 := rfl
    have e3 : f (Fin.last (n + 1)) = f (Fin.last n).succ := rfl
    rw [e1, e2, e3]; grind

theorem fsum_rev {n : Nat} (f : Fin n → α) : fsum (fun i => f i.rev) = fsum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fsum_head, fsum]
    have e1 : (fun i : Fin n => f (i.succ).rev) = (fun i : Fin n => (fun q : Fin n => f q.castSucc) i.rev) := by
      funext i; congr 1; apply Fin.ext; simp [Fin.rev]
    have e2 : f (Fin.rev 0) = f (Fin.last n) := by congr 1
    have h := ih (fun q => f q.castSucc)
    rw [e1, h, e2]; grind

end ring
end alg
end AN

namespace AN
section algebra

/-- An element of Aₙ: real part r, and v a = the coefficient of the unit e_{a+1} (lowest rank first). -/
structure A (α : Type) (n : Nat) where
  r : α
  v : Fin n → α

theorem A.ext' {α : Type} {n : Nat} {x y : A α n} (h : x.r = y.r) (h' : ∀ m, x.v m = y.v m) : x = y := by
  cases x; cases y; simp only at h h'; subst h; congr 1; funext m; exact h' m

section ring
variable {α : Type} [Lean.Grind.CommRing α] {n : Nat}

/-- sgn(b − a), the sign in the rule e_a e_b = sgn(b − a) e_b. -/
def sg (a b : Fin n) : α := if a.val < b.val then 1 else if b.val < a.val then -1 else 0

/-- The product of Aₙ: slot m collects r·y_m + x_m·s + y_m·Σ_a sgn(m − a) x_a. -/
def mul (x y : A α n) : A α n :=
  ⟨x.r * y.r - fsum (fun a => x.v a * y.v a),
   fun m => x.r * y.v m + x.v m * y.r + y.v m * fsum (fun a => sg a m * x.v a)⟩

def add (x y : A α n) : A α n := ⟨x.r + y.r, fun m => x.v m + y.v m⟩
def smul (c : α) (x : A α n) : A α n := ⟨c * x.r, fun m => c * x.v m⟩
def one : A α n := ⟨1, fun _ => 0⟩
/-- σ: e_m ↦ −e_{n+1−m} (reverse the ranks, then negate). -/
def sigma (x : A α n) : A α n := ⟨x.r, fun m => - x.v m.rev⟩
end ring

section field
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- One half. -/
def hf : α := (2 : α)⁻¹
theorem hf_eq (h2 : (2 : α) ≠ 0) : 2 * (hf : α) = 1 := by unfold hf; grind

/-- Point form (step 0): z_m = r + ½(Σ_{a≤m} c_a − Σ_{a>m} c_a), m = 0 … n. -/
def pt (x : A α n) (m : Fin (n + 1)) : α :=
  x.r + hf * fsum (fun a : Fin n => if a.val < m.val then x.v a else - x.v a)

def unpt (z : Fin (n + 1) → α) : A α n :=
  ⟨hf * (z 0 + z (Fin.last n)), fun m => z m.succ - z m.castSucc⟩

theorem pt_step (h2 : (2 : α) ≠ 0) (x : A α n) (m : Fin n) : pt x m.succ - pt x m.castSucc = x.v m := by
  have hh := hf_eq h2
  have e : (fun a : Fin n => if a.val < m.succ.val then x.v a else - x.v a)
      = fun a => (if a.val < m.castSucc.val then x.v a else - x.v a) + (if a = m then 2 * x.v a else 0) := by
    funext a
    by_cases h : a = m
    · subst h; simp; grind
    · have : a.val ≠ m.val := fun e => h (Fin.ext e)
      by_cases h1 : a.val < m.val
      · have : a.val < m.val + 1 := by omega
        simp [h, h1, this]; grind
      · have : ¬ a.val < m.val + 1 := by omega
        simp [h, h1, this]; grind
  have s := fsum_single (fun a : Fin n => if a = m then 2 * x.v a else 0) m (by intro i hi; simp [hi])
  simp only [ite_true] at s
  unfold pt
  rw [e, fsum_add, s]; grind

theorem pt_sum (h2 : (2 : α) ≠ 0) (x : A α n) (m : Fin n) :
    pt x m.succ + pt x m.castSucc = 2 * x.r + fsum (fun a => sg a m * x.v a) := by
  have hh := hf_eq h2
  have e : (fun a : Fin n => sg a m * x.v a)
      = fun a => hf * ((if a.val < m.succ.val then x.v a else - x.v a)
          + (if a.val < m.castSucc.val then x.v a else - x.v a)) := by
    funext a
    unfold sg
    by_cases h1 : a.val < m.val
    · have : a.val < m.val + 1 := by omega
      simp [h1, this]; grind
    · by_cases h3 : m.val < a.val
      · have : ¬ a.val < m.val + 1 := by omega
        simp [h1, this, h3]; grind
      · have : a.val < m.val + 1 := by omega
        simp [h1, this, h3]; grind
  rw [e, fsum_mul, fsum_add]; unfold pt; grind

theorem pt_ends (h2 : (2 : α) ≠ 0) (x : A α n) : pt x 0 + pt x (Fin.last n) = 2 * x.r := by
  have hh := hf_eq h2
  have s : fsum (fun a : Fin n => if a.val < (0 : Fin (n + 1)).val then x.v a else - x.v a)
      + fsum (fun a : Fin n => if a.val < (Fin.last n).val then x.v a else - x.v a) = 0 := by
    rw [← fsum_add]; apply fsum_zero; intro a; simp [a.isLt]; grind
  unfold pt; grind

omit [Lean.Grind.Field α] in
/-- A function on 0 … n with no steps is constant. -/
theorem const_of_step (D : Fin (n + 1) → α) (h : ∀ m : Fin n, D m.succ = D m.castSucc) (m : Fin (n + 1)) :
    D m = D 0 := by
  obtain ⟨m, hm⟩ := m
  induction m with
  | zero => rfl
  | succ m ih =>
    have := h ⟨m, by omega⟩
    exact this.trans (ih (by omega))

theorem pt_unpt (h2 : (2 : α) ≠ 0) (z : Fin (n + 1) → α) : pt (unpt z) = z := by
  have hh := hf_eq h2
  have c := const_of_step (fun m => pt (unpt z) m - z m) (by
    intro m; have := pt_step h2 (unpt z) m; simp only [unpt] at this ⊢; grind)
  have e := pt_ends h2 (unpt z)
  have cl := c (Fin.last n)
  funext m
  have cm := c m
  simp only [unpt] at e cl cm ⊢; grind

theorem pt_inj (h2 : (2 : α) ≠ 0) {x y : A α n} (h : ∀ m, pt x m = pt y m) : x = y := by
  have hh := hf_eq h2
  apply A.ext'
  · have a := pt_ends h2 x; have b := pt_ends h2 y; rw [h, h] at a; grind
  · intro m; rw [← pt_step h2 x m, ← pt_step h2 y m, h, h]

theorem unpt_pt (h2 : (2 : α) ≠ 0) (x : A α n) : unpt (pt x) = x :=
  pt_inj h2 (fun m => by rw [pt_unpt h2])

/-- E(z) = (z_n − z_0)²/4 + Σ (z_m − z_{m−1})². -/
def E (z : Fin (n + 1) → α) : α :=
  hf * hf * ((z (Fin.last n) - z 0) * (z (Fin.last n) - z 0))
    + fsum (fun m : Fin n => (z m.succ - z m.castSucc) * (z m.succ - z m.castSucc))

/-- Lemma 1: squaring is "square every point, then subtract the same number E from all of them". -/
theorem pt_sq (h2 : (2 : α) ≠ 0) (x : A α n) (m : Fin (n + 1)) :
    pt (mul x x) m = pt x m * pt x m - E (pt x) := by
  have hh := hf_eq h2
  have c := const_of_step (fun m => pt (mul x x) m - pt x m * pt x m) (by
    intro m
    have a := pt_step h2 (mul x x) m
    have b := pt_step h2 x m
    have d := pt_sum h2 x m
    simp only [mul] at a ⊢; grind)
  have e := pt_ends h2 (mul x x)
  have e' := pt_ends h2 x
  have cl := c (Fin.last n)
  have cm := c m
  have hE : E (pt x) = hf * hf * ((pt x (Fin.last n) - pt x 0) * (pt x (Fin.last n) - pt x 0))
      + fsum (fun a => x.v a * x.v a) := by
    unfold E; simp only [pt_step h2]
  have hr : (mul x x).r = x.r * x.r - fsum (fun a => x.v a * x.v a) := rfl
  rw [hr] at e
  grind


/-! ### Step 4: E sees the points as an (n+1)-cycle with one light edge -/

/-- The symmetric form of E. -/
def Bil (z w : Fin (n + 1) → α) : α :=
  hf * hf * ((z (Fin.last n) - z 0) * (w (Fin.last n) - w 0))
    + fsum (fun m : Fin n => (z m.succ - z m.castSucc) * (w m.succ - w m.castSucc))

theorem Bil_symm (z w : Fin (n + 1) → α) : Bil z w = Bil w z := by
  have e : (fun m : Fin n => (z m.succ - z m.castSucc) * (w m.succ - w m.castSucc))
      = fun m => (w m.succ - w m.castSucc) * (z m.succ - z m.castSucc) := by funext m; grind
  unfold Bil; rw [e]; grind

theorem E_add (z w : Fin (n + 1) → α) : E (fun i => z i + w i) = E z + E w + 2 * Bil z w := by
  have e : (fun m : Fin n => ((z m.succ + w m.succ) - (z m.castSucc + w m.castSucc))
        * ((z m.succ + w m.succ) - (z m.castSucc + w m.castSucc)))
      = fun m => ((z m.succ - z m.castSucc) * (z m.succ - z m.castSucc)
          + (w m.succ - w m.castSucc) * (w m.succ - w m.castSucc))
          + 2 * ((z m.succ - z m.castSucc) * (w m.succ - w m.castSucc)) := by funext m; grind
  unfold E Bil; rw [e, fsum_add, fsum_add, fsum_mul]; grind

/-- The edge weights: −1 between neighbours, −¼ between the two ends, 0 otherwise. -/
theorem Bil_dl (hn : 2 ≤ n) (a b : Fin (n + 1)) (hab : a.val < b.val) :
    (a.val + 1 = b.val ∧ Bil (α := α) (dl a) (dl b) = -1) ∨
    (a.val = 0 ∧ b.val = n ∧ Bil (α := α) (dl a) (dl b) = -(hf * hf)) ∨
    (a.val + 1 ≠ b.val ∧ ¬ (a.val = 0 ∧ b.val = n) ∧ Bil (α := α) (dl a) (dl b) = 0) := by
  have bn := b.isLt
  have a1 : dl (α := α) a (Fin.last n) = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  have b0 : dl (α := α) b 0 = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  by_cases h : a.val + 1 = b.val
  · left; refine ⟨h, ?_⟩
    have an : a.val < n := by omega
    have s := fsum_single (fun m : Fin n => (dl (α := α) a m.succ - dl a m.castSucc) * (dl b m.succ - dl b m.castSucc))
      ⟨a.val, an⟩ (by
        intro m hm
        have hm' : m.val ≠ a.val := fun e => hm (Fin.ext e)
        have x1 : dl (α := α) a m.castSucc = 0 := dl_ne (by intro h; exact hm' (by have := congrArg Fin.val h; simpa using this))
        have x2 : dl (α := α) b m.succ = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        by_cases h3 : m.val = b.val
        · have x3 : dl (α := α) a m.succ = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
          rw [x1, x3]; grind
        · have x3 : dl (α := α) b m.castSucc = 0 := dl_ne (by intro h; exact h3 (by have := congrArg Fin.val h; simpa using this))
          rw [x2, x3]; grind)
    have ea : (⟨a.val, an⟩ : Fin n).castSucc = a := Fin.ext rfl
    have eb : (⟨a.val, an⟩ : Fin n).succ = b := Fin.ext h
    have nab : dl (α := α) a b = 0 := dl_ne (by intro h; have := congrArg Fin.val h; omega)
    have nba : dl (α := α) b a = 0 := dl_ne (by intro h; have := congrArg Fin.val h; omega)
    rw [ea, eb, nab, nba, dl_self, dl_self] at s
    have z : dl (α := α) a 0 * dl b (Fin.last n) = 0 := by
      by_cases h0 : a.val = 0
      · have : dl (α := α) b (Fin.last n) = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [this]; grind
      · have : dl (α := α) a 0 = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [this]; grind
    unfold Bil; rw [s, a1, b0]; grind
  · right
    have s : fsum (fun m : Fin n => (dl (α := α) a m.succ - dl a m.castSucc) * (dl b m.succ - dl b m.castSucc)) = 0 := by
      apply fsum_zero; intro m
      by_cases h1 : m.val = a.val ∨ m.val + 1 = a.val
      · have x1 : dl (α := α) b m.succ = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        have x2 : dl (α := α) b m.castSucc = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [x1, x2]; grind
      · have x1 : dl (α := α) a m.succ = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        have x2 : dl (α := α) a m.castSucc = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [x1, x2]; grind
    by_cases h0 : a.val = 0 ∧ b.val = n
    · left; refine ⟨h0.1, h0.2, ?_⟩
      have ea : a = 0 := Fin.ext h0.1
      have eb : b = Fin.last n := Fin.ext h0.2
      unfold Bil; rw [s, a1, b0]
      subst ea; subst eb; rw [dl_self, dl_self]; grind
    · right; refine ⟨h, h0, ?_⟩
      unfold Bil; rw [s, a1, b0]
      by_cases h3 : a.val = 0
      · have : dl (α := α) b (Fin.last n) = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [this]; grind
      · have : dl (α := α) a 0 = 0 := dl_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
        rw [this]; grind

/-- The cycle argument, in ℕ: a one-to-one map keeping neighbours and the pair of ends is the identity or the flip. -/
theorem cycle_rigid (p : Fin (n + 1) → Fin (n + 1)) (inj : ∀ a b, p a = p b → a = b)
    (adj : ∀ a b : Fin (n + 1), a.val + 1 = b.val → (p a).val + 1 = (p b).val ∨ (p b).val + 1 = (p a).val)
    (ends : (p 0).val = 0 ∨ (p 0).val = n) :
    (∀ m, p m = m) ∨ (∀ m, p m = m.rev) := by
  rcases ends with h0 | h0
  · left
    have key : ∀ k (hk : k < n + 1), (p ⟨k, hk⟩).val = k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k, ih, hk with
        | 0, _, _ => exact h0
        | k + 1, ih, hk =>
          have e := ih k (by omega) (by omega)
          have a := adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
          match k, ih, hk, e, a with
          | 0, _, _, e, a => omega
          | j + 1, ih, hk, e, a =>
            have e' := ih j (by omega) (by omega)
            rcases a with a | a
            · omega
            · have := inj ⟨j + 1 + 1, hk⟩ ⟨j, by omega⟩ (Fin.ext (by omega))
              have := congrArg Fin.val this; simp at this; omega
    intro m; exact Fin.ext (key m.val m.isLt)
  · right
    have key : ∀ k (hk : k < n + 1), (p ⟨k, hk⟩).val + k = n := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        match k, ih, hk with
        | 0, _, _ => exact h0
        | k + 1, ih, hk =>
          have e := ih k (by omega) (by omega)
          have a := adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
          match k, ih, hk, e, a with
          | 0, _, _, e, a =>
            have := (p ⟨0 + 1, by omega⟩).isLt; omega
          | j + 1, ih, hk, e, a =>
            have e' := ih j (by omega) (by omega)
            rcases a with a | a
            · have := inj ⟨j + 1 + 1, hk⟩ ⟨j, by omega⟩ (Fin.ext (by omega))
              have := congrArg Fin.val this; simp at this; omega
            · omega
    intro m; apply Fin.ext; have : (p m).val + m.val = n := key m.val m.isLt
    simp only [Fin.rev]; omega

/-- σ read on the points is the flip z_m ↦ z_{n−m}. -/
theorem pt_sigma (x : A α n) (m : Fin (n + 1)) : pt (sigma x) m = pt x m.rev := by
  have e : (fun a : Fin n => if a.val < m.val then (sigma x).v a else -(sigma x).v a)
      = fun a : Fin n => (fun q : Fin n => if q.val < m.rev.val then x.v q else - x.v q) a.rev := by
    funext a
    have := a.isLt; have := m.isLt
    by_cases h : a.val < m.val
    · have h' : ¬ (a.rev).val < (m.rev).val := by simp only [Fin.rev]; omega
      simp only [h, h', ite_true, ite_false, sigma]
    · have h' : (a.rev).val < (m.rev).val := by simp only [Fin.rev]; omega
      simp only [h, h', ite_true, ite_false, sigma]; grind
  have s := fsum_rev (fun q : Fin n => if q.val < m.rev.val then x.v q else - x.v q)
  unfold pt; rw [e]; exact congrArg (fun t => x.r + hf * t) s

theorem pt_add (x y : A α n) (m) : pt (add x y) m = pt x m + pt y m := by
  have e : (fun a : Fin n => if a.val < m.val then (add x y).v a else - (add x y).v a)
      = fun a => (if a.val < m.val then x.v a else - x.v a) + (if a.val < m.val then y.v a else - y.v a) := by
    funext a; by_cases h : a.val < m.val <;> simp only [h, ite_true, ite_false, add] <;> grind
  unfold pt; rw [e, fsum_add]; simp only [add]; grind

theorem pt_smul (c : α) (x : A α n) (m) : pt (smul c x) m = c * pt x m := by
  have e : (fun a : Fin n => if a.val < m.val then (smul c x).v a else - (smul c x).v a)
      = fun a => c * (if a.val < m.val then x.v a else - x.v a) := by
    funext a; by_cases h : a.val < m.val <;> simp only [h, ite_true, ite_false, smul] <;> grind
  unfold pt; rw [e, fsum_mul]; simp only [smul]; grind

theorem pt_one (m : Fin (n + 1)) : pt (one : A α n) m = 1 := by
  unfold pt; rw [fsum_zero]
  · simp only [one]; grind
  · intro a; simp only [one]; split <;> grind

/-! ### Theorem A -/

/-- A linear, onto map that keeps squares. (Onto is all of "invertible" that is used.) -/
structure SquareSym (L : A α n → A α n) : Prop where
  add : ∀ x y, L (add x y) = add (L x) (L y)
  smul : ∀ c x, L (smul c x) = smul c (L x)
  onto : ∀ y, ∃ x, L x = y
  sq : ∀ x, L (mul x x) = mul (L x) (L x)

/-- Step 1: L fixes 1. -/
theorem SquareSym.one_fixed {L : A α n → A α n} (H : SquareSym L) (h2 : (2 : α) ≠ 0) : L one = one := by
  -- in point form: take x with L x = 1; then (1 + u)² = L((x+1)²) = 1 + 2 + u, and u² = u
  obtain ⟨x, hx⟩ := H.onto one
  have hsq : ∀ y : A α n, ∀ m, pt (mul y y) m = pt y m * pt y m - E (pt y) := fun y m => pt_sq h2 y m
  have e1 : (mul (AN.add x one) (AN.add x one) : A α n) = AN.add (mul x x) (AN.add (AN.smul 2 x) one) := by
    apply pt_inj h2; intro m
    have ex : pt (AN.add x one) = fun i => pt x i + (fun _ => 1) i := by funext i; rw [pt_add, pt_one]
    have z1 : E (fun _ : Fin (n + 1) => (1 : α)) = 0 := by
      unfold E; rw [fsum_zero _ (by intro i; grind)]; grind
    have z2 : Bil (pt x) (fun _ : Fin (n + 1) => (1 : α)) = 0 := by
      unfold Bil; rw [fsum_zero _ (by intro i; grind)]; grind
    rw [hsq, ex, E_add, z1, z2, pt_add, pt_add, pt_smul, pt_one, hsq]; grind
  have e2 := H.sq (AN.add x one)
  rw [e1, H.add, H.add, H.smul, H.add, H.sq, hx] at e2
  have e3 := H.sq one
  have o1 : (mul one one : A α n) = one := by
    apply pt_inj h2; intro m
    have ex : pt (one : A α n) = fun _ => 1 := by funext i; exact pt_one i
    have z1 : E (fun _ : Fin (n + 1) => (1 : α)) = 0 := by
      unfold E; rw [fsum_zero _ (by intro i; grind)]; grind
    rw [hsq, ex, z1]; grind
  rw [o1] at e2 e3
  apply pt_inj h2; intro m
  have ex : pt (AN.add one (L one)) = fun i => pt (L one) i + (fun _ => 1) i := by
    funext i; rw [pt_add, pt_one]; grind
  have z1 : E (fun _ : Fin (n + 1) => (1 : α)) = 0 := by
    unfold E; rw [fsum_zero _ (by intro i; grind)]; grind
  have z2 : Bil (pt (L one)) (fun _ : Fin (n + 1) => (1 : α)) = 0 := by
    unfold Bil; rw [fsum_zero _ (by intro i; grind)]; grind
  have f2 := congrArg (fun y => pt y m) e2
  have f3 := congrArg (fun y => pt y m) e3
  simp only [hsq, ex, E_add, z1, z2, pt_add, pt_smul, pt_one] at f2 f3
  rw [pt_one]; grind

/-- **Theorem A.** For n ≥ 2 a linear onto map of Aₙ that keeps squares is the identity or σ.
Any field with 2 ≠ 0 and 3 ≠ 0 (so ℝ, ℚ, ℂ). -/
theorem theoremA (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0) {L : A α n → A α n} (H : SquareSym L) :
    (∀ x, L x = x) ∨ (∀ x, L x = sigma x) := by
  have hh := hf_eq h2
  -- L read on the points
  let P : (Fin (n + 1) → α) → Fin (n + 1) → α := fun z => pt (L (unpt z))
  have Pdef : ∀ z, P z = pt (L (unpt z)) := fun _ => rfl
  have PL : ∀ x, P (pt x) = pt (L x) := fun x => by rw [Pdef, unpt_pt h2]
  have uadd : ∀ z w : Fin (n + 1) → α, unpt (fun i => z i + w i) = AN.add (unpt z) (unpt w) := by
    intro z w; apply pt_inj h2; intro m; rw [pt_add, pt_unpt h2, pt_unpt h2, pt_unpt h2]
  have usmul : ∀ c (z : Fin (n + 1) → α), unpt (fun i => c * z i) = AN.smul c (unpt z) := by
    intro c z; apply pt_inj h2; intro m; rw [pt_smul, pt_unpt h2, pt_unpt h2]
  have uone : unpt (fun _ : Fin (n + 1) => (1 : α)) = one := by
    apply pt_inj h2; intro m; rw [pt_one, pt_unpt h2]
  -- P(z²) − (Pz)² = E(z) − E(Pz), the same number at every point
  have Psq : ∀ z m, P (fun i => z i * z i) m - P z m * P z m = E z - E (P z) := by
    intro z m
    have a : unpt (fun i => z i * z i) = AN.add (mul (unpt z) (unpt z)) (AN.smul (E z) one) := by
      apply pt_inj h2; intro q
      rw [pt_add, pt_smul, pt_one, pt_sq h2, pt_unpt h2, pt_unpt h2]; grind
    have b : P (fun i => z i * z i) m = P z m * P z m - E (P z) + E z := by
      rw [Pdef, a, H.add, H.smul, H.one_fixed h2, H.sq, pt_add, pt_smul, pt_one, pt_sq h2, ← Pdef]; grind
    rw [b]; grind
  have S : PointSym P := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z w; funext m; rw [Pdef, uadd, H.add, pt_add]
    · intro c z; funext m; rw [Pdef, usmul, H.smul, pt_smul]
    · funext m; rw [Pdef, uone, H.one_fixed h2, pt_one]
    · intro z m k; rw [Psq, Psq]
    · intro m k hmk
      obtain ⟨x, hx⟩ := H.onto (unpt (dl m))
      refine ⟨pt x, ?_⟩
      rw [PL, hx, pt_unpt h2, dl_self, dl_ne (Ne.symm hmk)]
      intro h; apply h2; grind
  -- steps 2 and 3: P permutes the points
  have hex := fun m => S.coord h2 (by omega) m
  let p : Fin (n + 1) → Fin (n + 1) := fun m => Classical.choose (hex m)
  have hp : ∀ m z, P z m = z (p m) := fun m => Classical.choose_spec (hex m)
  have inj : ∀ a b, p a = p b → a = b := by
    intro a b hab
    apply Classical.byContradiction; intro hne
    obtain ⟨z, hz⟩ := S.sep a b hne
    exact hz (by rw [hp, hp, hab])
  -- step 4: the permutation keeps E, so it keeps the weighted cycle
  have Einv : ∀ z, E (P z) = E z := by
    intro z; have := Psq z 0; rw [hp, hp] at this; grind
  have Pdl : ∀ a, P (dl (p a)) = dl a := by
    intro a; funext m; rw [hp]
    by_cases h : m = a
    · subst h; rw [dl_self, dl_self]
    · rw [dl_ne h, dl_ne (fun e => h (inj _ _ e))]
  have Binv : ∀ a b, Bil (α := α) (dl (p a)) (dl (p b)) = Bil (dl a) (dl b) := by
    intro a b
    have x1 := Einv (fun i => dl (p a) i + dl (p b) i)
    have x2 := Einv (dl (p a))
    have x3 := Einv (dl (p b))
    rw [S.add, Pdl, Pdl] at x1
    rw [Pdl] at x2 x3
    rw [E_add, E_add] at x1
    grind
  have w1 : (hf * hf : α) ≠ 1 := by intro h; apply h3; grind
  have w0 : (hf * hf : α) ≠ 0 := by intro h; apply h2; grind
  have o0 : (1 : α) ≠ 0 := by intro h; apply h2; grind
  have adj_iff : ∀ a b : Fin (n + 1), a ≠ b →
      (Bil (α := α) (dl a) (dl b) = -1 ↔ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) := by
    intro a b hab
    have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rcases Bil_dl (α := α) hn a b h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] <;>
        constructor <;> intro q <;> first | omega | rfl | (exfalso; grind)
    · rw [Bil_symm]
      rcases Bil_dl (α := α) hn b a h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] <;>
        constructor <;> intro q <;> first | omega | rfl | (exfalso; grind)
  have ends_iff : ∀ a b : Fin (n + 1), a ≠ b →
      (Bil (α := α) (dl a) (dl b) = -(hf * hf) → (a.val = 0 ∨ a.val = n)) := by
    intro a b hab q
    have : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rcases Bil_dl (α := α) hn a b h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] at q <;>
        first | omega | (exfalso; grind)
    · rw [Bil_symm] at q
      rcases Bil_dl (α := α) hn b a h with ⟨h', e⟩ | ⟨h', h'', e⟩ | ⟨h', h'', e⟩ <;> rw [e] at q <;>
        first | omega | (exfalso; grind)
  have R := cycle_rigid p inj
    (by
      intro a b h
      have hab : a ≠ b := by intro e; rw [e] at h; omega
      exact (adj_iff (p a) (p b) (fun e => hab (inj _ _ e))).1
        (by rw [Binv]; exact (adj_iff a b hab).2 (Or.inl h)))
    (by
      have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      apply ends_iff (p 0) (p (Fin.last n)) (fun e => hne (inj _ _ e))
      rw [Binv]
      rcases Bil_dl (α := α) hn 0 (Fin.last n) (by simp; omega) with ⟨h', _⟩ | ⟨_, _, e⟩ | ⟨_, h'', _⟩
      · simp at h'; omega
      · exact e
      · exact absurd ⟨rfl, rfl⟩ h'')
  rcases R with R | R
  · left; intro x; apply pt_inj h2; intro m; rw [← PL, hp, R]
  · right; intro x; apply pt_inj h2; intro m; rw [← PL, hp, R, pt_sigma]


/-! ### The converse, Theorem B, and ranks 2 and 3 written out -/

theorem sigma_sigma (x : A α n) : sigma (sigma x) = x := by
  apply A.ext'
  · rfl
  · intro m; simp only [sigma, Fin.rev_rev]; grind

/-- σ keeps the whole product, not only squares. -/
theorem sigma_mul (x y : A α n) : sigma (mul x y) = mul (sigma x) (sigma y) := by
  apply A.ext'
  · have s := fsum_rev (fun a => x.v a * y.v a)
    have e : (fun a : Fin n => (sigma x).v a * (sigma y).v a) = fun a => x.v a.rev * y.v a.rev := by
      funext a; simp only [sigma]; grind
    simp only [mul]; rw [e, s]; rfl
  · intro m
    have s := fsum_rev (fun a => sg a m.rev * x.v a)
    have e : (fun a : Fin n => sg a m * (sigma x).v a) = fun a => sg (α := α) a.rev m.rev * x.v a.rev := by
      funext a
      have := a.isLt; have := m.isLt
      unfold sg sigma
      rcases Nat.lt_trichotomy a.val m.val with h | h | h
      · have h1 : ¬ (a.rev).val < (m.rev).val := by simp only [Fin.rev]; omega
        have h2 : (m.rev).val < (a.rev).val := by simp only [Fin.rev]; omega
        simp only [h, h1, h2, ite_true, ite_false]; grind
      · have h1 : ¬ (a.rev).val < (m.rev).val := by simp only [Fin.rev]; omega
        have h2 : ¬ (m.rev).val < (a.rev).val := by simp only [Fin.rev]; omega
        have h3 : ¬ a.val < m.val := by omega
        have h4 : ¬ m.val < a.val := by omega
        simp only [h1, h2, h3, h4, ite_false]; grind
      · have h1 : (a.rev).val < (m.rev).val := by simp only [Fin.rev]; omega
        have h2 : ¬ a.val < m.val := by omega
        simp only [h, h1, h2, ite_true, ite_false]; grind
    simp only [mul]; rw [e, s]; simp only [sigma]; grind

theorem sigma_add (x y : A α n) : sigma (add x y) = add (sigma x) (sigma y) :=
  A.ext' rfl (fun m => by simp only [sigma, add]; grind)
theorem sigma_smul (c : α) (x : A α n) : sigma (smul c x) = smul c (sigma x) :=
  A.ext' rfl (fun m => by simp only [sigma, smul]; grind)

/-- The converse of Theorem A: both maps are square-keeping symmetries. -/
theorem symmetries_exist : SquareSym (fun x : A α n => x) ∧ SquareSym (sigma : A α n → A α n) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun y => ⟨y, rfl⟩, fun _ => rfl⟩,
   ⟨sigma_add, sigma_smul, fun y => ⟨sigma y, sigma_sigma y⟩, fun x => sigma_mul x x⟩⟩

/-- The unit e_{a+1}. -/
def u (a : Fin n) : A α n := ⟨0, dl a⟩

/-- The rule e_a e_b = sgn(b − a) e_b (a ≠ b), e_a² = −1, at every rank: `mul` is Doug's product. -/
theorem table (a b : Fin n) : mul (u a : A α n) (u b) =
    if a = b then ⟨-1, fun _ => 0⟩ else smul (sg a b) (u b) := by
  have s : ∀ m, fsum (fun q => sg (α := α) q m * dl a q) = sg a m := by
    intro m; rw [fsum_single _ a (by intro i hi; rw [dl_ne hi]; grind), dl_self]; grind
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl]; apply A.ext'
    · simp only [mul, u]; rw [fsum_single _ a (by intro i hi; rw [dl_ne hi]; grind), dl_self]; grind
    · intro m; simp only [mul, u, s]
      by_cases hm : m = a
      · subst hm; simp only [sg, Nat.lt_irrefl, ite_false]; grind
      · rw [dl_ne hm]; grind
  · rw [ite_eq_right h]; apply A.ext'
    · simp only [mul, u, smul]
      rw [fsum_zero _ (by
        intro i; by_cases hi : i = a
        · subst hi; rw [dl_ne (i := b) h]; grind
        · rw [dl_ne hi]; grind)]
      grind
    · intro m; simp only [mul, u, s, smul]
      by_cases hm : m = b
      · subst hm; grind
      · rw [dl_ne hm]; grind

theorem one_mul (x : A α n) : mul one x = x := by
  apply A.ext'
  · simp only [mul, one]; rw [fsum_zero _ (by intro i; grind)]; grind
  · intro m; simp only [mul, one]; rw [fsum_zero _ (by intro i; grind)]; grind
theorem mul_one (x : A α n) : mul x one = x := by
  apply A.ext'
  · simp only [mul, one]; rw [fsum_zero _ (by intro i; grind)]; grind
  · intro m; simp only [mul, one]; grind

theorem mul_add_left (x y z : A α n) : mul (add x y) z = add (mul x z) (mul y z) := by
  apply A.ext'
  · simp only [mul, add]
    have : (fun a => (x.v a + y.v a) * z.v a) = fun a => x.v a * z.v a + y.v a * z.v a := by funext a; grind
    rw [this, fsum_add]; grind
  · intro m; simp only [mul, add]
    have : (fun a => sg a m * (x.v a + y.v a)) = fun a => sg a m * x.v a + sg a m * y.v a := by funext a; grind
    rw [this, fsum_add]; grind
theorem mul_add_right (x y z : A α n) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply A.ext'
  · simp only [mul, add]
    have : (fun a => x.v a * (y.v a + z.v a)) = fun a => x.v a * y.v a + x.v a * z.v a := by funext a; grind
    rw [this, fsum_add]; grind
  · intro m; simp only [mul, add]; grind
theorem mul_smul_left (c : α) (x y : A α n) : mul (smul c x) y = smul c (mul x y) := by
  apply A.ext'
  · simp only [mul, smul]
    have : (fun a => c * x.v a * y.v a) = fun a => c * (x.v a * y.v a) := by funext a; grind
    rw [this, fsum_mul]; grind
  · intro m; simp only [mul, smul]
    have : (fun a => sg a m * (c * x.v a)) = fun a => c * (sg a m * x.v a) := by funext a; grind
    rw [this, fsum_mul]; grind
theorem mul_smul_right (c : α) (x y : A α n) : mul x (smul c y) = smul c (mul x y) := by
  apply A.ext'
  · simp only [mul, smul]
    have : (fun a => x.v a * (c * y.v a)) = fun a => c * (x.v a * y.v a) := by funext a; grind
    rw [this, fsum_mul]; grind
  · intro m; simp only [mul, smul]; grind

/-- σ is not the identity (n ≥ 1), so there are exactly two symmetries, not one. -/
theorem sigma_ne_id (hn : 1 ≤ n) (h2 : (2 : α) ≠ 0) : ∃ x : A α n, sigma x ≠ x := by
  refine ⟨⟨0, fun _ => 1⟩, ?_⟩
  intro h
  have := congrArg (fun y => A.v y ⟨0, by omega⟩) h
  simp only [sigma] at this; apply h2; grind

/-- **Theorem B, first half.** The automorphisms of Aₙ (n ≥ 2) are the identity and σ. -/
theorem automorphisms (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0) {L : A α n → A α n}
    (hadd : ∀ x y, L (add x y) = add (L x) (L y)) (hsmul : ∀ c x, L (smul c x) = smul c (L x))
    (onto : ∀ y, ∃ x, L x = y) (hmul : ∀ x y, L (mul x y) = mul (L x) (L y)) :
    (∀ x, L x = x) ∨ (∀ x, L x = sigma x) :=
  theoremA hn h2 h3 ⟨hadd, hsmul, onto, fun x => hmul x x⟩

/-- **Theorem B, second half.** Aₙ (n ≥ 2) is not isomorphic to its opposite algebra. -/
theorem not_iso_opposite (hn : 2 ≤ n) (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0) :
    ¬ ∃ L : A α n → A α n, (∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧
      (∀ y, ∃ x, L x = y) ∧ (∀ x y, L (mul x y) = mul (L y) (L x)) := by
  rintro ⟨L, hadd, hsmul, onto, hanti⟩
  have hm : ∀ x y, L (mul x y) = mul (L x) (L y) := by
    rcases theoremA hn h2 h3 ⟨hadd, hsmul, onto, fun x => hanti x x⟩ with h | h
    · intro x y; simp only [h]
    · intro x y; simp only [h]; exact sigma_mul x y
  -- so the algebra would be commutative, but e₁e₂ = e₂ and e₂e₁ = −e₁
  have comm : ∀ x y : A α n, mul x y = mul y x := by
    intro x y
    obtain ⟨a, ha⟩ := onto x; obtain ⟨b, hb⟩ := onto y
    rw [← ha, ← hb, ← hm, hanti]
  have c := comm (u ⟨0, by omega⟩) (u ⟨1, by omega⟩)
  rw [table, table, ite_eq_right (by simp), ite_eq_right (by simp)] at c
  have c' := congrArg (fun y => A.v y ⟨1, by omega⟩) c
  simp only [smul, u, dl_self, sg] at c'
  rw [dl_ne (by simp)] at c'
  simp at c'
  apply h2; grind

/-- **No derivations.** A linear D with D(x²) = D(x)x + xD(x) is zero, at every rank (2 ≠ 0 is enough; no exponential).
Comparing coefficients in 0 = D(e_a²) = D(e_a)e_a + e_aD(e_a) kills every coefficient of D(e_a). -/
theorem no_derivations (h2 : (2 : α) ≠ 0) {D : A α n → A α n}
    (hadd : ∀ x y, D (add x y) = add (D x) (D y)) (hsmul : ∀ c x, D (smul c x) = smul c (D x))
    (hsq : ∀ x, D (mul x x) = add (mul (D x) x) (mul x (D x))) (x : A α n) : D x = ⟨0, fun _ => 0⟩ := by
  have d1 : D one = ⟨0, fun _ => 0⟩ := by
    have h := hsq one
    rw [one_mul, mul_one, one_mul] at h
    apply A.ext'
    · have := congrArg A.r h; simp only [add] at this; grind
    · intro m; have := congrArg (fun y => A.v y m) h; simp only [add] at this; grind
  have du : ∀ a, D (u a) = ⟨0, fun _ => 0⟩ := by
    intro a
    have h := hsq (u a)
    have e : mul (u a : A α n) (u a) = smul (-1) one := by
      rw [table, ite_eq_left rfl]; apply A.ext' <;> simp only [smul, one] <;> grind
    rw [e, hsmul, d1] at h
    have s : ∀ m, fsum (fun q => sg (α := α) q m * dl a q) = sg a m := by
      intro m; rw [fsum_single _ a (by intro i hi; rw [dl_ne hi]; grind), dl_self]; grind
    have hr := congrArg A.r h
    simp only [add, mul, smul, u] at hr
    rw [fsum_single _ a (by intro i hi; rw [dl_ne hi]; grind),
      fsum_single _ a (by intro i hi; rw [dl_ne hi]; grind), dl_self] at hr
    have va : (D (u a)).v a = 0 := by simp only [u]; grind
    have vm : ∀ m, m ≠ a → (D (u a)).v m = 0 := by
      intro m hm
      have := congrArg (fun y => A.v y m) h
      simp only [add, mul, smul, u, s] at this
      rw [dl_ne hm] at this
      have hs : sg (α := α) a m = 1 ∨ sg (α := α) a m = -1 := by
        have : a.val ≠ m.val := fun e => hm (Fin.ext e.symm)
        unfold sg
        rcases Nat.lt_or_gt_of_ne this with k | k
        · left; simp only [k, ite_true]
        · right; have : ¬ a.val < m.val := by omega
          simp only [k, this, ite_true, ite_false]
      simp only [u]
      rcases hs with hs | hs <;> rw [hs] at this <;> grind
    have v0 : ∀ m, (D (u a)).v m = 0 := by
      intro m; by_cases hm : m = a
      · rw [hm]; exact va
      · exact vm m hm
    apply A.ext'
    · have := congrArg (fun y => A.v y a) h
      simp only [add, mul, smul] at this
      rw [fsum_zero _ (by intro i; rw [v0]; grind)] at this
      have va' : (D ⟨0, dl a⟩).v a = 0 := va
      simp only [u, dl_self] at this
      rw [va'] at this
      simp only [u]; grind
    · exact v0
  -- D is linear and kills 1 and every e_a
  have split : x = add (smul x.r one) ⟨0, x.v⟩ := by
    apply A.ext' <;> simp only [add, smul, one] <;> grind
  have aV : ∀ z w : Fin n → α, (⟨0, fun i => z i + w i⟩ : A α n) = add ⟨0, z⟩ ⟨0, w⟩ := by
    intro z w; apply A.ext' <;> simp only [add] <;> grind
  have sV : ∀ c (z : Fin n → α), (⟨0, fun i => c * z i⟩ : A α n) = smul c ⟨0, z⟩ := by
    intro c z; apply A.ext' <;> simp only [smul] <;> grind
  have dv : D ⟨0, x.v⟩ = ⟨0, fun _ => 0⟩ := by
    apply A.ext'
    · exact lin_ext (fun z => (D ⟨0, z⟩).r) (by intro z w; rw [aV, hadd]; rfl) (by intro c z; rw [sV, hsmul]; rfl)
        (fun a => congrArg A.r (du a)) x.v
    · intro m
      exact lin_ext (fun z => (D ⟨0, z⟩).v m) (by intro z w; rw [aV, hadd]; rfl) (by intro c z; rw [sV, hsmul]; rfl)
        (fun a => congrArg (fun y => A.v y m) (du a)) x.v
  rw [split, hadd, hsmul, d1, dv]
  apply A.ext' <;> simp only [add, smul] <;> grind

/-- "Onto" cannot be dropped: the zero map is linear and keeps squares, and is neither 1 nor σ. -/
theorem onto_needed (h2 : (2 : α) ≠ 0) : ∃ L : A α n → A α n,
    (∀ x y, L (add x y) = add (L x) (L y)) ∧ (∀ c x, L (smul c x) = smul c (L x)) ∧
    (∀ x, L (mul x x) = mul (L x) (L x)) ∧ ¬ ((∀ x, L x = x) ∨ (∀ x, L x = sigma x)) := by
  refine ⟨fun _ => ⟨0, fun _ => 0⟩, ?_, ?_, ?_, ?_⟩
  · intro x y; apply A.ext' <;> simp only [add] <;> grind
  · intro c x; apply A.ext' <;> simp only [smul] <;> grind
  · intro x; apply A.ext'
    · simp only [mul]; rw [fsum_zero _ (by intro i; grind)]; grind
    · intro m; simp only [mul]; grind
  · intro h; apply h2
    rcases h with h | h
    · have := congrArg A.r (h one); simp only [one] at this; grind
    · have := congrArg A.r (h one); simp only [one, sigma] at this; grind

/-- Rank 2 written out: L is the identity, or i ↦ −j, j ↦ −i. -/
theorem rank2 (h2 : (2 : α) ≠ 0) (h3 : (3 : α) ≠ 0) {L : A α 2 → A α 2} (H : SquareSym L) :
    (∀ x, L x = x) ∨ (∀ x, (L x).r = x.r ∧ (L x).v 0 = - x.v 1 ∧ (L x).v 1 = - x.v 0) := by
  rcases theoremA (by omega) h2 h3 H with h | h
  · exact Or.inl h
  · right; intro x; rw [h]; exact ⟨rfl, rfl, rfl⟩

end field
end algebra
end AN

