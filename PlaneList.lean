-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The 2ⁿ − 1 planes, in one statement (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after PlaneDial.lean. The title theorem of "The 2ⁿ − 1 complex planes of the ranked multiplication" was proved in parts
(closed ⟺ alternating; different S, different planes; the number of S). Here it is one sentence, at every t ≠ 0 (t = 1 is the paper's product):

  * `planes_exactly`   there is a list of 2ⁿ − 1 sets, no two equal, and a set is on it ⟺ it is a plane span{1, x} (x not a real number)
                       that is closed under the product
  * `planes_at_zero`   control: t ≠ 0 is needed. The plane of e₁ + e₂ is closed at t = 0 and at no other t
-/

namespace AN
section
variable {α : Type} [Lean.Grind.Field α] {n : Nat}

/-- span{1, x}, as a set. -/
def span1 (x : A α n) : A α n → Prop := fun z => ∃ p q, z = pl p q x

/-- V is a two-dimensional subspace that contains 1 and is closed under the product with dial t. -/
def ClosedPlane (t : α) (V : A α n → Prop) : Prop :=
  (∃ x, (∃ m, x.v m ≠ 0) ∧ V = span1 x) ∧ ∀ z w, V z → V w → V (mulT t z w)

theorem span1_self (x : A α n) : span1 x x := ⟨0, 1, A.ext' (by simp only [pl, add, smul, one]; grind) (fun m => by simp only [pl, add, smul, one]; grind)⟩

/-- Moving x along the plane (a real part, a non-zero factor) does not change span{1, x}. -/
theorem span1_pl {r κ : α} (hκ : κ ≠ 0) (x : A α n) : span1 (pl r κ x) = span1 x := by
  funext z; apply propext; constructor
  · rintro ⟨p, q, rfl⟩
    exact ⟨p + q * r, q * κ, A.ext' (by simp only [pl, add, smul, one]; grind) (fun m => by simp only [pl, add, smul, one]; grind)⟩
  · rintro ⟨p, q, rfl⟩
    have i : κ⁻¹ * κ = 1 := by grind
    refine ⟨p - q * κ⁻¹ * r, q * κ⁻¹, A.ext' ?_ (fun m => ?_)⟩
    · simp only [pl, add, smul, one]
      have : q * κ⁻¹ * (r * 1 + κ * x.r) = q * κ⁻¹ * r + q * (κ⁻¹ * κ) * x.r := by grind
      rw [this, i]; grind
    · simp only [pl, add, smul, one]
      have : q * κ⁻¹ * (r * 0 + κ * x.v m) = q * (κ⁻¹ * κ) * x.v m := by grind
      rw [this, i]; grind

/-- u_S has a non-zero coefficient when S is not empty. -/
theorem uE_nonreal {S : Fin n → Bool} (hS : some1 S) : ∃ m, (uE S : A α n).v m ≠ 0 := by
  apply Classical.byContradiction; intro h
  have h0 : ∀ m, (uE S : A α n).v m = 0 := fun m => Classical.byContradiction fun h' => h ⟨m, h'⟩
  have e : pl 0 1 (uE S : A α n) = pl 0 0 (uE S) := A.ext' (by simp only [pl, add, smul, one, uE]; grind) (fun m => by simp only [pl, add, smul, one]; rw [h0 m]; grind)
  have := (pl_inj hS e).2; grind

theorem uE_empty {S : Fin n → Bool} (hS : ¬ some1 S) (m : Fin n) : (uE S : A α n).v m = 0 := by
  have hf : S = fun _ => false := by
    funext i; apply Classical.byContradiction; intro h
    apply hS; unfold some1; rw [List.any_eq_true]
    exact ⟨S i, List.mem_ofFn.2 ⟨i, rfl⟩, by simpa using h⟩
  have key : ∀ (k : Nat) (neg : Bool), (BN.altVec neg (List.ofFn (fun _ : Fin k => false)) : List α) = BN.zeros k := by
    intro k; induction k with
    | zero => intro neg; rfl
    | succ k ih => intro neg; rw [List.ofFn_succ, BN.altVec_false, ih]; rfl
  have h0 : ∀ k i : Nat, ((BN.zeros k : List α)).getD i 0 = 0 := by
    intro k; induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; cases i with
      | zero => rfl
      | succ i => simpa [BN.zeros] using ih i
  subst hf; simp only [uE, BN.uS]; rw [key]; exact h0 n m.val

/-- The non-empty sets of units, as a list. -/
def sets1 (n : Nat) : List (Fin n → Bool) :=
  ((BN.subsets n).filter (fun S => S.any id)).map (fun S i => S.getD i.val false)

theorem length_of_mem_subsets (n : Nat) : ∀ S ∈ BN.subsets n, S.length = n := by
  induction n with
  | zero => intro S h; simp [BN.subsets] at h; simp [h]
  | succ n ih =>
    intro S h; simp only [BN.subsets, List.mem_append, List.mem_map] at h
    rcases h with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩ <;> simp [ih T hT]

theorem ofFn_getD {n : Nat} (S : List Bool) (h : S.length = n) : List.ofFn (fun i : Fin n => S.getD i.val false) = S := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2; simp [List.getElem?_eq_getElem h2]

theorem mem_sets1 (S : Fin n → Bool) : S ∈ sets1 n ↔ some1 S := by
  unfold sets1; simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨T, ⟨hT, ha⟩, rfl⟩
    unfold some1; rw [ofFn_getD T (length_of_mem_subsets n T hT)]; exact ha
  · intro hS
    refine ⟨List.ofFn S, ⟨BN.mem_subsets n _ (by simp), hS⟩, ?_⟩
    funext i; simp

theorem nodup_sets1 (n : Nat) : (sets1 n).Nodup := by
  unfold sets1
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ ((BN.nodup_subsets n).filter _))
  intro S T hS hT hne e
  apply hne
  have hs := length_of_mem_subsets n S (List.mem_filter.1 hS).1
  have ht := length_of_mem_subsets n T (List.mem_filter.1 hT).1
  rw [← ofFn_getD S hs, ← ofFn_getD T ht, e]

/-- **The 2ⁿ − 1 planes.** For t ≠ 0, over any field: there is a list of 2ⁿ − 1 sets, no two equal, and a set is on the list exactly
when it is a plane span{1, x} that is closed under the product. -/
theorem planes_exactly {t : α} (ht : t ≠ 0) :
    ∃ P : List (A α n → Prop), P.length = 2 ^ n - 1 ∧ P.Nodup ∧ ∀ V, V ∈ P ↔ ClosedPlane t V := by
  refine ⟨(sets1 n).map (fun S => span1 (uE S)), ?_, ?_, fun V => ?_⟩
  · rw [List.length_map]; unfold sets1; rw [List.length_map]; exact BN.nonempty_count n
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (nodup_sets1 n))
    intro S T hS hT hne e
    apply hne
    have h1 : span1 (uE T) (uE S : A α n) := by
      have := span1_self (uE S : A α n); rw [e] at this; exact this
    obtain ⟨p, q, h⟩ := h1
    have hq : q ≠ 0 := by
      intro q0; obtain ⟨m, hm⟩ := uE_nonreal (α := α) ((mem_sets1 S).1 hS)
      apply hm; have := congrArg (fun y => A.v y m) h
      simp only [pl, add, smul, one, q0] at this; grind
    have h' : pl 0 1 (uE S : A α n) = pl p q (uE T) := by
      rw [← h]; exact A.ext' (by simp only [pl, add, smul, one]; grind) (fun m => by simp only [pl, add, smul, one]; grind)
    exact plane_unique (by grind) hq h'
  · rw [List.mem_map]
    constructor
    · rintro ⟨S, hS, rfl⟩
      refine ⟨⟨uE S, uE_nonreal ((mem_sets1 S).1 hS), rfl⟩, ?_⟩
      rintro z w ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
      exact closed_mul (t := t) ⟨_, _, uE_sqT t S⟩ p q p' q'
    · rintro ⟨⟨x, ⟨m, hm⟩, rfl⟩, hc⟩
      obtain ⟨p, q, e⟩ := hc x x (span1_self x) (span1_self x)
      obtain ⟨κ, S, hx⟩ := (plane_iffT ht x).1 ⟨p, q, e⟩
      have hv := congrArg (fun y => A.v y m) hx
      simp only [pl, add, smul, one] at hv
      have hκ : κ ≠ 0 := by intro k; rw [k] at hv; grind
      have hS : some1 S := Classical.byContradiction fun h => by have := uE_empty (α := α) h m; grind
      exact ⟨S, (mem_sets1 S).2 hS, by rw [hx, span1_pl hκ]⟩

/-- **Control:** t ≠ 0 is needed. At rank 2 the plane of e₁ + e₂ is closed at t = 0 and at no other t (2 ≠ 0). -/
theorem planes_at_zero (h2 : (2 : α) ≠ 0) :
    ClosedPlane 0 (span1 (⟨0, fun _ => 1⟩ : A α 2)) ∧ ∀ t : α, t ≠ 0 → ¬ ClosedPlane t (span1 (⟨0, fun _ => 1⟩ : A α 2)) := by
  constructor
  · refine ⟨⟨_, ⟨0, by simp; grind⟩, rfl⟩, ?_⟩
    rintro z w ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact closed_mul (closed_zero _) p q p' q'
  · rintro t ht ⟨_, hc⟩
    obtain ⟨p, q, e⟩ := hc _ _ (span1_self _) (span1_self _)
    exact (t_ne_zero_needed h2).2 (by
      obtain ⟨κ, S, h⟩ := (plane_iffT ht _).1 ⟨p, q, e⟩
      exact ⟨κ, S, h⟩)
end
end AN
