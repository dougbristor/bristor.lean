-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t on every sign rule: which rules, which maps (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after Dial.lean. There a map that keeps squares has all real parts Re L(e_a) = 0, or p t² = 4 for the number p of real parts that are 0. This file says what the second case looks like.

  * `Shape`       one description for every p, in the normal form (after flips e_a ↦ −e_a, scaled by t); `Nf.shape`: every such map has it
  * `dial_shape`  the same for the maps themselves, at any t ≠ 0, with the flips ε, δ and the renumbering π written out

For p ≥ 2 the units K with real part 0 have + towards everything and the others are antisymmetric: K_p + M. For p = 1 (t = ±2) the one unit of K may stand between two antisymmetric rules, which
meet each other with + both ways. In both, π turns the rule on the others round: s'_{π(y)π(z)} = s_zy.
That EVERY rule of this shape has such a map: DialBack.lean.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- An image of the inverse with q'_d ≠ 0 has one entry among the units with q ≠ 0, and it is −1. -/
theorem Nf.many_image (f : Nf k s s' q N q' X) {a a' b : Fin n} (e : a ≠ a') (h : q a = 0) (h' : q a' = 0) (hb : q b ≠ 0) {d : Fin n} (hd : q' d ≠ 0) :
    ∃ c, q c ≠ 0 ∧ X c d = -1 ∧ ∀ x, q x ≠ 0 → x ≠ c → X x d = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have kp := f.kp
  have kn : k ≠ 0 := by intro j; rw [j] at kp; grind
  have pk := f.many_zeros e h h' hb
  obtain ⟨_, _, col⟩ := f.many_facts e h h' hb
  obtain ⟨qk, neg, _, len, h1⟩ := col d hd
  rw [pk] at len h1
  have T : fsum (fun c => X c d) = -(k + 1) := by
    have : k * (fsum (fun c => X c d) + (k + 1)) = 0 := by grind
    have := (nzd _ _ this).resolve_left kn; grind
  have eq := f.m.h'.eqn f.g d; rw [T, qk] at eq
  have r : nz (fun a => X a d) = k + 1 := by
    have : k * (nz (fun a => X a d) - (k + 1)) = 0 := by grind
    have := (nzd _ _ this).resolve_left kn; grind
  -- entries on the units with q ≠ 0: one of them
  let u : Fin n → α := fun c => (1 - ind (q c)) * X c d
  have uz : ∀ c, q c = 0 → u c = 0 := fun c hc => by show (1 - ind (q c)) * X c d = 0; rw [ind_z hc]; grind
  have un : ∀ c, q c ≠ 0 → u c = X c d := fun c hc => by show (1 - ind (q c)) * X c d = X c d; rw [ind_n hc]; grind
  have m1 : (1 : α) ≠ 0 := by grind
  have su : fsum u = -1 := by
    have : (fun c => X c d) = fun c => u c + (-1) * ind (q c) := by
      funext c; by_cases hc : q c = 0
      · rw [uz c hc, neg c hc, ind_z hc]; grind
      · rw [un c hc, ind_n hc]; grind
    rw [this, fsum_add, fsum_mul, pk] at T; grind
  have nu : nz u = 1 := by
    have : (fun c => 1 - ind (X c d)) = fun c => (1 - ind (u c)) + ind (q c) := by
      funext c; by_cases hc : q c = 0
      · rw [uz c hc, neg c hc, ind_z hc, ind_z rfl, ind_n (by grind)]; grind
      · rw [un c hc, ind_n hc]; grind
    have r' : fsum (fun c => 1 - ind (X c d)) = k + 1 := r
    rw [this, fsum_add, pk] at r'; show fsum (fun c => 1 - ind (u c)) = 1; grind
  obtain ⟨c, hc⟩ := fsum_ne u (by rw [su]; grind)
  have qc : q c ≠ 0 := fun j => hc (uz c j)
  have rest : ∀ x, x ≠ c → u x = 0 := by
    intro x hx
    have a1 : nz u = (1 - ind (u c)) + fsum (fun k => if k = c then 0 else 1 - ind (u k)) := fsum_split _ c
    rw [nu, ind_n hc] at a1
    have z := fsum_nn_zero (fun k => if k = c then 0 else 1 - ind (u k)) (fun i => by
      by_cases w : i = c
      · simp [w]
      · rw [ite_eq_right w]; rcases ind01 (u i) with j | j <;> rw [j] <;> grind) (by grind) x
    simp only [ite_eq_right hx] at z
    exact Classical.byContradiction (fun k => by rw [ind_n k] at z; grind)
  refine ⟨c, qc, ?_, fun x hx xc => by rw [← un x hx]; exact rest x xc⟩
  rw [← un c qc, ← su]; exact (fsum_single u c rest).symm

/-- **The family, in the normal form.** Two or more units with q = 0 and another unit: a renumbering π sends each zero to one unit; every other image is k (that is 2/t) minus the images of the
zeros minus one more unit f_π(b); and between the other units π turns the rule round. -/
theorem Nf.family (f : Nf k s s' q N q' X) {a a' b : Fin n} (e : a ≠ a') (h : q a = 0) (h' : q a' = 0) (hb : q b ≠ 0) :
    ∃ π : Fin n → Fin n, (∀ x y, π x = π y → x = y) ∧
      (∀ x, q x = 0 → q' (π x) = 0 ∧ N (π x) x = 1 ∧ ∀ d, d ≠ π x → N d x = 0) ∧
      (∀ x, q x ≠ 0 → q x = k ∧ q' (π x) ≠ 0 ∧ N (π x) x = -1 ∧ (∀ d, q' d = 0 → N d x = -1) ∧ ∀ d, q' d ≠ 0 → d ≠ π x → N d x = 0) ∧
      (∀ x y, x ≠ y → q x ≠ 0 → q y ≠ 0 → s' (π x) (π y) = -(s x y)) ∧ ∀ d, q' d = 0 → ∃ x, q x = 0 ∧ π x = d := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have g := f.symm
  -- the other side has two zeros and another unit too
  have xne : ∀ {x : Fin n} {d : Fin n}, N d x * N d x = 1 → (∀ e, e ≠ d → N e x = 0) → X x d ≠ 0 := by
    intro x d u v j; have i := f.m.i x x; rw [fsum_single _ d (fun e he => by rw [v e he]; grind), j] at i; simp at i; grind
  obtain ⟨d₁, u1, v1, w1, z1⟩ := f.zcol h
  obtain ⟨d₂, u2, v2, w2, z2⟩ := f.zcol h'
  have dd : d₁ ≠ d₂ := fun j => xne u1 v1 (by rw [j]; exact w2 a e)
  obtain ⟨d₃, z3⟩ := f.m.ex hb
  have pk' := g.many_zeros dd z1 z2 z3
  obtain ⟨sg', _, col'⟩ := g.many_facts dd z1 z2 z3
  obtain ⟨sg, _, _⟩ := f.many_facts e h h' hb
  have im : ∀ x, q x ≠ 0 → ∃ c, q' c ≠ 0 ∧ N c x = -1 ∧ ∀ d, q' d ≠ 0 → d ≠ c → N d x = 0 := fun x hx => g.many_image dd z1 z2 z3 hx
  have ch : ∀ x, ∃ d, (q x = 0 → N d x * N d x = 1 ∧ (∀ e, e ≠ d → N e x = 0) ∧ q' d = 0) ∧ (q x ≠ 0 → q' d ≠ 0 ∧ N d x = -1 ∧ ∀ e, q' e ≠ 0 → e ≠ d → N e x = 0) := by
    intro x; by_cases hx : q x = 0
    · obtain ⟨d, u, v, _, z⟩ := f.zcol hx; exact ⟨d, fun _ => ⟨u, v, z⟩, fun j => absurd hx j⟩
    · obtain ⟨d, u, v, w⟩ := im x hx; exact ⟨d, fun j => absurd j hx, fun _ => ⟨u, v, w⟩⟩
  let π : Fin n → Fin n := fun x => Classical.choose (ch x)
  have hz : ∀ x, q x = 0 → N (π x) x * N (π x) x = 1 ∧ (∀ e, e ≠ π x → N e x = 0) ∧ q' (π x) = 0 := fun x => (Classical.choose_spec (ch x)).1
  have hn : ∀ x, q x ≠ 0 → q' (π x) ≠ 0 ∧ N (π x) x = -1 ∧ ∀ e, q' e ≠ 0 → e ≠ π x → N e x = 0 := fun x => (Classical.choose_spec (ch x)).2
  have on0 : ∀ x, q x ≠ 0 → ∀ d, q' d = 0 → N d x = -1 := fun x hx d hd => (col' x hx).2.1 d hd
  have inj : ∀ x y, π x = π y → x = y := by
    intro x y j; apply Classical.byContradiction; intro ne
    by_cases hx : q x = 0
    · by_cases hy : q y = 0
      · obtain ⟨d, u, v, w, _⟩ := f.zcol hy
        have dy : d = π y := Classical.byContradiction (fun k => by have := (hz y hy).1; rw [v _ (Ne.symm k)] at this; grind)
        have := xne (hz x hx).1 (hz x hx).2.1
        rw [j, ← dy] at this; exact this (w x ne)
      · exact (hn y hy).1 (by rw [← j]; exact (hz x hx).2.2)
    · by_cases hy : q y = 0
      · exact (hn x hx).1 (by rw [j]; exact (hz y hy).2.2)
      · -- two equal columns
        have eq : ∀ d, N d x = N d y := by
          intro d; by_cases hd : q' d = 0
          · rw [on0 x hx d hd, on0 y hy d hd]
          · by_cases hp : d = π x
            · rw [hp, (hn x hx).2.1, j, (hn y hy).2.1]
            · rw [(hn x hx).2.2 d hd hp, (hn y hy).2.2 d hd (by rw [← j]; exact hp)]
        have i1 := f.m.i x x; have i2 := f.m.i y x
        rw [show (fun d => N d x * X x d) = fun d => N d y * X x d from funext (fun d => by rw [eq d]), i2, ite_eq_right ne] at i1
        simp at i1; grind
  refine ⟨π, inj, fun x hx => ⟨(hz x hx).2.2, ?_, (hz x hx).2.1⟩, fun x hx => ⟨(f.zk h hx).1, (hn x hx).1, (hn x hx).2.1, on0 x hx, (hn x hx).2.2⟩, ?_, ?_⟩
  · -- the sign of a zero: on its row b has −1, and the signs are (+,+)
    have xb : x ≠ b := fun j => hb (by rw [← j]; exact hx)
    have nb := on0 b hb (π x) (hz x hx).2.2
    have r := f.m.h.row (π x) x b xb (ne_of_sq (hz x hx).1) (by rw [nb]; grind)
    rw [(sg x hx b (Ne.symm xb)).1, (sg x hx b (Ne.symm xb)).2, nb] at r; grind
  · intro x y ne hx hy
    have pxy : π x ≠ π y := fun j => ne (inj x y j)
    have o := f.m.h.out (π y) x y ((hn x hx).2.2 (π y) (hn y hy).1 (Ne.symm pxy)) (by rw [(hn y hy).2.1]; grind)
    have : (fun c => if c = π y then 0 else s' c (π y) * N c x) = fun c => (-1) * ind (q' c) + (if c = π x then -(s' (π x) (π y)) else 0) := by
      funext c; by_cases c1 : c = π y
      · rw [ite_eq_left c1, c1, ind_n (hn y hy).1, ite_eq_right (Ne.symm pxy)]; grind
      · rw [ite_eq_right c1]; by_cases c2 : q' c = 0
        · rw [(sg' c c2 (π y) (Ne.symm c1)).1, on0 x hx c c2, ind_z c2, ite_eq_right (fun j => (hn x hx).1 (by rw [← j]; exact c2))]; grind
        · by_cases c3 : c = π x
          · rw [ite_eq_left c3, c3, (hn x hx).2.1, ind_n (hn x hx).1]; grind
          · rw [ite_eq_right c3, (hn x hx).2.2 c c2 c3, ind_n c2]; grind
    rw [this, fsum_add, fsum_mul, pk', fsum_single _ (π x) (fun c hc => ite_eq_right hc), (f.zk h hx).1] at o; simp only [ite_true] at o
    grind
  · intro d hd
    obtain ⟨x, u, v, w, zx⟩ := g.zcol hd
    refine ⟨x, zx, Classical.byContradiction (fun j => ?_)⟩
    -- f_d comes back from x alone, and x goes to π x alone
    have i := f.m.i' d d; rw [fsum_single _ x (fun c hc => by rw [v c hc]; grind), (hz x zx).2.1 d (Ne.symm j)] at i; simp at i; grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- What a map with a real part 0 and one that is not 0 looks like, in the normal form. K = {q = 0}. The two cases, |K| = 1 and |K| ≥ 2, have one description. -/
structure Shape (k : α) (s s' : Fin n → Fin n → α) (q : Fin n → α) (N : Fin n → Fin n → α) (q' : Fin n → α) (π : Fin n → Fin n) : Prop where
  inj : ∀ x y, π x = π y → x = y
  /-- everything has + towards a unit of K -/
  back : ∀ x y, q x = 0 → y ≠ x → s y x = 1
  /-- two others: antisymmetric if x in K sees them on one side, (+,+) if on two -/
  rest : ∀ x y z, q x = 0 → q y ≠ 0 → q z ≠ 0 → y ≠ z → s y z + s z y = 1 - s x y * s x z
  k0 : ∀ x, q x = 0 → q' (π x) = 0 ∧ N (π x) x * N (π x) x = 1 ∧ ∀ d, d ≠ π x → N d x = 0
  k1 : ∀ y, q y ≠ 0 → q y = k ∧ q' (π y) ≠ 0 ∧ N (π y) y = -1 ∧ (∀ x, q x = 0 → N (π x) y = -(s x y * N (π x) x)) ∧ ∀ d, q' d ≠ 0 → d ≠ π y → N d y = 0
  onto : ∀ d, q' d = 0 → ∃ x, q x = 0 ∧ π x = d
  /-- between the others π turns the rule round -/
  turn : ∀ y z, q y ≠ 0 → q z ≠ 0 → y ≠ z → s' (π y) (π z) = s z y

/-- |K| ≥ 2. -/
theorem Nf.shape_many (f : Nf k s s' q N q' X) {a a' b : Fin n} (e : a ≠ a') (h : q a = 0) (h' : q a' = 0) (hb : q b ≠ 0) : ∃ π, Shape k s s' q N q' π := by
  obtain ⟨sg, an, _⟩ := f.many_facts e h h' hb
  obtain ⟨π, inj, z, o, rv, on⟩ := f.family e h h' hb
  have nx : ∀ x y, q x = 0 → q y ≠ 0 → y ≠ x := fun x y hx hy j => hy (by rw [j]; exact hx)
  refine ⟨π, inj, fun x y hx ne => (sg x hx y ne).2, fun x y w hx hy hw ne => ?_, fun x hx => ⟨(z x hx).1, by rw [(z x hx).2.1]; grind, (z x hx).2.2⟩,
    fun y hy => ⟨(o y hy).1, (o y hy).2.1, (o y hy).2.2.1, fun x hx => ?_, (o y hy).2.2.2.2⟩, on, fun y w hy hw ne => ?_⟩
  · rw [an y w ne hy hw, (sg x hx y (nx x y hx hy)).1, (sg x hx w (nx x w hx hw)).1]; grind
  · rw [(o y hy).2.2.2.1 _ (z x hx).1, (sg x hx y (nx x y hx hy)).1, (z x hx).2.1]; grind
  · rw [rv y w ne hy hw]; have := an y w ne hy hw; grind

/-- |K| = 1: k = 1, that is t = ±2. -/
theorem Nf.shape_one (f : Nf k s s' q N q' X) {a b : Fin n} (h : q a = 0) (only : ∀ c, c ≠ a → q c ≠ 0) (hb : q b ≠ 0) : ∃ π, Shape k s s' q N q' π := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have k1 := f.one_zero h only hb
  have ka : ∀ x, q x = 0 → x = a := fun x hx => Classical.byContradiction (fun j => only x j hx)
  have na : ∀ y, q y ≠ 0 → y ≠ a := fun y hy j => hy (by rw [j]; exact h)
  have sba : ∀ c, c ≠ a → s c a = 1 := fun c hc => (f.zk h (only c hc)).2.1
  obtain ⟨d₀, u, v, w, z0⟩ := f.zcol h
  have un := ne_of_sq u
  -- the other side has one zero too: d₀
  have only' : ∀ d, d ≠ d₀ → q' d ≠ 0 := by
    intro d hd j; obtain ⟨x, u', v', w', zx⟩ := f.symm.zcol j
    have xa := ka x zx
    have i := f.m.i' d d; rw [fsum_single _ x (fun c hc => by rw [v' c hc]; grind), xa, v d hd] at i; simp at i; grind
  have s'd : ∀ d, d ≠ d₀ → s' d d₀ = 1 := fun d hd => (f.symm.zk z0 (only' d hd)).2.1
  -- row d₀ holds every unit
  have full : ∀ c, N d₀ c ≠ 0 := by
    intro c; by_cases hc : c = a
    · rw [hc]; exact un
    · obtain ⟨_, _, d, na, nc⟩ := f.zk h (only c hc)
      have : d = d₀ := Classical.byContradiction (fun j => na (v d j))
      rwa [← this]
  have top : ∀ y, y ≠ a → N d₀ y = -(s a y * N d₀ a) := by
    intro y hy; have r := f.m.h.row d₀ a y (Ne.symm hy) un (full y); have g := f.m.h.sg a y (Ne.symm hy); rw [sba y hy] at r
    have : s a y * (s a y * N d₀ y) = -(s a y * N d₀ a) := by rw [r]; grind
    have : (s a y * s a y) * N d₀ y = -(s a y * N d₀ a) := by grind
    rw [g] at this; grind
  have q1 : ∀ y, y ≠ a → q y = 1 := fun y hy => by rw [(f.zk h (only y hy)).1, k1]
  -- signs: the row d₀ is balanced
  have rest : ∀ y z, y ≠ a → z ≠ a → y ≠ z → s y z + s z y = 1 - s a y * s a z := by
    intro y z hy hz ne
    have t := f.m.h.tri (Ne.symm hy) (Ne.symm hz) ne (full a) (full y) (full z)
    rw [sba y hy, sba z hz] at t; have := f.g y z ne; grind
  -- the split of the other rule gives t² = −2t for every image, so each has two entries
  have full' : ∀ d, X a d ≠ 0 := by
    intro d; by_cases hd : d = d₀
    · rw [hd]; intro j; have i := f.m.i a a; rw [fsum_single _ d₀ (fun e he => by rw [v e he]; grind), j] at i; simp at i; grind
    · obtain ⟨_, _, x, n1, n2⟩ := f.symm.zk z0 (only' d hd)
      have : x = a := Classical.byContradiction (fun j => n1 (w x j))
      rwa [← this]
  let ε : Fin n → α := fun d => if d = d₀ then 1 else -(s' d₀ d)
  have he : ∀ d, ε d * ε d = 1 := by
    intro d; show (if d = d₀ then 1 else -(s' d₀ d)) * (if d = d₀ then 1 else -(s' d₀ d)) = 1; by_cases hd : d = d₀
    · simp [hd]; try grind
    · rw [ite_eq_right hd]; have := f.m.h'.sg d₀ d (Ne.symm hd); grind
  have hs : ∀ d e, d ≠ e → s' d e + s' e d = 1 - ε d * ε e := by
    intro d e ne; show _ = 1 - (if d = d₀ then 1 else -(s' d₀ d)) * (if e = d₀ then 1 else -(s' d₀ e))
    by_cases hd : d = d₀
    · have h2 : e ≠ d₀ := fun j => ne (by rw [hd, j])
      rw [ite_eq_left hd, ite_eq_right h2, hd, s'd e h2]; grind
    · by_cases h2 : e = d₀
      · rw [ite_eq_right hd, ite_eq_left h2, h2, s'd d hd]; grind
      · rw [ite_eq_right hd, ite_eq_right h2]
        have t := f.m.h'.tri (Ne.symm hd) (Ne.symm h2) ne (full' d₀) (full' d) (full' e)
        rw [s'd d hd, s'd e h2] at t; have := f.g' d e ne; grind
  have im : ∀ y, y ≠ a → ∃ d, d ≠ d₀ ∧ N d y = -1 ∧ (∀ e, e ≠ d₀ → e ≠ d → N e y = 0) ∧ s' d₀ d = s a y * N d₀ a := by
    intro y hy
    have sp := (f.m.symm.split he hs (only y hy)).2
    have eq := f.m.h.eqn f.g' y; rw [q1 y hy, k1] at eq; rw [q1 y hy] at sp
    have r2 : nz (fun d => N d y) = 2 := by grind
    obtain ⟨c, d, cd, nc, nd, zr⟩ := two_entries r2
    have go : ∀ d, d ≠ d₀ → N d y ≠ 0 → (∀ e, e ≠ d₀ → e ≠ d → N e y = 0) → N d y = -1 ∧ s' d₀ d = s a y * N d₀ a := by
      intro d hd nd zr
      have p0 := f.m.h.pull d₀ y (full y); have pd := f.m.h.pull d y nd
      rw [fsum_single _ d (fun e he => by
        by_cases j : e = d₀
        · rw [ite_eq_left j]
        · rw [ite_eq_right j, zr e j he]; grind), ite_eq_right hd, s'd d hd, q1 y hy] at p0
      rw [fsum_single _ d₀ (fun e he => by
        by_cases j : e = d
        · rw [ite_eq_left j]
        · rw [ite_eq_right j, zr e he j]; grind), ite_eq_right (Ne.symm hd), top y hy, q1 y hy] at pd
      refine ⟨by grind, ?_⟩
      have g := f.m.h.sg a y (Ne.symm hy)
      have m : (s a y * N d₀ a) * (s a y * N d₀ a) = 1 := by
        have : (s a y * N d₀ a) * (s a y * N d₀ a) = (s a y * s a y) * (N d₀ a * N d₀ a) := by grind
        rw [this, g, u]; grind
      have : s' d₀ d * (s a y * N d₀ a) = 1 := by grind
      have : s' d₀ d * ((s a y * N d₀ a) * (s a y * N d₀ a)) = s a y * N d₀ a := by
        have e : s' d₀ d * ((s a y * N d₀ a) * (s a y * N d₀ a)) = (s' d₀ d * (s a y * N d₀ a)) * (s a y * N d₀ a) := by grind
        rw [e, this]; grind
      rw [m] at this; grind
    by_cases hc : c = d₀
    · have hd : d ≠ d₀ := fun j => cd (by rw [hc, j])
      have zr' : ∀ e, e ≠ d₀ → e ≠ d → N e y = 0 := fun e e1 e2 => zr e (by rw [hc]; exact e1) e2
      exact ⟨d, hd, (go d hd nd zr').1, zr', (go d hd nd zr').2⟩
    · have hd : d = d₀ := Classical.byContradiction (fun j => full y (zr d₀ (Ne.symm hc) (Ne.symm j)))
      have zr' : ∀ e, e ≠ d₀ → e ≠ c → N e y = 0 := fun e e1 e2 => zr e e2 (by rw [hd]; exact e1)
      exact ⟨c, hc, (go c hc nc zr').1, zr', (go c hc nc zr').2⟩
  have ch : ∀ y, ∃ d, (y = a → d = d₀) ∧ (y ≠ a → d ≠ d₀ ∧ N d y = -1 ∧ (∀ e, e ≠ d₀ → e ≠ d → N e y = 0) ∧ s' d₀ d = s a y * N d₀ a) := by
    intro y; by_cases hy : y = a
    · exact ⟨d₀, fun _ => rfl, fun j => absurd hy j⟩
    · obtain ⟨d, h⟩ := im y hy; exact ⟨d, fun j => absurd j hy, fun _ => h⟩
  let π : Fin n → Fin n := fun y => Classical.choose (ch y)
  have pa : π a = d₀ := (Classical.choose_spec (ch a)).1 rfl
  have pn : ∀ y, y ≠ a → π y ≠ d₀ ∧ N (π y) y = -1 ∧ (∀ e, e ≠ d₀ → e ≠ π y → N e y = 0) ∧ s' d₀ (π y) = s a y * N d₀ a := fun y => (Classical.choose_spec (ch y)).2
  have saa : ∀ y, y ≠ a → s a y * s a y = 1 := fun y hy => f.m.h.sg a y (Ne.symm hy)
  have inj : ∀ x y, π x = π y → x = y := by
    intro x y j; apply Classical.byContradiction; intro ne
    by_cases hx : x = a
    · exact (pn y (fun k => ne (by rw [hx, k]))).1 (by rw [← j, hx]; exact pa)
    · by_cases hy : y = a
      · exact (pn x hx).1 (by rw [j, hy]; exact pa)
      · -- the same d: then s'_{d₀ d} makes a see x and y alike, and the columns are equal
        have p1 := (pn x hx).2.2.2; have p2 := (pn y hy).2.2.2; rw [j, p2] at p1
        have sxy : s a x = s a y := by
          have : N d₀ a * (s a x - s a y) = 0 := by grind
          have := (nzd _ _ this).resolve_left un; grind
        have eq : ∀ d, N d x = N d y := by
          intro d; by_cases hd : d = d₀
          · rw [hd, top x hx, top y hy, sxy]
          · by_cases hp : d = π x
            · rw [hp, (pn x hx).2.1, j, (pn y hy).2.1]
            · rw [(pn x hx).2.2.1 d hd hp, (pn y hy).2.2.1 d hd (by rw [← j]; exact hp)]
        have i1 := f.m.i x x; have i2 := f.m.i y x
        rw [show (fun d => N d x * X x d) = fun d => N d y * X x d from funext (fun d => by rw [eq d]), i2, ite_eq_right ne] at i1
        simp at i1; grind
  refine ⟨π, inj, fun x y hx ne => ?_, fun x y w hx hy hw ne => ?_, fun x hx => ?_, fun y hy => ⟨?_, ?_, ?_, fun x hx => ?_, fun d hd ne => ?_⟩, fun d hd => ?_, fun y w hy hw ne => ?_⟩
  · have xa := ka x hx; rw [xa] at ne ⊢; exact sba y ne
  · rw [ka x hx]; exact rest y w (na y hy) (na w hw) ne
  · rw [ka x hx, pa]; exact ⟨z0, u, v⟩
  · rw [q1 y (na y hy), k1]
  · exact only' _ (pn y (na y hy)).1
  · exact (pn y (na y hy)).2.1
  · rw [ka x hx, pa]; exact top y (na y hy)
  · exact (pn y (na y hy)).2.2.1 d (fun j => hd (by rw [j]; exact z0)) ne
  · exact ⟨a, h, by rw [pa]; exact Classical.byContradiction (fun j => only' d (Ne.symm j) hd)⟩
  · have ya := na y hy; have wa := na w hw
    have pp : π y ≠ π w := fun j => ne (inj y w j)
    have o := f.m.h.out (π w) y w ((pn y ya).2.2.1 (π w) (pn w wa).1 (Ne.symm pp)) (by rw [(pn w wa).2.1]; grind)
    rw [fsum_two (c := d₀) (d := π y) (Ne.symm (pn y ya).1) (fun i i1 i2 => by
      by_cases j : i = π w
      · rw [ite_eq_left j]
      · rw [ite_eq_right j, (pn y ya).2.2.1 i i1 i2]; grind), ite_eq_right (Ne.symm (pn w wa).1), ite_eq_right pp, (pn y ya).2.1, (pn w wa).2.2.2, top y ya, q1 y ya] at o
    have r := rest y w ya wa ne
    have : s a w * N d₀ a * -(s a y * N d₀ a) = -(s a y * s a w * (N d₀ a * N d₀ a)) := by grind
    rw [this, u] at o; grind

/-- **Every step of the dial, one shape.** -/
theorem Nf.shape (f : Nf k s s' q N q' X) {a b : Fin n} (h : q a = 0) (hb : q b ≠ 0) : ∃ π, Shape k s s' q N q' π := by
  by_cases y : ∃ a', a ≠ a' ∧ q a' = 0
  · obtain ⟨a', e, h'⟩ := y; exact f.shape_many e h h' hb
  · exact f.shape_one h (fun c hc w => y ⟨c, Ne.symm hc, w⟩) hb
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {t : α} {L : A α n → A α n}

/-- **Which rules, which maps, at every dial.** Let L keep squares between two rules with signs ±t, let some Re L(e_a) be 0 (the set K of such units) and some other one not. Then there are signs ε, δ
(flips e_a ↦ ε_a e_a and f_d ↦ δ_d f_d) and a renumbering π such that, for x in K and y, z not in K, with s and s' the rules AFTER the flips (ε_a s_ab and δ_d s'_de):
  * everything has +t towards x, and s_yz + s_zy = t(1 − s_xy s_xz/t²): two others are antisymmetric if x sees them on one side, and (+,+) if x stands between them
  * two units of K have +t both ways, and if K has two units or more, x has +t towards everything
  * L sends e_x to one unit, up to its sign, and the flipped ε_y e_y to 2/t minus the images of K, each with the sign the unflipped x has towards y, minus one more flipped unit δ_π(y) f_π(y)
  * between the others the rule is turned round: s'_{π(y)π(z)} = s_zy. -/
theorem dial_shape (ht : t ≠ 0) (hs : ∀ a b, a ≠ b → s a b * s a b = t * t) (hs' : ∀ a b, a ≠ b → s' a b * s' a b = t * t) (H : SqMap s s' L)
    {a b : Fin n} (ha : (L (eU a)).r = 0) (hb : (L (eU b)).r ≠ 0) :
    ∃ (ε δ : Fin n → α) (π : Fin n → Fin n), (∀ x, ε x * ε x = 1) ∧ (∀ d, δ d * δ d = 1) ∧ (∀ x y, π x = π y → x = y) ∧
      (∀ x y, (L (eU x)).r = 0 → y ≠ x → ε y * s y x = t) ∧
      (∀ x x' y, (L (eU x)).r = 0 → (L (eU x')).r = 0 → x ≠ x' → y ≠ x → ε x * s x y = t) ∧
      (∀ x y z, (L (eU x)).r = 0 → (L (eU y)).r ≠ 0 → (L (eU z)).r ≠ 0 → y ≠ z → t * (ε y * s y z + ε z * s z y) = t * t - s x y * s x z) ∧
      (∀ x, (L (eU x)).r = 0 → ∃ ν : α, ν * ν = 1 ∧ L (eU x) = AN.smul ν (eU (π x))) ∧
      (∀ y, (L (eU y)).r ≠ 0 → L (eU y) = AN.smul (ε y) (add (AN.smul (2 * t⁻¹) one)
        (AN.smul (-1) (add ⟨0, fun m => fsum (fun x => ind (L (eU x)).r * (s x y * t⁻¹ * (L (eU x)).v m))⟩ (AN.smul (δ (π y)) (eU (π y))))))) ∧
      (∀ y z, (L (eU y)).r ≠ 0 → (L (eU z)).r ≠ 0 → y ≠ z → δ (π y) * s' (π y) (π z) = ε z * s z y) := by
  have h2 := two_ne (α := α)
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨M, K, ml, lm⟩ := H.inverse h2
  have ti : t * t⁻¹ = 1 := by grind
  have tn : t⁻¹ ≠ 0 := by intro j; rw [j] at ti; grind
  have two_i : 2 * t⁻¹ ≠ 0 := fun j => tn ((nzd _ _ j).resolve_left h2)
  have m : Dat (4 * (t⁻¹ * t⁻¹)) (fun a b => s a b * t⁻¹) (fun a b => s' a b * t⁻¹) (fun a => 2 * t⁻¹ * (L (eU a)).r) (fun d a => (L (eU a)).v d) (fun d => 2 * t⁻¹ * (M (eU d)).r) (fun a d => (M (eU d)).v a) :=
    ⟨H.side K ml lm ht hs, K.side H lm ml ht hs',
      fun a c => by have := congrArg (fun z => A.v z c) (ml (eU a)); rw [expand K.add K.smul (K.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this,
      fun d e => by have := congrArg (fun z => A.v z e) (lm (eU d)); rw [expand H.add H.smul (H.map_one h2)] at this; simp only [eU, dlS] at this ⊢; exact this⟩
  have kp : 0 < 4 * (t⁻¹ * t⁻¹) := by have := sq_pos tn; grind
  have qb : 2 * t⁻¹ * (L (eU b)).r ≠ 0 := fun j => hb ((nzd _ _ j).resolve_left two_i)
  obtain ⟨d, hd⟩ := m.ex (b := b) qb
  obtain ⟨ε, e1, e2, e3, e4⟩ := m.h.flips kp (b := b) qb
  obtain ⟨δ, d1, d2, d3, d4⟩ := m.h'.flips kp hd
  have f : Nf _ _ _ _ _ _ _ := ⟨m.flip e1 d1, kp, e2, d2, e3, d3, e4, d4⟩
  have en : ∀ x, ε x ≠ 0 := fun x => ne_of_sq (e1 x)
  have dn : ∀ x, δ x ≠ 0 := fun x => ne_of_sq (d1 x)
  have q0 : ∀ x, (L (eU x)).r = 0 → ε x * (2 * t⁻¹ * (L (eU x)).r) = 0 := fun x h => by rw [h]; grind
  have qn : ∀ x, (L (eU x)).r ≠ 0 → ε x * (2 * t⁻¹ * (L (eU x)).r) ≠ 0 := fun x h j => h ((nzd _ _ ((nzd _ _ j).resolve_left (en x))).resolve_left two_i)
  obtain ⟨π, P⟩ := f.shape (a := a) (b := b) (q0 a ha) (qn b hb)
  have up : ∀ {x y : α}, x * (y * t⁻¹) = 1 → x * y = t := by
    intro x y h; have : t * (x * (y * t⁻¹)) = (t * t⁻¹) * (x * y) := by grind
    rw [h, ti] at this; grind
  -- entries of the images, with the flips taken back
  have ent : ∀ d x c, δ d * (L (eU x)).v d * ε x = c → (L (eU x)).v d = ε x * (δ d * c) := by
    intro d x c h; have a1 := e1 x; have a2 := d1 d
    have : ε x * (δ d * (δ d * (L (eU x)).v d * ε x)) = (ε x * ε x) * ((δ d * δ d) * (L (eU x)).v d) := by grind
    rw [h, a1, a2] at this; grind
  refine ⟨ε, δ, π, e1, d1, P.inj, fun x y hx ne => up (P.back x y (q0 x hx) ne), fun x x' y hx hx' xx ne => up (e4 x x' xx (q0 x hx) (q0 x' hx') y ne), fun x y z hx hy hz ne => ?_, fun x hx => ?_, fun y hy => ?_, fun y z hy hz ne => ?_⟩
  · have r := P.rest x y z (q0 x hx) (qn y hy) (qn z hz) ne
    have a1 := e1 x
    have : t * t * (ε x * (s x y * t⁻¹) * (ε x * (s x z * t⁻¹))) = (ε x * ε x) * ((t * t⁻¹) * (t * t⁻¹)) * (s x y * s x z) := by grind
    rw [a1, ti] at this
    have : t * t * (ε y * (s y z * t⁻¹) + ε z * (s z y * t⁻¹)) = t * (t * t⁻¹) * (ε y * s y z + ε z * s z y) := by grind
    rw [ti] at this; grind
  · obtain ⟨_, u, v⟩ := P.k0 x (q0 x hx)
    refine ⟨(L (eU x)).v (π x), ?_, ?_⟩
    · have a1 := e1 x; have a2 := d1 (π x)
      have : δ (π x) * (L (eU x)).v (π x) * ε x * (δ (π x) * (L (eU x)).v (π x) * ε x) = (ε x * ε x) * (δ (π x) * δ (π x)) * ((L (eU x)).v (π x) * (L (eU x)).v (π x)) := by grind
      rw [a1, a2] at this; rw [this] at u; grind
    · apply A.ext'
      · simp only [AN.smul]; rw [hx]; simp only [eU]; grind
      · intro d; simp only [AN.smul]; by_cases j : d = π x
        · rw [j]; simp [eU, dlS]; try grind
        · rw [ent d x 0 (v d j)]; simp only [eU, dlS, ite_eq_right j]; grind
  · obtain ⟨r, q1, o, zx, zr⟩ := P.k1 y (qn y hy)
    apply A.ext'
    · simp only [AN.smul, AN.add, one, eU]
      have a1 := e1 y
      have : ε y * (ε y * (2 * t⁻¹ * (L (eU y)).r)) = (ε y * ε y) * (2 * t⁻¹ * (L (eU y)).r) := by grind
      rw [r, a1] at this
      have : 2 * t⁻¹ * ((L (eU y)).r - ε y * (2 * t⁻¹)) = 0 := by grind
      have := (nzd _ _ this).resolve_left two_i
      unfold eU at this; grind
    · intro d; simp only [AN.smul, AN.add, one]
      by_cases hd : δ d * (2 * t⁻¹ * (M (eU d)).r) = 0
      · -- d belongs to one unit of K
        obtain ⟨x, xz, xd⟩ := P.onto d hd
        have hx : (L (eU x)).r = 0 := Classical.byContradiction (fun j => qn x j xz)
        have ne : d ≠ π y := fun j => q1 (by rw [← j]; exact hd)
        rw [fsum_single _ x (fun c hc => by
          by_cases h : (L (eU c)).r = 0
          · have : (L (eU c)).v d = 0 := by
              have := (P.k0 c (q0 c h)).2.2 d (fun j => hc (P.inj c x (by rw [← j, xd])))
              rw [ent d c 0 this]; grind
            rw [this]; grind
          · rw [ind_n h]; grind), ind_z hx, show (eU (π y) : A α n).v d = 0 from ite_eq_right ne]
        have z := zx x xz; rw [xd] at z
        rw [ent d y _ z]; have a1 := e1 x; have a2 := d1 d
        have : ε y * (δ d * -(ε x * (s x y * t⁻¹) * (δ d * (L (eU x)).v d * ε x))) = -(ε y * ((ε x * ε x) * (δ d * δ d) * (s x y * t⁻¹ * (L (eU x)).v d))) := by grind
        rw [this, a1, a2]; grind
      · rw [fsum_zero _ (fun c => by
          by_cases h : (L (eU c)).r = 0
          · have : (L (eU c)).v d = 0 := by
              have := (P.k0 c (q0 c h)).2.2 d (fun j => hd (by rw [j]; exact (P.k0 c (q0 c h)).1))
              rw [ent d c 0 this]; grind
            rw [this]; grind
          · rw [ind_n h]; grind)]
        by_cases j : d = π y
        · rw [j, ent (π y) y _ o]; simp [eU, dlS]; try grind
        · rw [ent d y 0 (zr d hd j), show (eU (π y) : A α n).v d = 0 from ite_eq_right j]; grind
  · have w := P.turn y z (qn y hy) (qn z hz) ne
    have a : t * (δ (π y) * (s' (π y) (π z) * t⁻¹)) = (t * t⁻¹) * (δ (π y) * s' (π y) (π z)) := by grind
    have b : t * (ε z * (s z y * t⁻¹)) = (t * t⁻¹) * (ε z * s z y) := by grind
    rw [w, b, ti] at a; grind
end zeros
end AN
