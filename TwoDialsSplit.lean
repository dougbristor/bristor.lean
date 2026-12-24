-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The square knows its dial, 3 of 4: all real parts 3 and up (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after TwoDialsData.lean. `Tn.no_three`. Then the source is antisymmetric. All images x_d of the inverse but one, x_o, have sum 0, so u_o is one number for all images u of L, and all other q' are 1.
Every two images of the inverse overlap with one weight, 1/K, and they all do it on x_o; so the target splits round o (antisymmetric on each side, + both ways across). On one of the sides every image of L has sum 0, and that cannot be.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

variable {w v K : α}

/-- **All real parts 3 and up:** impossible. The source is antisymmetric, so all images of the inverse but one, x_o, have sum 0, and u_o is the same number for every image u of L. The target then splits round o,
and on one side of o every image of L has sum 0. -/
theorem Tn.no_three (f : Tn w v k K s s' q N q' X) (h3 : ∀ a, 3 ≤ q a) (b₀ : Fin n) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have t2 := two_ne (α := α)
  have hh := hf_eq t2
  have kp := f.f.kp; have Kp := f.f.Kp; have vp := f.f.vp.1; have w1 := f.f.w1
  have vn : v ≠ 0 := by intro j; rw [j] at vp; grind
  have anti : ∀ a b, a ≠ b → s a b + s b a = 0 := by
    intro a b e; have g := f.g a b e; have wt := f.f.h.wt kp e
    rcases pm (f.f.h.sg a b e) with u | u <;> rcases pm (f.f.h.sg b a (Ne.symm e)) with v | v <;> rw [u, v] at g wt ⊢
    · have := OrderedRing.mul_nonneg (show 0 ≤ q a - 3 by have := h3 a; grind) (show 0 ≤ q b - 3 by have := h3 b; grind); have := h3 a; have := h3 b; grind
    · grind
    · grind
    · grind
  -- sums of the images of the inverse
  have T0 : ∀ d, q' d ≠ 0 → fsum (fun a => X a d) = 0 := by
    intro d hd
    have := pull_split (f.f.px d) (fun j => hd ((nzd _ _ j).resolve_left vn)) (ε := fun _ => 1) (fun _ => by grind) f.f.h.sg (fun a b e => by rw [anti a b e]; grind)
    simp only [Semiring.one_mul] at this; exact this
  obtain ⟨o, ho⟩ : ∃ o, q' o = 0 := by
    apply Classical.byContradiction; intro no
    have := f.f.perp (fun _ => 1) (fun d => by simp only [Semiring.one_mul]; exact T0 d (fun j => no ⟨d, j⟩)) b₀; grind
  have qe : ∀ e, e ≠ o → q' e ≠ 0 := fun e he j => he (f.zero_uniq j ho)
  have back : ∀ e, e ≠ o → s' e o = 1 := fun e he => (f.at_zero ho he).1
  -- u_o is the same number for all images of L
  have uo : ∀ a, N o a * fsum (fun a => X a o) = 1 := by
    intro a
    have e : fsum (fun c => fsum (fun d => N d a * X c d)) = 1 := by
      have : (fun c => fsum (fun d => N d a * X c d)) = fun c => if c = a then 1 else 0 := by funext c; exact f.f.i a c
      rw [this, fsum_single _ a (fun c hc => ite_eq_right hc), ite_eq_left rfl]
    rw [fsum_swap] at e
    have : (fun d => fsum (fun c => N d a * X c d)) = fun d => N d a * fsum (fun c => X c d) := by funext d; rw [fsum_mul]
    rw [this, fsum_single _ o (fun d hd => by rw [T0 d (qe d hd)]; grind)] at e; exact e
  have no : ∀ a, N o a ≠ 0 := by intro a j; have := uo a; rw [j] at this; grind
  -- the pull at o: the other entries of u sum to −w q
  have R1 : ∀ a, fsum (fun c => if c = o then 0 else N c a) = -(w * q a) := by
    intro a; have p := f.f.pn a o (no a)
    have : (fun c => if c = o then 0 else s' c o * N c a) = fun c => if c = o then 0 else N c a := by
      funext c; by_cases j : c = o
      · rw [ite_eq_left j, ite_eq_left j]
      · rw [ite_eq_right j, ite_eq_right j, back c j]; grind
    rw [this] at p; grind
  -- all other real parts of the inverse are 1
  have q1 : ∀ e, e ≠ o → q' e = 1 := by
    intro e he
    have := f.f.perp' (fun d => if d = o then 0 else q' d - 1) (fun a => by
      have z := f.f.h.z a; have e := f.f.wv
      have r : (fun d => (if d = o then 0 else q' d - 1) * N d a) = fun d => w * (N d a * (v * q' d)) + (-1) * (if d = o then 0 else N d a) := by
        funext d; by_cases j : d = o
        · rw [ite_eq_left j, ite_eq_left j, j, ho]; grind
        · rw [ite_eq_right j, ite_eq_right j]
          have : w * (N d a * (v * q' d)) = (w * v) * (N d a * q' d) := by grind
          rw [this, e]; grind
      rw [r, fsum_add, fsum_mul, fsum_mul, z, R1 a]; grind) e
    simp only [ite_eq_right he] at this; grind
  -- both signs occur at o
  have B : ∃ e, e ≠ o ∧ s' o e = 1 := by
    apply Classical.byContradiction; intro h
    exact f.f.zero_two ho (c := -1) (by grind) (fun e he => (pm (f.f.h'.sg o e (Ne.symm he))).resolve_left (fun j => h ⟨e, he, j⟩))
  have C : ∃ e, e ≠ o ∧ s' o e = -1 := by
    apply Classical.byContradiction; intro h
    exact f.f.zero_two ho (c := 1) (by grind) (fun e he => (pm (f.f.h'.sg o e (Ne.symm he))).resolve_right (fun j => h ⟨e, he, j⟩))
  -- weights: every two images of the inverse overlap with the same weight 1/K
  have wo : ∀ e, e ≠ o → K * fsum (fun a => X a o * X a e) = -(s' o e) := by
    intro e he; have := f.f.h'.two o e (Ne.symm he); rw [ho, q1 e he] at this; grind
  have over : ∀ e g, e ≠ o → g ≠ o → s' o e ≠ s' o g → ∀ a, X a o ≠ 0 → X a e ≠ 0 → X a g ≠ 0 := by
    intro e g he hg ne a xo xe xg
    have eg : e ≠ g := fun j => ne (by rw [j])
    have both : ∀ a, X a e ≠ 0 → X a g ≠ 0 → X a o ≠ 0 := by
      intro a h1 h2 j; exact ne (by rw [← f.f.h'.out a o e j h1, ← f.f.h'.out a o g j h2])
    let σ := s' e g * s' g e
    have t1 := wo e he
    have t2 := f.f.h'.two e g eg; rw [q1 e he, q1 g hg] at t2
    have g0 := f.f.h'.sg o e (Ne.symm he); have b0 := back e he
    have on : ∀ {x y : Fin n}, x ≠ y → ∀ a, X a x ≠ 0 → X a y ≠ 0 → -(s' x y * s' y x) * (X a x * X a y) = X a x * X a x := by
      intro x y e a hx hy
      have r := f.f.h'.row a x y e hx hy; have g := f.f.h'.sg x y e
      have : -(s' x y * s' y x) * (X a x * X a y) = (s' x y * X a y) * (-(s' y x * X a x)) := by grind
      rw [this, ← r, f.f.h'.size hx hy]; grind
    have tot : fsum (fun a => -(s' e o * s' o e) * (X a e * X a o) + (-1) * (-(s' e g * s' g e) * (X a e * X a g))) = 0 := by
      rw [fsum_add, fsum_mul, fsum_mul, fsum_mul]
      have c : fsum (fun a => X a e * X a o) = fsum (fun a => X a o * X a e) := by congr 1; funext a; grind
      rw [c, b0]
      have g1 := f.f.h'.sg e g eg; have g2 := f.f.h'.sg g e (Ne.symm eg); have gd := f.g' e g eg
      have u2 : K * (-(s' e g * s' g e) * fsum (fun a => X a e * X a g)) = 1 := by
        have : K * (-(s' e g * s' g e) * fsum (fun a => X a e * X a g)) = -(s' e g * s' g e) * (K * fsum (fun a => X a e * X a g)) := by grind
        rw [this, t2]; rcases pm g1 with i | i <;> rcases pm g2 with j | j <;> rw [i, j] at gd ⊢ <;> grind
      have u1 : K * (-(1 * s' o e) * fsum (fun a => X a o * X a e)) = 1 := by
        have : K * (-(1 * s' o e) * fsum (fun a => X a o * X a e)) = -(1 * s' o e) * (K * fsum (fun a => X a o * X a e)) := by grind
        rw [this, t1]; grind
      have : K * (-(1 * s' o e) * fsum (fun a => X a o * X a e) + -1 * (-(s' e g * s' g e) * fsum (fun a => X a e * X a g))) = 0 := by grind
      exact (nzd _ _ this).resolve_left (by intro j; rw [j] at Kp; grind)
    have z : -(s' e o * s' o e) * (X a e * X a o) + (-1) * (-(s' e g * s' g e) * (X a e * X a g)) = 0 := fsum_nn_zero (fun a => -(s' e o * s' o e) * (X a e * X a o) + (-1) * (-(s' e g * s' g e) * (X a e * X a g))) (fun a => by
      show 0 ≤ -(s' e o * s' o e) * (X a e * X a o) + (-1) * (-(s' e g * s' g e) * (X a e * X a g))
      by_cases h1 : X a e = 0
      · rw [h1]; grind
      by_cases h2 : X a g = 0
      · rw [h2]; have := f.f.h'.nn he a; grind
      · rw [on eg a h1 h2, on he a h1 (both a h1 h2)]; grind) tot a
    rw [xg, on he a xe xo] at z
    have := sq_pos xe; grind
  -- so any two of them meet on x_o, and the target splits round o
  have meet : ∀ e g, e ≠ o → g ≠ o → ∃ a, X a o ≠ 0 ∧ X a e ≠ 0 ∧ X a g ≠ 0 := by
    intro e g he hg
    have t := wo e he
    obtain ⟨a, ha⟩ := fsum_ne (fun a => X a o * X a e) (by intro j; rw [j] at t; have := ne_of_sq (f.f.h'.sg o e (Ne.symm he)); grind)
    have xo : X a o ≠ 0 := by intro j; apply ha; simp only [j]; grind
    have xe : X a e ≠ 0 := by intro j; apply ha; simp only [j]; grind
    by_cases ne : s' o e = s' o g
    · have ⟨m, hm, nm⟩ : ∃ m, m ≠ o ∧ s' o e ≠ s' o m := by
        obtain ⟨b, hb, sb⟩ := B; obtain ⟨c, hc, sc⟩ := C
        rcases pm (f.f.h'.sg o e (Ne.symm he)) with j | j
        · exact ⟨c, hc, by rw [j, sc]; grind⟩
        · exact ⟨b, hb, by rw [j, sb]; grind⟩
      exact ⟨a, xo, xe, over m g hm hg (by rw [← ne]; exact Ne.symm nm) a xo (over e m he hm nm a xo xe)⟩
    · exact ⟨a, xo, xe, over e g he hg ne a xo xe⟩
  have sp : ∀ e g, e ≠ o → g ≠ o → e ≠ g → s' e g + s' g e = 1 - s' o e * s' o g := by
    intro e g he hg eg
    obtain ⟨a, x1, x2, x3⟩ := meet e g he hg
    have t := f.f.h'.tri (Ne.symm he) (Ne.symm hg) eg x1 x2 x3
    rw [back e he, back g hg] at t; have gd := f.g' e g eg; grind
  -- the two sides of o: sums β and γ of an image of L
  let wB : Fin n → α := fun d => if d = o then 0 else hf * (1 + s' o d)
  let wC : Fin n → α := fun d => if d = o then 0 else hf * (1 - s' o d)
  have wBo : wB o = 0 := ite_eq_left rfl
  have wCo : wC o = 0 := ite_eq_left rfl
  have wBn : ∀ d, d ≠ o → wB d = hf * (1 + s' o d) := fun d h => ite_eq_right h
  have wCn : ∀ d, d ≠ o → wC d = hf * (1 - s' o d) := fun d h => ite_eq_right h
  have val : ∀ d, d ≠ o → (s' o d = 1 ∧ wB d = 1 ∧ wC d = 0) ∨ (s' o d = -1 ∧ wB d = 0 ∧ wC d = 1) := by
    intro d h; rw [wBn d h, wCn d h]
    rcases pm (f.f.h'.sg o d (Ne.symm h)) with j | j <;> rw [j]
    · left; exact ⟨rfl, by grind, by grind⟩
    · right; exact ⟨rfl, by grind, by grind⟩
  let rB : Fin n → α := fun d => if d = o then 1 else wC d
  let rC : Fin n → α := fun d => if d = o then -1 else wB d
  have rBo : rB o = 1 := ite_eq_left rfl
  have rCo : rC o = -1 := ite_eq_left rfl
  have rBn : ∀ d, d ≠ o → rB d = wC d := fun d h => ite_eq_right h
  have rCn : ∀ d, d ≠ o → rC d = wB d := fun d h => ite_eq_right h
  have key : ∀ a, (N o a - fsum (fun d => wB d * N d a)) * fsum (fun d => wB d * N d a) = 0 ∧ (N o a + fsum (fun d => wC d * N d a)) * fsum (fun d => wC d * N d a) = 0 ∧
      fsum (fun d => wB d * N d a) + fsum (fun d => wC d * N d a) = -(w * q a) := by
    intro a
    have p1 := pull_cancel (f.f.pn a) wB rB (fun b c e => by
      by_cases hc : c = o
      · rw [hc] at e ⊢; rw [wBo, rBo]; rcases val b e with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩ <;> rw [j, j1] <;> grind
      · by_cases hb : b = o
        · rw [hb, wBo, rBo]; rcases val c hc with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩ <;> rw [j, j1] <;> grind
        · rw [rBn b hb, rBn c hc]; have t := sp b c hb hc e; have g1 := f.f.h'.sg b c e; have g2 := f.f.h'.sg c b (Ne.symm e)
          rcases val b hb with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩ <;> rcases val c hc with ⟨i, i1, i2⟩ | ⟨i, i1, i2⟩ <;> rw [j, i] at t <;> rw [j1, j2, i1, i2] <;>
            rcases pm g1 with u | u <;> rcases pm g2 with v | v <;> rw [u, v] at t ⊢ <;> grind) (fun d => by
      by_cases h : d = o
      · rw [h, wBo]; grind
      · rw [rBn d h]; rcases val d h with ⟨_, j1, j2⟩ | ⟨_, j1, j2⟩ <;> rw [j1, j2] <;> grind)
    have p2 := pull_cancel (f.f.pn a) wC rC (fun b c e => by
      by_cases hc : c = o
      · rw [hc] at e ⊢; rw [wCo, rCo]; rcases val b e with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩ <;> rw [j, j2] <;> grind
      · by_cases hb : b = o
        · rw [hb, wCo, rCo]; rcases val c hc with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩ <;> rw [j, j2] <;> grind
        · rw [rCn b hb, rCn c hc]; have t := sp b c hb hc e; have g1 := f.f.h'.sg b c e; have g2 := f.f.h'.sg c b (Ne.symm e)
          rcases val b hb with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩ <;> rcases val c hc with ⟨i, i1, i2⟩ | ⟨i, i1, i2⟩ <;> rw [j, i] at t <;> rw [j1, j2, i1, i2] <;>
            rcases pm g1 with u | u <;> rcases pm g2 with v | v <;> rw [u, v] at t ⊢ <;> grind) (fun d => by
      by_cases h : d = o
      · rw [h, wCo]; grind
      · rw [rCn d h]; rcases val d h with ⟨_, j1, j2⟩ | ⟨_, j1, j2⟩ <;> rw [j1, j2] <;> grind)
    have s1 : fsum (fun d => rB d * N d a) = N o a + fsum (fun d => wC d * N d a) := by
      rw [fsum_split _ o, fsum_split (fun d => wC d * N d a) o, rBo, wCo]
      have : (fun d => if d = o then 0 else rB d * N d a) = fun d => if d = o then 0 else wC d * N d a := by
        funext d; by_cases h : d = o
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, rBn d h]
      rw [this]; grind
    have s2 : fsum (fun d => rC d * N d a) = -(N o a) + fsum (fun d => wB d * N d a) := by
      rw [fsum_split _ o, fsum_split (fun d => wB d * N d a) o, rCo, wBo]
      have : (fun d => if d = o then 0 else rC d * N d a) = fun d => if d = o then 0 else wB d * N d a := by
        funext d; by_cases h : d = o
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, rCn d h]
      rw [this]; grind
    have s3 : fsum (fun d => wB d * N d a) + fsum (fun d => wC d * N d a) = -(w * q a) := by
      rw [← R1 a, ← fsum_add]; congr 1; funext d; by_cases h : d = o
      · rw [ite_eq_left h, h, wBo, wCo]; grind
      · rw [ite_eq_right h]; rcases val d h with ⟨_, j1, j2⟩ | ⟨_, j1, j2⟩ <;> rw [j1, j2] <;> grind
    rw [s1] at p1; rw [s2] at p2
    generalize fsum (fun d => wB d * N d a) = β at *
    generalize fsum (fun d => wC d * N d a) = γ at *
    have eb : β = -(w * q a) - γ := by grind
    have ec : γ = -(w * q a) - β := by grind
    refine ⟨?_, ?_, s3⟩
    · have : (N o a + γ + w * q a) * β = 0 := by grind
      have : N o a + γ + w * q a = N o a - β := by grind
      grind
    · have : (-(N o a) + β + w * q a) * γ = 0 := by grind
      have : -(N o a) + β + w * q a = -(N o a + γ) := by grind
      grind
  have wq : ∀ a, 0 < w * q a := fun a => OrderedRing.mul_pos (by grind) (by have := h3 a; grind)
  have sgn : ∀ {x y : α}, x * y = 1 → 0 < y → 0 < x := by
    intro x y h hy; apply Classical.byContradiction; intro j
    have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (Std.le_of_lt hy); grind
  by_cases tp : 0 < fsum (fun a => X a o)
  · -- u_o > 0: every image has sum 0 on the + side of o
    obtain ⟨e, he, se⟩ := B
    have := f.f.perp' wB (fun a => by
      obtain ⟨k1, k2, k3⟩ := key a; have up := sgn (uo a) tp; have := wq a
      rcases nzd _ _ k1 with i | i
      · rcases nzd _ _ k2 with j | j <;> grind
      · exact i) e
    rcases val e he with ⟨_, j, _⟩ | ⟨j, _⟩
    · grind
    · rw [se] at j; grind
  · obtain ⟨e, he, se⟩ := C
    have := f.f.perp' wC (fun a => by
      obtain ⟨k1, k2, k3⟩ := key a; have := wq a
      have tn : fsum (fun a => X a o) ≠ 0 := by intro j; have := uo a; rw [j] at this; grind
      have up := sgn (x := -(N o a)) (y := -(fsum (fun a => X a o))) (by have := uo a; grind) (by grind)
      rcases nzd _ _ k2 with i | i
      · rcases nzd _ _ k1 with j | j <;> grind
      · exact i) e
    rcases val e he with ⟨j, _⟩ | ⟨_, _, j⟩
    · rw [se] at j; grind
    · grind

end zeros
end AN
