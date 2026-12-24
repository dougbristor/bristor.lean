-- SPDX-License-Identifier: MIT  (c) 2026 Doug Bristor, bristorbrot.org · https://github.com/dougbristor/bristor.lean — attribution requested, not required
/-!
# The dial t on every sign rule, 2 of 4: the cases (core Lean 4, no Mathlib)

Doug Bristor's Bristorian algebra (bristorbrot.org), checked in Lean 2026-12-23 by insights, an AI agent.
Goes after DialData.lean. Some real part is 0: `Nf.one_zero` (then k = 1), `Nf.many_zeros` (then k is their number). No real part is 0: impossible for every k, `Nf.no_one` (some q = 1) and
`Nf.no_two` (all q ≥ 2). In the last case k ≤ 2 and the real parts are 2, 3, 4 (`Cls`); the sums of an image over these classes leave a vector that every image is orthogonal to.
-/

set_option linter.unusedSectionVars false

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- **One zero:** k = 1. -/
theorem Nf.one_zero (f : Nf k s s' q N q' X) {a b : Fin n} (h : q a = 0) (only : ∀ c, c ≠ a → q c ≠ 0) (hb : q b ≠ 0) : k = 1 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have kp := f.kp
  have sba : ∀ c, c ≠ a → s c a = 1 := fun c hc => (f.zk h (only c hc)).2.1
  obtain ⟨d₀, u, v, w, z0⟩ := f.zcol h
  have full : ∀ c, N d₀ c ≠ 0 := by
    intro c; by_cases hc : c = a
    · rw [hc]; exact ne_of_sq u
    · obtain ⟨_, _, d, na, nc⟩ := f.zk h (only c hc)
      have : d = d₀ := Classical.byContradiction (fun j => na (v d j))
      rwa [← this]
  obtain ⟨d, hd⟩ := f.m.ex hb
  have qk : q' d = k := (f.symm.zk z0 hd).1
  have ba : b ≠ a := fun j => hb (by rw [j]; exact h)
  have kb : q b = k := (f.zk h hb).1
  let ε : Fin n → α := fun c => if c = a then 1 else -(s a c)
  have he : ∀ c, ε c * ε c = 1 := by
    intro c; show (if c = a then 1 else -(s a c)) * (if c = a then 1 else -(s a c)) = 1; by_cases hc : c = a
    · simp [hc]; try grind
    · rw [ite_eq_right hc]; have := f.m.h.sg a c (Ne.symm hc); grind
  have hs : ∀ b c, b ≠ c → s b c + s c b = 1 - ε b * ε c := by
    intro b c e
    show _ = 1 - (if b = a then 1 else -(s a b)) * (if c = a then 1 else -(s a c))
    by_cases hb : b = a
    · have hc : c ≠ a := fun j => e (by rw [hb, j])
      rw [ite_eq_left hb, ite_eq_right hc, hb, sba c hc]; grind
    · by_cases hc : c = a
      · rw [ite_eq_right hb, ite_eq_left hc, hc, sba b hb]; grind
      · rw [ite_eq_right hb, ite_eq_right hc]
        have t := f.m.h.tri (Ne.symm hb) (Ne.symm hc) e (full a) (full b) (full c)
        rw [sba b hb, sba c hc] at t; have := f.g b c e; grind
  have sp := (f.m.split he hs hd).2
  have eq := f.m.h'.eqn f.g d; have r := f.m.h'.many kp f.m.h.sg hd
  rw [qk] at sp eq
  generalize fsum (fun a => X a d) = T at *
  generalize nz (fun a => X a d) = R at *
  have : k * (k * k - k - 2 + R) = 0 := by
    have : (T + k) * (T + k) = k * k := by grind
    rw [this] at eq; grind
  have := (nzd _ _ this).resolve_left (by intro j; rw [j] at kp; grind)
  have w1 := (f.m.h.wq b).pos (by rw [kb]; exact kp); rw [kb] at w1
  -- k² ≤ 1 and k ≥ 1
  have := OrderedRing.mul_nonneg (show 0 ≤ k - 1 by grind) (show 0 ≤ k by grind)
  grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- P X = Nᵀ, written out. -/
theorem Dat.px (m : Dat k s s' q N q' X) (a d : Fin n) :
    k * N d a = fsum (fun b => X b d * (if b = a then k + q a * q a else q a * q b - s a b * q b - s b a * q a)) := by
  have e1 : (fun b => X b d * (if b = a then k + q a * q a else q a * q b - s a b * q b - s b a * q a)) = fun b => k * fsum (fun e => N e a * (X b d * N e b)) := by
    funext b
    have : fsum (fun e => N e a * (X b d * N e b)) = X b d * fsum (fun e => N e a * N e b) := by rw [← fsum_mul]; congr 1; funext e; grind
    rw [this]; by_cases h : b = a
    · rw [ite_eq_left h, h, ← m.h.one a]; grind
    · rw [ite_eq_right h, ← m.h.two a b (Ne.symm h)]; grind
  rw [e1, fsum_mul, fsum_swap]
  have e2 : (fun e => fsum (fun b => N e a * (X b d * N e b))) = fun e => N e a * (if e = d then 1 else 0) := by
    funext e; rw [fsum_mul, m.i' d e]
  rw [e2, fsum_single _ d (fun e he => by rw [ite_eq_right he]; grind)]; simp; try grind

/-- The numbers of the case p ≥ 2: only k = p or k = p − 1. -/
theorem many_alg {k p T R : α} (kp : 0 < k) (wk : Wh k) (wp : Wh p) (p1 : 1 ≤ p) (h1 : k * T = 2 * p * T + p * p + p) (h2 : k * ((T + k) * (T + k)) = k * k + k * (2 - R)) (r : 1 + k ≤ R) :
    k = p ∨ k = p - 1 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have s1 : (T + k) * (T + k) ≤ 1 := by
    have : k * ((T + k) * (T + k) - k - 2 + R) = 0 := by grind
    have := (nzd _ _ this).resolve_left (by intro j; rw [j] at kp; grind); grind
  let δ := k - p
  have e : (δ - p) * (T + k) = δ * δ + p := by show (k - p - p) * (T + k) = (k - p) * (k - p) + p; grind
  have f : (δ * δ - δ + 2 * p) * (δ * δ + δ) ≤ 0 := by
    have a := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := δ - p)) (show 0 ≤ 1 - (T + k) * (T + k) by grind)
    have b : ((δ - p) * (T + k)) * ((δ - p) * (T + k)) = (δ * δ + p) * (δ * δ + p) := by rw [e]
    grind
  have pos : 0 < δ * δ - δ + 2 * p := by have := OrderedRing.sq_nonneg (a := 2 * δ - 1); grind
  have g : δ * (δ + 1) ≤ 0 := by
    apply Classical.byContradiction; intro w
    have := OrderedRing.mul_pos pos (show 0 < δ * δ + δ by grind); grind
  have wδ : Wh δ := wk.sub wp
  have z : δ = 0 ∨ δ = -1 := by
    by_cases a : 0 < δ
    · have := OrderedRing.mul_pos a (show 0 < δ + 1 by grind); grind
    · by_cases b : δ = 0
      · exact Or.inl b
      · right
        have c : δ < 0 := by grind
        have c1 := wδ.lt (⟨0, 0, by grind⟩ : Wh (0 : α)) c
        by_cases d : δ + 1 = 0
        · grind
        · have := OrderedRing.mul_pos (show 0 < -δ by grind) (show 0 < -(δ + 1) by grind); grind
  rcases z with z | z
  · left; have : k - p = 0 := z; grind
  · right; have : k - p = -1 := z; grind

/-- Two zeros or more: the signs (the zeros have (+,+) with everything, the others are antisymmetric), and the images of the inverse with q'_d ≠ 0. -/
theorem Nf.many_facts (f : Nf k s s' q N q' X) {a a' b : Fin n} (e : a ≠ a') (h : q a = 0) (h' : q a' = 0) (hb : q b ≠ 0) :
    (∀ c, q c = 0 → ∀ x, x ≠ c → s c x = 1 ∧ s x c = 1) ∧ (∀ x y, x ≠ y → q x ≠ 0 → q y ≠ 0 → s x y + s y x = 0) ∧
    ∀ d, q' d ≠ 0 → q' d = k ∧ (∀ c, q c = 0 → X c d = -1) ∧ (k = fsum (fun c => ind (q c)) ∨ k = fsum (fun c => ind (q c)) - 1) ∧
      fsum (fun c => (1 - ind (q c)) * (X c d * X c d)) = 1 + k - fsum (fun c => ind (q c)) ∧
      k * fsum (fun c => X c d) = 2 * fsum (fun c => ind (q c)) * fsum (fun c => X c d) + fsum (fun c => ind (q c)) * fsum (fun c => ind (q c)) + fsum (fun c => ind (q c)) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have kp := f.kp
  have plus : ∀ c, q c = 0 → ∀ x, x ≠ c → s c x = 1 := by
    intro c hc x hx; by_cases j : c = a
    · exact f.zc c a' (by rw [j]; exact e) hc h' x hx
    · exact f.zc c a j hc h x hx
  have back : ∀ c, q c = 0 → ∀ x, x ≠ c → s x c = 1 := by
    intro c hc x hx; by_cases j : q x = 0
    · exact plus x j c (Ne.symm hx)
    · exact (f.zk hc j).2.1
  let j : Fin n → α := fun c => 1 - ind (q c)
  have jz : ∀ c, q c = 0 → j c = 0 := fun c hc => by show 1 - ind (q c) = 0; rw [ind_z hc]; grind
  have jn : ∀ c, q c ≠ 0 → j c = 1 := fun c hc => by show 1 - ind (q c) = 1; rw [ind_n hc]; grind
  obtain ⟨d₀, u, v, _, z0⟩ := f.zcol h
  have row : ∀ c, q c ≠ 0 → N d₀ c ≠ 0 := by
    intro c hc; obtain ⟨_, _, d, na, nc⟩ := f.zk h hc
    have : d = d₀ := Classical.byContradiction (fun j => na (v d j))
    rwa [← this]
  have sm : ∀ x y, x ≠ y → s x y + s y x = 2 - 2 * (j x * j y) := by
    intro x y ne
    by_cases hx : q x = 0
    · rw [plus x hx y (Ne.symm ne), back x hx y (Ne.symm ne), jz x hx]; grind
    · by_cases hy : q y = 0
      · rw [back y hy x ne, plus y hy x ne, jz y hy]; grind
      · have ax : a ≠ x := fun j => hx (by rw [← j]; exact h)
        have ay : a ≠ y := fun j => hy (by rw [← j]; exact h)
        have t := f.m.h.tri ax ay ne (ne_of_sq u) (row x hx) (row y hy)
        rw [plus a h x (Ne.symm ax), plus a h y (Ne.symm ay), back a h x (Ne.symm ax), back a h y (Ne.symm ay)] at t
        have := f.g x y ne; rw [jn x hx, jn y hy]; grind
  have kb : q b = k := (f.zk h hb).1
  have wk : Wh k := by rw [← kb]; exact f.m.h.wq b
  let p := fsum (fun c => ind (q c))
  have wp : Wh p := Wh.fsum (fun c => Wh.ind _)
  have p1 : 1 ≤ p := by
    have := fsum_ge2 (fun c => ind (q c)) (fun i => by rcases ind01 (q i) with w | w <;> rw [w] <;> grind) e
    simp only [ind_z h, ind_z h'] at this; show 1 ≤ fsum (fun c => ind (q c)); grind
  refine ⟨fun c hc x hx => ⟨plus c hc x hx, back c hc x hx⟩, fun x y ne hx hy => by rw [sm x y ne, jn x hx, jn y hy]; grind, fun d hd => ?_⟩
  -- one image of the inverse with q'_d ≠ 0
  · have qk : q' d = k := (f.symm.zk z0 hd).1
    have neg : ∀ c, q c = 0 → X c d = -1 := by
      intro c hc
      have nc : N d c = 0 := by
        obtain ⟨e, _, v', _, z'⟩ := f.zcol hc
        exact v' d (fun j => hd (by rw [j]; exact z'))
      have x := f.m.px c d
      have : (fun b => X b d * (if b = c then k + q c * q c else q c * q b - s c b * q b - s b c * q c)) = fun b => k * (if b = c then X c d else 0) + (-1) * (X b d * q b) := by
        funext b; by_cases w : b = c
        · rw [ite_eq_left w, ite_eq_left w, w, hc]; grind
        · rw [ite_eq_right w, ite_eq_right w, plus c hc b w, hc]; grind
      rw [this, fsum_add, fsum_mul, fsum_mul, f.m.h'.z d, fsum_single _ c (fun i hi => ite_eq_right hi), nc, qk] at x; simp only [ite_true] at x
      have : k * (X c d + 1) = 0 := by grind
      have := (nzd _ _ this).resolve_left (by intro j; rw [j] at kp; grind); grind
    let T := fsum (fun c => X c d)
    let Z := fsum (fun c => X c d * X c d)
    have t1 : fsum (fun c => j c * X c d) = T + p := by
      have : (fun c => j c * X c d) = fun c => X c d + ind (q c) := by
        funext c; by_cases w : q c = 0
        · rw [jz c w, ind_z w, neg c w]; grind
        · rw [jn c w, ind_n w]; grind
      rw [this, fsum_add]
    have t2 : fsum (fun c => j c * (X c d * X c d)) = Z - p := by
      have : (fun c => j c * (X c d * X c d)) = fun c => X c d * X c d + (-1) * ind (q c) := by
        funext c; by_cases w : q c = 0
        · rw [jz c w, ind_z w, neg c w]; grind
        · rw [jn c w, ind_n w]; grind
      rw [this, fsum_add, fsum_mul]; show Z + -1 * p = Z - p; grind
    have len : Z = 1 + k := by
      have o := f.m.h'.one d; rw [qk] at o; have o : k * Z = k + k * k := o
      have : k * (Z - 1 - k) = 0 := by grind
      have := (nzd _ _ this).resolve_left (by intro j; rw [j] at kp; grind); grind
    have w := f.m.h'.wsum d (fun _ => 1); simp only [Semiring.one_mul] at w; rw [qk] at w
    have w' := fsum_turned (fun x y => s x y * (X x d * X y d)); rw [w] at w'
    have o1 := fsum_off (fun x y => X x d * X y d); rw [fsum_prod (fun x => X x d) (fun y => X y d)] at o1
    have o2 := fsum_off (fun x y => (j x * X x d) * (j y * X y d)); rw [fsum_prod (fun x => j x * X x d) (fun y => j y * X y d), t1] at o2
    have dg : (fun c => (j c * X c d) * (j c * X c d)) = fun c => j c * (X c d * X c d) := by
      funext c; by_cases w : q c = 0
      · rw [jz c w]; grind
      · rw [jn c w]; grind
    rw [dg, t2] at o2
    have e : fsum (fun y => fsum (fun x => if x = y then 0 else s x y * (X x d * X y d))) + fsum (fun y => fsum (fun x => if x = y then 0 else s y x * (X y d * X x d))) =
        2 * fsum (fun y => fsum (fun x => if x = y then 0 else X x d * X y d)) + (-2) * fsum (fun y => fsum (fun x => if x = y then 0 else (j x * X x d) * (j y * X y d))) := by
      rw [← fsum_mul, ← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext y; rw [← fsum_mul, ← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext x; by_cases ne : x = y
      · simp [ne]; try grind
      · rw [ite_eq_right ne, ite_eq_right ne, ite_eq_right ne, ite_eq_right ne]
        have : s x y * (X x d * X y d) + s y x * (X y d * X x d) = (s x y + s y x) * (X x d * X y d) := by grind
        rw [this, sm x y ne]; grind
    rw [w, w', o1, o2] at e
    have h1 : k * T = 2 * p * T + p * p + p := by
      have e : -(k * T) + -(k * T) = 2 * (T * T - Z) + -2 * ((T + p) * (T + p) - (Z - p)) := e
      have h2 := two_ne (α := α)
      have : 2 * (k * T - (2 * p * T + p * p + p)) = 0 := by grind
      have := (nzd _ _ this).resolve_left h2; grind
    have h2 := f.m.h'.eqn f.g d; rw [qk] at h2
    have r := f.m.h'.many kp f.m.h.sg hd
    exact ⟨qk, neg, many_alg kp wk wp p1 h1 h2 r, by show fsum (fun c => j c * (X c d * X c d)) = 1 + k - p; rw [t2, len], h1⟩

/-- **Two zeros or more:** their number is k. -/
theorem Nf.many_zeros (f : Nf k s s' q N q' X) {a a' b : Fin n} (e : a ≠ a') (h : q a = 0) (h' : q a' = 0) (hb : q b ≠ 0) : fsum (fun c => ind (q c)) = k := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  obtain ⟨_, _, col⟩ := f.many_facts e h h' hb
  let j : Fin n → α := fun c => 1 - ind (q c)
  have jz : ∀ c, q c = 0 → j c = 0 := fun c hc => by show 1 - ind (q c) = 0; rw [ind_z hc]; grind
  have jn : ∀ c, q c ≠ 0 → j c = 1 := fun c hc => by show 1 - ind (q c) = 1; rw [ind_n hc]; grind
  obtain ⟨d, hd⟩ := f.m.ex hb
  rcases (col d hd).2.2.1 with w | w
  · exact w.symm
  · -- k = p − 1: every image of the inverse misses b
    exfalso
    have miss : ∀ d, X b d = 0 := by
      intro d; by_cases hd : q' d = 0
      · obtain ⟨c, u', v', _, zc⟩ := f.symm.zcol hd
        exact v' b (fun j => hb (by rw [j]; exact zc))
      · have t := (col d hd).2.2.2.1; rw [w] at t
        have z := fsum_nn_zero (fun c => j c * (X c d * X c d)) (fun c => by
          by_cases w : q c = 0
          · rw [jz c w]; grind
          · rw [jn c w]; have := sq_nn (X c d); grind) (by show fsum (fun c => (1 - ind (q c)) * (X c d * X c d)) = 0; rw [t]; grind) b
        simp only [jn b hb] at z
        rcases nzd _ _ (show X b d * X b d = 0 by grind) with w | w <;> exact w
    have i := f.m.i b b; rw [fsum_zero _ (fun d => by rw [miss d]; grind)] at i; simp at i; grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- A vector with sum 0 against every image of the inverse is 0. -/
theorem Dat.perp (m : Dat k s s' q N q' X) (y : Fin n → α) (h : ∀ d, fsum (fun a => y a * X a d) = 0) (b : Fin n) : y b = 0 := by
  have : fsum (fun d => N d b * fsum (fun a => y a * X a d)) = y b := by
    have e : (fun d => N d b * fsum (fun a => y a * X a d)) = fun d => fsum (fun a => y a * (N d b * X a d)) := by
      funext d; rw [← fsum_mul]; congr 1; funext a; grind
    rw [e, fsum_swap]
    have e : (fun a => fsum (fun d => y a * (N d b * X a d))) = fun a => y a * (if a = b then 1 else 0) := by funext a; rw [fsum_mul, m.i b a]
    rw [e, fsum_single _ b (fun a ha => by rw [ite_eq_right ha]; grind)]; simp; try grind
  rw [← this]; exact fsum_zero _ (fun d => by rw [h d]; grind)

/-- Two sides, oriented inside and (+,+) across, need a real part 0. -/
theorem Dat.no_split (m : Dat k s s' q N q' X) {ε : Fin n → α} (he : ∀ a, ε a * ε a = 1) (hs : ∀ a b, a ≠ b → s a b + s b a = 1 - ε a * ε b) (h : ∀ d, q' d ≠ 0) (b : Fin n) : False :=
  ne_of_sq (he b) (m.perp ε (fun d => (m.split he hs (h d)).1) b)

/-- What is antisymmetric sums to 0. -/
theorem fsum_anti (G : Fin n → Fin n → α) (h : ∀ a b, a ≠ b → G a b = -(G b a)) : fsum (fun d => fsum (fun c => if c = d then 0 else G c d)) = 0 := by
  have t := fsum_turned G
  have : fsum (fun d => fsum (fun c => if c = d then 0 else G d c)) = (-1) * fsum (fun d => fsum (fun c => if c = d then 0 else G c d)) := by
    rw [← fsum_mul]; congr 1; funext d; rw [← fsum_mul]; congr 1; funext c; by_cases e : c = d
    · simp [e]; try grind
    · rw [ite_eq_right e, ite_eq_right e, h d c (Ne.symm e)]; grind
  rw [this] at t
  have h2 := two_ne (α := α)
  exact (nzd _ _ (show 2 * fsum (fun d => fsum (fun c => if c = d then 0 else G c d)) = 0 by grind)).resolve_left h2

open Classical in
/-- The sum of y_a y_b over the pairs in one class is Σ (class sum)² ≥ 0. -/
theorem fsum_class (R : Fin n → Fin n → Prop) (rf : ∀ a, R a a) (sy : ∀ a b, R a b → R b a) (tr : ∀ a b c, R a b → R b c → R a c) (y : Fin n → α) :
    0 ≤ fsum (fun a => fsum (fun b => if R b a then y b * y a else 0)) := by
  let ρ : Fin n → Fin n := fun a => @Classical.epsilon (Fin n) ⟨a⟩ (R a)
  have h1 : ∀ a, R a (ρ a) := fun a => @Classical.epsilon_spec (Fin n) (R a) ⟨a, rf a⟩
  have h2 : ∀ a b, R b a → ρ b = ρ a := by
    intro a b h
    have : R b = R a := by funext c; exact propext ⟨fun x => tr a b c (sy _ _ h) x, fun x => tr b a c h x⟩
    show @Classical.epsilon (Fin n) ⟨b⟩ (R b) = @Classical.epsilon (Fin n) ⟨a⟩ (R a); rw [this]
  have h3 : ∀ a b, (R b a) = (ρ b = ρ a) := fun a b => propext ⟨h2 a b, fun h => by have := h1 b; rw [h] at this; exact tr _ _ _ this (sy _ _ (h1 a))⟩
  have e : fsum (fun a => fsum (fun b => if R b a then y b * y a else 0)) = fsum (fun c => fsum (fun a => if ρ a = c then y a else 0) * fsum (fun a => if ρ a = c then y a else 0)) := by
    have : (fun c => fsum (fun a => if ρ a = c then y a else 0) * fsum (fun a => if ρ a = c then y a else 0)) =
        fun c => fsum (fun a => fsum (fun b => (if ρ b = c then y b else 0) * (if ρ a = c then y a else 0))) := by
      funext c; exact (fsum_prod _ _).symm
    symm; rw [this, fsum_swap]; congr 1; funext a; rw [fsum_swap]; congr 1; funext b
    rw [fsum_single _ (ρ a) (fun c hc => by
      have : (if ρ a = c then y a else 0) = 0 := ite_eq_right (Ne.symm hc)
      rw [this]; grind)]
    have ra : (if ρ a = ρ a then y a else 0) = y a := ite_eq_left rfl
    rw [ra]; by_cases w : ρ b = ρ a
    · have : R b a := by rw [h3 a b]; exact w
      rw [ite_eq_left w, ite_eq_left this]
    · have : ¬ R b a := by rw [h3 a b]; exact w
      rw [ite_eq_right w, ite_eq_right this]; grind
  rw [e]; exact fsum_nn _ (fun c => sq_nn _)

/-- A column with exactly two entries. -/
theorem two_entries {u : Fin n → α} (h : nz u = 2) : ∃ c d, c ≠ d ∧ u c ≠ 0 ∧ u d ≠ 0 ∧ ∀ e, e ≠ c → e ≠ d → u e = 0 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have h2 := two_ne (α := α)
  have on : ∀ x : α, 1 - ind x ≠ 0 → x ≠ 0 := fun x h k => h (by rw [ind_z k]; grind)
  obtain ⟨c, hc⟩ := fsum_ne (fun d => 1 - ind (u d)) (by show nz u ≠ 0; rw [h]; exact h2)
  have hc := on _ hc
  have a : nz u = (1 - ind (u c)) + fsum (fun k => if k = c then 0 else 1 - ind (u k)) := fsum_split _ c
  rw [ind_n hc, h] at a
  obtain ⟨d, hd⟩ := fsum_ne (fun k => if k = c then 0 else 1 - ind (u k)) (by intro z; rw [z] at a; grind)
  have dc : d ≠ c := by intro j; simp only [j, ite_true] at hd; exact hd rfl
  simp only [ite_eq_right dc] at hd; have hd := on _ hd
  have b := fsum_split (fun k => if k = c then 0 else 1 - ind (u k)) d; simp only [ite_eq_right dc, ind_n hd] at b
  refine ⟨c, d, Ne.symm dc, hc, hd, fun e ec ed => ?_⟩
  have z := fsum_nn_zero (fun k => if k = d then 0 else if k = c then 0 else 1 - ind (u k)) (fun i => by
    by_cases w : i = d
    · simp [w]
    · by_cases w' : i = c
      · simp [w']
      · rw [ite_eq_right w, ite_eq_right w']; rcases ind01 (u i) with j | j <;> rw [j] <;> grind) (by grind) e
  simp only [ite_eq_right ec, ite_eq_right ed] at z
  exact Classical.byContradiction (fun k => by rw [ind_n k] at z; grind)

theorem fsum_two {f : Fin n → α} {c d : Fin n} (e : c ≠ d) (h : ∀ i, i ≠ c → i ≠ d → f i = 0) : fsum f = f c + f d := by
  rw [fsum_split f c, fsum_single _ d (fun i hi => by
    by_cases w : i = c
    · simp [w]
    · rw [ite_eq_right w]; exact h i w hi), ite_eq_right (Ne.symm e)]

/-- The class sums of the last case leave only S = −Q. -/
theorem last_alg {S u v Q E : α} (hQ : 0 < Q) (h1 : E - (u + v) * S = -(Q * S)) (le : E ≤ S * S) (h2 : (S + Q) * (u + v) = 0) (h3 : (S + u + Q) * v = 0) (h4 : 2 * S + 3 * u + 4 * v = -Q) : S = -Q := by
  have pp := OrderedRing.mul_pos hQ hQ
  apply Classical.byContradiction; intro no
  have uv : u + v = 0 := (nzd _ _ h2).resolve_left (by intro j; exact no (by grind))
  have uv : u = -v := by grind
  rw [uv] at h1 h3 h4
  have e : 0 ≤ S * S + Q * S := by grind
  rcases nzd _ _ h3 with j | j
  · have : v = S + Q := by grind
    rw [this] at h4
    have : 3 * S = -2 * Q := by grind
    have : (3 * S) * (3 * S) + 3 * (Q * (3 * S)) = -2 * (Q * Q) := by rw [this]; grind
    grind
  · rw [j] at h4
    have : 2 * S = -Q := by grind
    have : (2 * S) * (2 * S) + 2 * (Q * (2 * S)) = -(Q * Q) := by rw [this]; grind
    grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- All real parts at least 1 on both sides, and some q_a = 1: impossible. -/
theorem Nf.no_one (f : Nf k s s' q N q' X) (h1 : ∀ a, 1 ≤ q a) (h1' : ∀ d, 1 ≤ q' d) {a : Fin n} (ha : q a = 1) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have kp := f.kp
  have nz' : ∀ d, q' d ≠ 0 := fun d j => by have := h1' d; rw [j] at this; grind
  have eq := f.m.h.eqn f.g' a; have mn := f.m.h.many kp f.m.h'.sg (a := a) (by rw [ha]; grind)
  obtain ⟨w, hw, e⟩ := f.m.h.wh a
  rw [ha] at eq e
  have r2 : nz (fun d => N d a) = 2 + 2 * w := by grind
  have w0 : 0 ≤ w := by
    apply Classical.byContradiction; intro j
    have := hw.lt (⟨0, 0, by grind⟩ : Wh (0 : α)) (by grind); grind
  have kw : 2 * (k * w) ≤ 1 := by
    have := OrderedRing.mul_nonneg (Std.le_of_lt kp) (OrderedRing.sq_nonneg (a := fsum (fun d => N d a) + 1)); rw [r2] at eq; grind
  by_cases k1 : k < 1
  · -- any two units share a row with a, so the signs split the units into two sides
    have wt : ∀ b, a ≠ b → 1 ≤ -(s a b * s b a) * (q a * q b - s a b * q b - s b a * q a) := by
      intro b e; have g := f.g a b e; have hb := h1 b; rw [ha]
      rcases pm (f.m.h.sg a b e) with u | u <;> rcases pm (f.m.h.sg b a (Ne.symm e)) with v | v <;> rw [u, v] at g ⊢ <;> grind
    have tri : ∀ b c, a ≠ b → a ≠ c → b ≠ c → s b c * s c b = -((s a b * s b a) * (s a c * s c a)) := by
      intro b c e e' e''
      obtain ⟨d, x, y, z⟩ := f.m.h.share kp e e' (by have := wt b e; have := wt c e'; rw [ha] at *; grind)
      exact f.m.h.tri e e' e'' x y z
    let ε : Fin n → α := fun b => if b = a then 1 else -(s a b * s b a)
    refine f.m.no_split (ε := ε) ?_ ?_ nz' a
    · intro b; show (if b = a then 1 else -(s a b * s b a)) * (if b = a then 1 else -(s a b * s b a)) = 1; by_cases h : b = a
      · simp [h]; try grind
      · rw [ite_eq_right h]; have := f.m.h.sg a b (Ne.symm h); have := f.m.h.sg b a h
        have : -(s a b * s b a) * -(s a b * s b a) = (s a b * s a b) * (s b a * s b a) := by grind
        rw [this]; grind
    · intro b c e
      show _ = 1 - (if b = a then 1 else -(s a b * s b a)) * (if c = a then 1 else -(s a c * s c a))
      by_cases hb : b = a
      · have hc : c ≠ a := fun j => e (by rw [hb, j])
        rw [ite_eq_left hb, ite_eq_right hc, hb]; have := f.g a c (Ne.symm hc); grind
      · by_cases hc : c = a
        · rw [ite_eq_right hb, ite_eq_left hc, hc]; have := f.g a b (Ne.symm hb); grind
        · rw [ite_eq_right hb, ite_eq_right hc]; have := tri b c (Ne.symm hb) (Ne.symm hc) e; have := f.g b c e; grind
  · -- k = 1 and two entries ±1
    have w00 : w = 0 := by
      apply Classical.byContradiction; intro j
      have := hw.pos (by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ k - 1 by grind) (show 0 ≤ w by grind); grind
    rw [w00] at r2
    have r2 : nz (fun d => N d a) = 2 := by grind
    have k1 : k = 1 := by grind
    obtain ⟨c, d, e, uc, ud, rest⟩ := two_entries r2
    have pc := f.m.h.pull c a uc; have pd := f.m.h.pull d a ud
    rw [fsum_two e (fun i i1 i2 => by rw [ite_eq_right i1, rest i i1 i2]; grind)] at pc
    rw [fsum_two e (fun i i1 i2 => by rw [ite_eq_right i2, rest i i1 i2]; grind)] at pd
    simp only [ite_true, ite_eq_right e, ite_eq_right (Ne.symm e), ha] at pc pd
    have z := f.m.h.z a; rw [fsum_two e (fun i i1 i2 => by rw [rest i i1 i2]; grind), ha] at z
    have g := f.g' c d e; have qc := h1' c; have qd := h1' d
    have wl := f.m.h'.wle kp e; have wl' := f.m.h'.wle kp (Ne.symm e)
    have s1 := f.m.h'.sg c d e; have s2 := f.m.h'.sg d c (Ne.symm e)
    rcases pm s1 with u | u <;> rcases pm s2 with v | v <;> rw [u, v] at g wl wl' <;> rw [v] at pc <;> rw [u] at pd
    · have n1 : N d a = -1 := by grind
      have n2 : N c a = -1 := by grind
      rw [n1, n2] at z; grind
    · have n1 : N d a = 1 := by grind
      have n2 : N c a = -1 := by grind
      rw [n1, n2] at z; have : q' c = q' d + 1 := by grind
      rw [this, k1] at wl wl'; grind
    · have n1 : N d a = -1 := by grind
      have n2 : N c a = 1 := by grind
      rw [n1, n2] at z; have : q' d = q' c + 1 := by grind
      rw [this, k1] at wl wl'; grind
    · grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

theorem opp {x y : α} (h : x * x = 1) (h' : x * y = -1) : y = -x := by
  have : (x * x) * y = x * (x * y) := by grind
  rw [h, h'] at this; grind

open Classical in
/-- 1 where q_a = c, else 0. -/
noncomputable def ic (c : α) (q : Fin n → α) (a : Fin n) : α := if q a = c then 1 else 0

/-- The shape of the last case: real parts 2, 3, 4; 2 beats 3 and 4, 3 beats 4; (+,+) only between two 2s; "one beats the other" is an equivalence on the 2s. -/
structure Cls (s : Fin n → Fin n → α) (q : Fin n → α) : Prop where
  sg : ∀ a b, a ≠ b → s a b * s a b = 1
  val : ∀ a, q a = 2 ∨ q a = 3 ∨ q a = 4
  beat : ∀ b c, q b ≠ 2 → q c = 2 → s c b = 1 ∧ s b c = -1
  b34 : ∀ b c, q b = 3 → q c = 4 → s b c = 1
  anti : ∀ a b, a ≠ b → q a ≠ 2 → s a b = -(s b a)
  two : ∀ a b, a ≠ b → (s a b = 1 ∧ s b a = 1) ∨ s a b * s b a = -1
  tr : ∀ x y z, (x = y ∨ (q x = 2 ∧ q y = 2 ∧ s x y * s y x = -1)) → (y = z ∨ (q y = 2 ∧ q z = 2 ∧ s y z * s z y = -1)) → (x = z ∨ (q x = 2 ∧ q z = 2 ∧ s x z * s z x = -1))

theorem Cls.cases (C : Cls s q) (a : Fin n) : (q a = 2 ∧ ic 2 q a = 1 ∧ ic 3 q a = 0 ∧ ic 4 q a = 0) ∨ (q a = 3 ∧ ic 2 q a = 0 ∧ ic 3 q a = 1 ∧ ic 4 q a = 0) ∨
    (q a = 4 ∧ ic 2 q a = 0 ∧ ic 3 q a = 0 ∧ ic 4 q a = 1) := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have n32 : (3 : α) ≠ 2 := by grind
  have n42 : (4 : α) ≠ 2 := by grind
  have n43 : (4 : α) ≠ 3 := by grind
  unfold ic
  rcases C.val a with h | h | h <;> rw [h]
  · left; exact ⟨rfl, ite_eq_left rfl, ite_eq_right (Ne.symm n32), ite_eq_right (Ne.symm n42)⟩
  · right; left; exact ⟨rfl, ite_eq_right n32, ite_eq_left rfl, ite_eq_right (Ne.symm n43)⟩
  · right; right; exact ⟨rfl, ite_eq_right n42, ite_eq_right n43, ite_eq_left rfl⟩

theorem Cls.ne2 (C : Cls s q) {a : Fin n} (h : ic 2 q a = 0) : q a ≠ 2 := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  intro j; rcases C.cases a with ⟨_, w, _⟩ | ⟨w, _⟩ | ⟨w, _⟩
  · rw [h] at w; grind
  · rw [j] at w; grind
  · rw [j] at w; grind

/-- A weighted pull: units of the class w cancel among themselves, and the others pull with a known sign p. -/
theorem Side.cancel (m : Side k s s' q N q') (d : Fin n) (w p : Fin n → α)
    (h0 : ∀ b a, b ≠ a → s' b a * (N b d * (w a * N a d)) - (p b * N b d) * (w a * N a d) = -(s' a b * (N a d * (w b * N b d)) - (p a * N a d) * (w b * N b d))) (h1 : ∀ a, p a * w a = 0) :
    fsum (fun a => p a * N a d) * fsum (fun a => w a * N a d) = -(q d * fsum (fun a => w a * N a d)) := by
  rw [← m.wsum d w]
  have o := fsum_off (fun b a => (p b * N b d) * (w a * N a d)); rw [fsum_prod (fun b => p b * N b d) (fun a => w a * N a d)] at o
  rw [show fsum (fun a => (p a * N a d) * (w a * N a d)) = 0 from fsum_zero _ (fun a => by have := h1 a; grind)] at o
  have an := fsum_anti (fun b a => s' b a * (N b d * (w a * N a d)) - (p b * N b d) * (w a * N a d)) h0
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else s' b a * (N b d * (w a * N a d)) - (p b * N b d) * (w a * N a d))) =
      fsum (fun a => fsum (fun b => if b = a then 0 else s' b a * (N b d * (w a * N a d)))) + (-1) * fsum (fun a => fsum (fun b => if b = a then 0 else (p b * N b d) * (w a * N a d))) := by
    rw [← fsum_mul, ← fsum_add]; congr 1; funext a; rw [← fsum_mul, ← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; grind
  rw [an, o] at e; grind

theorem fsum_ic2 (y z x : Fin n → α) : fsum (fun a => (y a + z a) * x a) = fsum (fun a => y a * x a) + fsum (fun a => z a * x a) := by
  rw [← fsum_add]; congr 1; funext a; grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- Pulls on q ≥ 3: (S + Q)(u + v) = 0. -/
theorem Cls.sum2 (C : Cls s q) (m : Dat k s s' q N q' X) (d : Fin n) :
    (fsum (fun a => ic 2 q a * X a d) + q' d) * (fsum (fun a => ic 3 q a * X a d) + fsum (fun a => ic 4 q a * X a d)) = 0 := by
  have p := m.h'.cancel d (fun a => ic 3 q a + ic 4 q a) (ic 2 q) (fun b a e => by
    rcases C.cases a with ⟨qa, a2, a3, a4⟩ | ⟨qa, a2, a3, a4⟩ | ⟨qa, a2, a3, a4⟩ <;> rcases C.cases b with ⟨qb, b2, b3, b4⟩ | ⟨qb, b2, b3, b4⟩ | ⟨qb, b2, b3, b4⟩ <;>
      simp only [a2, a3, a4, b2, b3, b4] <;>
      first
      | (rw [C.anti b a e (C.ne2 b2)]; grind)
      | (rw [(C.beat b a (C.ne2 b2) qa).1]; grind)
      | (rw [(C.beat a b (C.ne2 a2) qb).1]; grind)
      | grind) (fun a => by rcases C.cases a with ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ <;> rw [a2, a3, a4] <;> grind)
  rw [fsum_ic2] at p; grind

/-- Pulls on q = 4: (S + u + Q) v = 0. -/
theorem Cls.sum3 (C : Cls s q) (m : Dat k s s' q N q' X) (d : Fin n) :
    (fsum (fun a => ic 2 q a * X a d) + fsum (fun a => ic 3 q a * X a d) + q' d) * fsum (fun a => ic 4 q a * X a d) = 0 := by
  have p := m.h'.cancel d (ic 4 q) (fun a => ic 2 q a + ic 3 q a) (fun b a e => by
    rcases C.cases a with ⟨qa, a2, a3, a4⟩ | ⟨qa, a2, a3, a4⟩ | ⟨qa, a2, a3, a4⟩ <;> rcases C.cases b with ⟨qb, b2, b3, b4⟩ | ⟨qb, b2, b3, b4⟩ | ⟨qb, b2, b3, b4⟩ <;>
      simp only [a2, a3, a4, b2, b3, b4] <;>
      first
      | (rw [C.b34 a b qa qb]; grind)
      | (rw [C.b34 b a qb qa]; grind)
      | (rw [(C.beat b a (C.ne2 b2) qa).1]; grind)
      | (rw [(C.beat a b (C.ne2 a2) qb).1]; grind)
      | (rw [C.anti b a e (C.ne2 b2)]; grind)
      | grind) (fun a => by rcases C.cases a with ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ <;> simp only [a2, a3, a4] <;> grind)
  rw [fsum_ic2] at p; grind

/-- (0) in classes: 2S + 3u + 4v = −Q. -/
theorem Cls.sum0 (C : Cls s q) (m : Dat k s s' q N q' X) (d : Fin n) :
    2 * fsum (fun a => ic 2 q a * X a d) + 3 * fsum (fun a => ic 3 q a * X a d) + 4 * fsum (fun a => ic 4 q a * X a d) = -(q' d) := by
  have z := m.h'.z d
  have : (fun a => X a d * q a) = fun a => 2 * (ic 2 q a * X a d) + 3 * (ic 3 q a * X a d) + 4 * (ic 4 q a * X a d) := by
    funext a; rcases C.cases a with ⟨h, a2, a3, a4⟩ | ⟨h, a2, a3, a4⟩ | ⟨h, a2, a3, a4⟩ <;> rw [h, a2, a3, a4] <;> grind
  rw [this, fsum_add, fsum_add, fsum_mul, fsum_mul, fsum_mul] at z; exact z
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- The pairs of 2s, with their signs. -/
noncomputable def pr2 (s : Fin n → Fin n → α) (q x : Fin n → α) : α := fsum (fun a => fsum (fun b => if b = a then 0 else s b a * ((ic 2 q b * x b) * (ic 2 q a * x a))))

/-- Pulls on q = 2: E − (u + v)S = −QS. -/
theorem Cls.sum1 (C : Cls s q) (m : Dat k s s' q N q' X) (d : Fin n) :
    pr2 s q (fun a => X a d) - (fsum (fun a => ic 3 q a * X a d) + fsum (fun a => ic 4 q a * X a d)) * fsum (fun a => ic 2 q a * X a d) = -(q' d * fsum (fun a => ic 2 q a * X a d)) := by
  rw [← m.h'.wsum d (ic 2 q), ← fsum_ic2]
  have o := fsum_off (fun b a => ((ic 3 q b + ic 4 q b) * X b d) * (ic 2 q a * X a d)); rw [fsum_prod (fun b => (ic 3 q b + ic 4 q b) * X b d) (fun a => ic 2 q a * X a d)] at o
  rw [show fsum (fun a => ((ic 3 q a + ic 4 q a) * X a d) * (ic 2 q a * X a d)) = 0 from fsum_zero _ (fun a => by
    rcases C.cases a with ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ <;> rw [a2, a3, a4] <;> grind)] at o
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else s b a * (X b d * (ic 2 q a * X a d)))) =
      pr2 s q (fun a => X a d) + (-1) * fsum (fun a => fsum (fun b => if b = a then 0 else ((ic 3 q b + ic 4 q b) * X b d) * (ic 2 q a * X a d))) := by
    unfold pr2; rw [← fsum_mul, ← fsum_add]; congr 1; funext a; rw [← fsum_mul, ← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      rcases C.cases a with ⟨qa, a2, _⟩ | ⟨_, a2, _⟩ | ⟨_, a2, _⟩
      · rcases C.cases b with ⟨_, b2, b3, b4⟩ | ⟨_, b2, b3, b4⟩ | ⟨_, b2, b3, b4⟩
        · rw [b2, b3, b4]; grind
        · rw [(C.beat b a (C.ne2 b2) qa).2, b2, b3, b4]; grind
        · rw [(C.beat b a (C.ne2 b2) qa).2, b2, b3, b4]; grind
      · rw [a2]; grind
      · rw [a2]; grind
  rw [e, o]; grind

open Classical in
/-- E ≤ S², as what is missing is a sum of squares over the classes. -/
theorem Cls.sumle (C : Cls s q) (x : Fin n → α) : pr2 s q x ≤ fsum (fun a => ic 2 q a * x a) * fsum (fun a => ic 2 q a * x a) := by
  obtain ⟨R, hR⟩ : ∃ R : Fin n → Fin n → Prop, ∀ x y, R x y ↔ (x = y ∨ (q x = 2 ∧ q y = 2 ∧ s x y * s y x = -1)) := ⟨_, fun _ _ => Iff.rfl⟩
  have rr : ∀ a, R a a := fun a => (hR a a).mpr (Or.inl rfl)
  have c := fsum_class R rr (fun a b h => (hR b a).mpr (by
    rcases (hR a b).mp h with h | ⟨h1, h2, h3⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1, by grind⟩)) (fun x y z h h' => (hR x z).mpr (C.tr x y z ((hR x y).mp h) ((hR y z).mp h'))) (fun a => ic 2 q a * x a)
  have t := fsum_turned (fun b a => s b a * ((ic 2 q b * x b) * (ic 2 q a * x a)))
  have o := fsum_off (fun b a => (ic 2 q b * x b) * (ic 2 q a * x a)); rw [fsum_prod (fun b => ic 2 q b * x b) (fun a => ic 2 q a * x a)] at o
  have o' := fsum_off (fun b a => if R b a then (ic 2 q b * x b) * (ic 2 q a * x a) else 0)
  have dg : (fun a => if R a a then (ic 2 q a * x a) * (ic 2 q a * x a) else 0) = fun a => (ic 2 q a * x a) * (ic 2 q a * x a) := by funext a; exact ite_eq_left (rr a)
  rw [dg] at o'
  have e : fsum (fun a => fsum (fun b => if b = a then 0 else s b a * ((ic 2 q b * x b) * (ic 2 q a * x a)))) + fsum (fun a => fsum (fun b => if b = a then 0 else s a b * ((ic 2 q a * x a) * (ic 2 q b * x b)))) =
      2 * fsum (fun a => fsum (fun b => if b = a then 0 else (ic 2 q b * x b) * (ic 2 q a * x a))) +
      (-2) * fsum (fun a => fsum (fun b => if b = a then 0 else (if R b a then (ic 2 q b * x b) * (ic 2 q a * x a) else 0))) := by
    rw [← fsum_mul, ← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext a; rw [← fsum_mul, ← fsum_mul, ← fsum_add, ← fsum_add]; congr 1; funext b; by_cases h : b = a
    · simp [h]; try grind
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]
      rcases C.cases a with ⟨qa, a2, _⟩ | ⟨_, a2, _⟩ | ⟨_, a2, _⟩
      · rcases C.cases b with ⟨qb, b2, _⟩ | ⟨_, b2, _⟩ | ⟨_, b2, _⟩
        · rcases C.two b a h with ⟨g1, g2⟩ | g
          · have r : ¬ R b a := by
              intro r; have r := (((hR b a).mp r).resolve_left h).2.2; rw [g1, g2] at r
              have l01 := OrderedRing.zero_lt_one (R := α); grind
            rw [ite_eq_right r, g1, g2]; grind
          · have r : R b a := (hR b a).mpr (Or.inr ⟨qb, qa, g⟩)
            rw [ite_eq_left r, opp (C.sg b a h) g]; grind
        · rw [b2]; split <;> grind
        · rw [b2]; split <;> grind
      · rw [a2]; split <;> grind
      · rw [a2]; split <;> grind
  rw [t, o, o'] at e
  show fsum (fun a => fsum (fun b => if b = a then 0 else s b a * ((ic 2 q b * x b) * (ic 2 q a * x a)))) ≤ _
  generalize fsum (fun a => fsum (fun b => if b = a then 0 else s b a * ((ic 2 q b * x b) * (ic 2 q a * x a)))) = E at *
  generalize fsum (fun a => fsum (fun b => if R b a then (ic 2 q b * x b) * (ic 2 q a * x a) else 0)) = F at *
  generalize fsum (fun a => (ic 2 q a * x a) * (ic 2 q a * x a)) = G at *
  generalize fsum (fun a => ic 2 q a * x a) = S at *
  grind
end zeros
end AN

namespace AN
section zeros
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
variable {n : Nat} {k : α} {s s' : Fin n → Fin n → α} {q q' : Fin n → α} {N X : Fin n → Fin n → α}
open Lean.Grind

/-- All real parts at least 2 on one side and at least 1 on the other: impossible. -/
theorem Nf.no_two (f : Nf k s s' q N q' X) (h2 : ∀ a, 2 ≤ q a) (h1' : ∀ d, 1 ≤ q' d) (b₀ : Fin n) : False := by
  have l01 := OrderedRing.zero_lt_one (R := α)
  have t2 := two_ne (α := α)
  have kp := f.kp
  have nz' : ∀ d, q' d ≠ 0 := fun d j => by have := h1' d; rw [j] at this; grind
  have w2 : Wh (2 : α) := by have := (Wh.one (α := α)).add Wh.one; have e : (1 : α) + 1 = 2 := by grind
                             rwa [e] at this
  have three : ∀ a, q a ≠ 2 → 3 ≤ q a := fun a h => by have := w2.lt (f.m.h.wq a) (by have := h2 a; grind); grind
  -- a pair (+,+) has q = 2 twice
  have even : ∀ a b, a ≠ b → s a b = 1 → s b a = 1 → q a = 2 ∧ q b = 2 := by
    intro a b e u v
    have w := f.m.h.wt kp e; rw [u, v] at w; have qa := h2 a; have qb := h2 b
    have a1 : q a = 2 := Classical.byContradiction (fun j => by
      have := three a j; have := OrderedRing.mul_nonneg (show 0 ≤ q a - 3 by grind) (show 0 ≤ q b - 1 by grind); grind)
    have b1 : q b = 2 := Classical.byContradiction (fun j => by
      have := three b j; have := OrderedRing.mul_nonneg (show 0 ≤ q b - 3 by grind) (show 0 ≤ q a - 1 by grind); grind)
    exact ⟨a1, b1⟩
  -- there is one
  have ex : ∃ a b, a ≠ b ∧ s a b = 1 ∧ s b a = 1 := by
    apply Classical.byContradiction; intro no
    refine f.m.no_split (ε := fun _ => 1) (fun _ => by grind) ?_ nz' b₀
    intro a b e; have g := f.g a b e
    rcases pm (f.m.h.sg a b e) with u | u <;> rcases pm (f.m.h.sg b a (Ne.symm e)) with v | v
    · exact absurd ⟨a, b, e, u, v⟩ no
    · rw [u, v]; grind
    · rw [u, v]; grind
    · rw [u, v] at g; grind
  obtain ⟨a, _, e, u, v⟩ := ex
  have qa := (even _ _ e u v).1
  have k2 : k ≤ 2 := by
    apply Classical.byContradiction; intro j
    have eq := f.m.h.eqn f.g' a; have mn := f.m.h.many kp f.m.h'.sg (a := a) (by rw [qa]; exact t2)
    obtain ⟨w, hw, e⟩ := f.m.h.wh a; rw [qa] at eq e
    have r3 : nz (fun d => N d a) = 3 + 2 * w := by grind
    have w1 := hw.pos (by grind)
    have := OrderedRing.mul_nonneg (Std.le_of_lt kp) (OrderedRing.sq_nonneg (a := fsum (fun d => N d a) + 2))
    have := OrderedRing.mul_nonneg (Std.le_of_lt kp) (show 0 ≤ w - 1 by grind)
    rw [r3] at eq; grind
  -- a unit with q ≥ 3 is beaten by all with q = 2, and is 3 or 4; 3 beats 4
  have dec : ∀ x y, x ≠ y → ¬ (s x y = 1 ∧ s y x = 1) → (s x y = 1 ∧ s y x = -1) ∨ (s x y = -1 ∧ s y x = 1) := by
    intro x y e no; have g := f.g x y e
    rcases pm (f.m.h.sg x y e) with u | u <;> rcases pm (f.m.h.sg y x (Ne.symm e)) with v | v
    · exact absurd ⟨u, v⟩ no
    · exact Or.inl ⟨u, v⟩
    · exact Or.inr ⟨u, v⟩
    · rw [u, v] at g; grind
  have beat : ∀ b c, q b ≠ 2 → q c = 2 → s c b = 1 ∧ s b c = -1 ∧ q b ≤ 4 := by
    intro b c hb hc
    have e : c ≠ b := fun j => hb (by rw [← j]; exact hc)
    have b3 := three b hb
    have wl := f.m.h.wle kp e; have wl' := f.m.h.wle kp (Ne.symm e)
    rcases dec c b e (fun j => hb (even c b e j.1 j.2).2) with ⟨u, v⟩ | ⟨u, v⟩
    · rw [u, v, hc] at wl'; exact ⟨u, v, by grind⟩
    · rw [u, v, hc] at wl'; grind
  have q34 : ∀ b, q b ≠ 2 → q b = 3 ∨ q b = 4 := by
    intro b hb; have b3 := three b hb; have b4 := (beat b a hb qa).2.2
    by_cases j : q b = 3
    · exact Or.inl j
    · have w3 : Wh (3 : α) := by have := w2.add Wh.one; have e : (2 : α) + 1 = 3 := by grind
                                 rwa [e] at this
      have := w3.lt (f.m.h.wq b) (by grind); right; grind
  have b34 : ∀ b c, q b = 3 → q c = 4 → s b c = 1 := by
    intro b c hb hc
    have e : b ≠ c := fun j => by rw [j, hc] at hb; grind
    rcases dec b c e (fun j => by have := (even b c e j.1 j.2).1; rw [hb] at this; grind) with ⟨u, v⟩ | ⟨u, v⟩
    · exact u
    · have wl := f.m.h.wle kp (Ne.symm e); rw [u, v, hb, hc] at wl; grind
  -- "one beats the other" is an equivalence among the units with q = 2
  have Rt : ∀ x y z, (x = y ∨ (q x = 2 ∧ q y = 2 ∧ s x y * s y x = -1)) → (y = z ∨ (q y = 2 ∧ q z = 2 ∧ s y z * s z y = -1)) → (x = z ∨ (q x = 2 ∧ q z = 2 ∧ s x z * s z x = -1)) := by
    intro x y z h h'
    rcases h with h | ⟨hx, hy, h⟩
    · rw [h]; exact h'
    rcases h' with h' | ⟨_, hz, h'⟩
    · rw [← h']; exact Or.inr ⟨hx, hy, h⟩
    by_cases xz : x = z
    · exact Or.inl xz
    have xy : y ≠ x := fun j => by have := f.m.h.sg x z xz; rw [j] at h h'; have : s x x * s x x = -1 := h; have := sq_nn (s x x); grind
    have yz : y ≠ z := fun j => by rw [j] at h'; have := sq_nn (s z z); grind
    have t : s y x * s x y = -1 := by grind
    obtain ⟨d, a1, a2, a3⟩ := f.m.h.share kp xy yz (by
      rw [t, h', hx, hy, hz]
      rw [opp (f.m.h.sg y x xy) t, opp (f.m.h.sg y z yz) h']; grind)
    have := f.m.h.tri xy yz xz a1 a2 a3
    rw [t, h'] at this; exact Or.inr ⟨hx, hz, by rw [this]; grind⟩
  have C : Cls s q := by
    refine ⟨f.m.h.sg, ?_, fun b c hb hc => ⟨(beat b c hb hc).1, (beat b c hb hc).2.1⟩, b34, ?_, ?_, Rt⟩
    · intro a; by_cases j : q a = 2
      · exact Or.inl j
      · exact Or.inr (q34 a j)
    · intro a b e ha
      rcases dec a b e (fun j => ha (even a b e j.1 j.2).1) with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1, g2] <;> grind
    · intro a b e; by_cases j : s a b = 1 ∧ s b a = 1
      · exact Or.inl j
      · right; rcases dec a b e j with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1, g2] <;> grind
  have p := f.m.perp (fun a => q a - ic 2 q a) (fun d => by
    have fin := last_alg (show 0 < q' d by have := h1' d; grind) (C.sum1 f.m d) (C.sumle _) (C.sum2 f.m d) (C.sum3 f.m d) (C.sum0 f.m d)
    have : (fun a => (q a - ic 2 q a) * X a d) = fun a => X a d * q a + (-1) * (ic 2 q a * X a d) := by funext a; grind
    rw [this, fsum_add, fsum_mul, f.m.h'.z d, fin]; grind) b₀
  rcases C.cases b₀ with ⟨h, a2, _⟩ | ⟨h, a2, _⟩ | ⟨h, a2, _⟩ <;> rw [h, a2] at p <;> grind
end zeros
end AN
