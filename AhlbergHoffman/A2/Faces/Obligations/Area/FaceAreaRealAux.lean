/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalk
public import AhlbergHoffman.A2.Faces.Obligations.Area.CoareaPath

/-!
# Auxiliary steps for the real form of the face area

The bond-by-bond formula for the three-colour area: for potentials dominated along the bond `xy`,
the interval integral of the transition area (the height `min (...) - t₀` integrated in the offset `s`)
equals, by the coarea step and linearity of the line integral,
`∫ φa dφb - ∫ φa dφa - ∫ φd dφb + ∫ φd dφa - t₀ (J y - J x)` with `J = φb - φa`;
summed over a closed walk the last term telescopes away.

* `faceAreaReal_bond_integral`: the formula on one bond;
* `faceAreaReal_sum_bond_integral`: the sum over the steps of a closed list;
* `faceAreaReal_integral_list_sum`: integrability and integral of a list sum of functions.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open MeasureTheory Set Filter Topology

/-- The derivative of the interpolation of a potential on a bond is interval integrable. -/
theorem faceAreaReal_intervalIntegrable_deriv (ω : Config) (f : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) :
    IntervalIntegrable (deriv (stepFn ω f x y)) volume 0 1 := by
  have h := bondParts_intervalIntegrable_mul_deriv (u := fun _ : ℝ => (1 : ℝ))
    (v := stepFn ω f x y) (K := ‖(passageTime ω x y : ℝ)‖₊) continuous_const
    (bondParts_lipschitz (f x) (f y) (passageTime ω x y : ℝ)) 0 1
  simpa using h

/-- The interpolations of two potentials on the same bond have an almost everywhere additive
derivative. -/
theorem faceAreaReal_deriv_sub_ae (ω : Config) (f g : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      deriv (fun τ : ℝ => stepFn ω f x y τ - stepFn ω g x y τ) t =
        deriv (stepFn ω f x y) t - deriv (stepFn ω g x y) t := by
  obtain ⟨s₁, hs₁, hd₁⟩ := bondParts_exists_countable (f x) (f y) (passageTime ω x y : ℝ)
  obtain ⟨s₂, hs₂, hd₂⟩ := bondParts_exists_countable (g x) (g y) (passageTime ω x y : ℝ)
  filter_upwards [(hs₁.union hs₂).ae_notMem volume] with t ht
  exact deriv_sub (hd₁ t fun h => ht (Or.inl h)) (hd₂ t fun h => ht (Or.inr h))

/-- The derivative of the interpolation of a dominated potential integrates to the difference of the
endpoint values. -/
theorem faceAreaReal_integral_deriv (ω : Config) (f : ℤ × ℤ → ℝ) (x y : ℤ × ℤ)
    (hf : |f x - f y| ≤ (passageTime ω x y : ℝ)) :
    ∫ t in (0 : ℝ)..1, deriv (stepFn ω f x y) t = f y - f x := by
  obtain ⟨s, hs, hd⟩ := bondParts_exists_countable (f x) (f y) (passageTime ω x y : ℝ)
  have hl := bondParts_lipschitz (f x) (f y) (passageTime ω x y : ℝ)
  have h := integral_eq_of_hasDerivAt_off_countable_of_le (stepFn ω f x y)
    (deriv (stepFn ω f x y)) zero_le_one hs hl.continuous.continuousOn
    (fun t ht => (hd t ht.2).hasDerivAt) (faceAreaReal_intervalIntegrable_deriv ω f x y)
  rw [h, stepFn_zero hf, stepFn_one hf]

/-- One bond of the transition area: the interval integral in the offset `s` is the linear
combination of the line integrals `∫ φa dφb`, `∫ φa dφa`, `∫ φd dφb`, `∫ φd dφa`, minus the
cutoff term. -/
theorem faceAreaReal_bond_integral (ω : Config) (φa φb φd : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) (t₀ : ℝ)
    (ha : |φa x - φa y| ≤ (passageTime ω x y : ℝ)) (hb : |φb x - φb y| ≤ (passageTime ω x y : ℝ))
    (hd : |φd x - φd y| ≤ (passageTime ω x y : ℝ)) :
    ∫ s in (φb x - φa x)..(φb y - φa y),
        ((if φb x - φa x ≤ φb y - φa y then min (φa x - φd x) (φb y - φd y - s)
          else min (φb x - φd x - s) (φa y - φd y)) - t₀) =
      bondIntegral ω φa φb x y - bondIntegral ω φa φa x y - bondIntegral ω φd φb x y +
        bondIntegral ω φd φa x y - t₀ * ((φb y - φa y) - (φb x - φa x)) := by
  rw [← integral_stepFn_cutoff_eq ω φa φb φd x y t₀ ha hb hd]
  have lip : ∀ φ : ℤ × ℤ → ℝ,
      LipschitzWith ‖(passageTime ω x y : ℝ)‖₊ (stepFn ω φ x y) :=
    fun φ => bondParts_lipschitz (φ x) (φ y) (passageTime ω x y : ℝ)
  have iM : ∀ u v : ℤ × ℤ → ℝ, IntervalIntegrable
      (fun τ => stepFn ω u x y τ * deriv (stepFn ω v x y) τ) volume 0 1 :=
    fun u v => bondParts_intervalIntegrable_mul_deriv (lip u).continuous (lip v) 0 1
  have iC : ∀ (c : ℝ) (v : ℤ × ℤ → ℝ), IntervalIntegrable
      (fun τ => c * deriv (stepFn ω v x y) τ) volume 0 1 :=
    fun c v => bondParts_intervalIntegrable_mul_deriv (u := fun _ => c) continuous_const (lip v) 0 1
  have hae := faceAreaReal_deriv_sub_ae ω φb φa x y
  rw [intervalIntegral.integral_congr_ae (g := fun τ =>
    (((((stepFn ω φa x y τ * deriv (stepFn ω φb x y) τ -
          stepFn ω φa x y τ * deriv (stepFn ω φa x y) τ) -
        stepFn ω φd x y τ * deriv (stepFn ω φb x y) τ) +
        stepFn ω φd x y τ * deriv (stepFn ω φa x y) τ) -
        t₀ * deriv (stepFn ω φb x y) τ) + t₀ * deriv (stepFn ω φa x y) τ))
    (by
      filter_upwards [hae] with τ hτ _
      rw [hτ]
      ring)]
  rw [intervalIntegral.integral_add
      ((((((iM φa φb).sub (iM φa φa)).sub (iM φd φb)).add (iM φd φa)).sub (iC t₀ φb)))
      (iC t₀ φa),
    intervalIntegral.integral_sub
      ((((iM φa φb).sub (iM φa φa)).sub (iM φd φb)).add (iM φd φa)) (iC t₀ φb),
    intervalIntegral.integral_add (((iM φa φb).sub (iM φa φa)).sub (iM φd φb)) (iM φd φa),
    intervalIntegral.integral_sub ((iM φa φb).sub (iM φa φa)) (iM φd φb),
    intervalIntegral.integral_sub (iM φa φb) (iM φa φa), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, faceAreaReal_integral_deriv ω φb x y hb,
    faceAreaReal_integral_deriv ω φa x y ha]
  unfold bondIntegral
  ring

/-- The increments of a function along the steps of a closed list telescope. -/
theorem faceAreaReal_telescope {α : Type*} (G : α → ℝ) (W : List α) :
    ((W.zip (W.rotate 1)).map fun p => G p.2 - G p.1).sum = 0 := by
  have hsub : ∀ P : List (α × α), (P.map fun p => G p.2 - G p.1).sum =
      (P.map fun p => G p.2).sum - (P.map fun p => G p.1).sum := by
    intro P
    induction P with
    | nil => simp
    | cons q P ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hfst : (W.zip (W.rotate 1)).map Prod.fst = W := List.map_fst_zip (by simp)
  have hsnd : (W.zip (W.rotate 1)).map Prod.snd = W.rotate 1 := List.map_snd_zip (by simp)
  have hperm : ((W.rotate 1).map G).sum = (W.map G).sum :=
    ((List.rotate_perm W 1).map G).sum_eq
  have h2 : ((W.zip (W.rotate 1)).map fun p => G p.2) = (W.rotate 1).map G := by
    have := congrArg (List.map G) hsnd
    rw [List.map_map] at this
    exact this
  have h1 : ((W.zip (W.rotate 1)).map fun p => G p.1) = W.map G := by
    have := congrArg (List.map G) hfst
    rw [List.map_map] at this
    exact this
  rw [hsub, h1, h2, hperm]
  ring

/-- The sum over the steps of a closed list of the transition integrals is the combination of the
closed line integrals; the cutoff term telescopes away. -/
theorem faceAreaReal_sum_bond_integral (ω : Config) (φa φb φd : ℤ × ℤ → ℝ) (W : List (ℤ × ℤ))
    (t₀ : ℝ)
    (ha : ∀ p ∈ W.zip (W.rotate 1), |φa p.1 - φa p.2| ≤ (passageTime ω p.1 p.2 : ℝ))
    (hb : ∀ p ∈ W.zip (W.rotate 1), |φb p.1 - φb p.2| ≤ (passageTime ω p.1 p.2 : ℝ))
    (hd : ∀ p ∈ W.zip (W.rotate 1), |φd p.1 - φd p.2| ≤ (passageTime ω p.1 p.2 : ℝ)) :
    ((W.zip (W.rotate 1)).map fun p =>
      ∫ s in (φb p.1 - φa p.1)..(φb p.2 - φa p.2),
        ((if φb p.1 - φa p.1 ≤ φb p.2 - φa p.2 then min (φa p.1 - φd p.1) (φb p.2 - φd p.2 - s)
          else min (φb p.1 - φd p.1 - s) (φa p.2 - φd p.2)) - t₀)).sum =
      loopIntegral ω φa φb W - loopIntegral ω φa φa W - loopIntegral ω φd φb W +
        loopIntegral ω φd φa W := by
  have hmap := fun p (hp : p ∈ W.zip (W.rotate 1)) =>
    faceAreaReal_bond_integral ω φa φb φd p.1 p.2 t₀ (ha p hp) (hb p hp) (hd p hp)
  rw [List.map_congr_left hmap]
  have hlin : ∀ P : List ((ℤ × ℤ) × (ℤ × ℤ)),
      (P.map fun p => bondIntegral ω φa φb p.1 p.2 - bondIntegral ω φa φa p.1 p.2 -
        bondIntegral ω φd φb p.1 p.2 + bondIntegral ω φd φa p.1 p.2 -
          t₀ * ((φb p.2 - φa p.2) - (φb p.1 - φa p.1))).sum =
        (P.map fun p => bondIntegral ω φa φb p.1 p.2).sum -
          (P.map fun p => bondIntegral ω φa φa p.1 p.2).sum -
          (P.map fun p => bondIntegral ω φd φb p.1 p.2).sum +
          (P.map fun p => bondIntegral ω φd φa p.1 p.2).sum -
          t₀ * (P.map fun p => (φb p.2 - φa p.2) - (φb p.1 - φa p.1)).sum := by
    intro P
    induction P with
    | nil => simp
    | cons q P ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hlin, faceAreaReal_telescope (fun w => φb w - φa w) W]
  unfold loopIntegral
  ring

/-- Integrability and integral of a list sum of functions. -/
theorem faceAreaReal_integral_list_sum {α : Type*} {μ : Measure (ℝ × ℝ)} (P : List α)
    (f : α → ℝ × ℝ → ℝ) (hf : ∀ q ∈ P, Integrable (f q) μ) :
    Integrable (fun p => (P.map fun q => f q p).sum) μ ∧
      ∫ p, (P.map fun q => f q p).sum ∂μ = (P.map fun q => ∫ p, f q p ∂μ).sum := by
  induction P with
  | nil => simp
  | cons q P ih =>
    have h1 := hf q (by simp)
    obtain ⟨h2, h3⟩ := ih (fun r hr => hf r (by simp [hr]))
    simp only [List.map_cons, List.sum_cons]
    exact ⟨h1.add h2, by rw [integral_add h1 h2, h3]⟩

end AhlbergHoffman.A2.Faces
