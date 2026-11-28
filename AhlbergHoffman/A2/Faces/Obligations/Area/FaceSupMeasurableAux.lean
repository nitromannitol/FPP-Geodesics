/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of line integrals in the environment (auxiliary for `measurable_faceSup`)

Part II, Section 5.1. The bond integral `∫₀¹ f(t) g'(t) dt` of two interpolated potentials
on a bond is a measurable function of the five real parameters `(f x, f y, g x, g y, D)`
(parametric integral of a function that is measurable jointly, using the measurability of the derivative
of a jointly continuous family); hence the bond integrals, loop integrals and list sums are measurable in
the environment when the potentials and the passage times are.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- The bond interpolation is jointly continuous in its parameters and the completed fraction. -/
theorem faceSupMeas_continuous_bondPath :
    Continuous fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ =>
      bondPath q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2 := by
  unfold bondPath
  fun_prop

/-- The bond integral is a measurable function of `(f x, f y, g x, g y, D)`. -/
theorem faceSupMeas_measurable_bondParam :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ∫ t in (0 : ℝ)..1, bondPath p.1 p.2.1 p.2.2.2.2 t *
        deriv (bondPath p.2.2.1 p.2.2.2.1 p.2.2.2.2) t := by
  have hderiv : Measurable fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ =>
      deriv (bondPath q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) q.2 :=
    measurable_deriv_with_param
      (f := fun (a : ℝ × ℝ × ℝ × ℝ × ℝ) (t : ℝ) => bondPath a.2.2.1 a.2.2.2.1 a.2.2.2.2 t)
      faceSupMeas_continuous_bondPath
  have hpath : Measurable fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ =>
      bondPath q.1.1 q.1.2.1 q.1.2.2.2.2 q.2 := by
    unfold bondPath
    fun_prop
  have hF : StronglyMeasurable fun q : (ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ =>
      bondPath q.1.1 q.1.2.1 q.1.2.2.2.2 q.2 *
        deriv (bondPath q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) q.2 :=
    (hpath.mul hderiv).stronglyMeasurable
  have := (hF.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  simpa only [intervalIntegral.integral_of_le (zero_le_one' ℝ)] using this

/-- The bond integral of environment-dependent potentials that are measurable at each site is
measurable in the environment. -/
theorem faceSupMeas_measurable_bondIntegral (f g : Config → ℤ × ℤ → ℝ)
    (hf : ∀ x, Measurable fun ω => f ω x) (hg : ∀ x, Measurable fun ω => g ω x) (x y : ℤ × ℤ) :
    Measurable fun ω => bondIntegral ω (f ω) (g ω) x y := by
  have hm : Measurable fun ω : Config =>
      (f ω x, f ω y, g ω x, g ω y, (passageTime ω x y : ℝ)) :=
    (hf x).prodMk ((hf y).prodMk ((hg x).prodMk ((hg y).prodMk
      (Shape.measurable_passageTime_real x y))))
  exact faceSupMeas_measurable_bondParam.comp hm

/-- A finite sum of measurable functions, indexed by a list, is measurable. -/
theorem faceSupMeas_measurable_list_sum {α ι : Type*} [MeasurableSpace α] (F : ι → α → ℝ)
    (hF : ∀ i, Measurable (F i)) (l : List ι) :
    Measurable fun a => (l.map fun i => F i a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF i).add ih

/-- The closed integral along a fixed closed walk is measurable in the environment. -/
theorem faceSupMeas_measurable_loopIntegral (f g : Config → ℤ × ℤ → ℝ)
    (hf : ∀ x, Measurable fun ω => f ω x) (hg : ∀ x, Measurable fun ω => g ω x)
    (W : List (ℤ × ℤ)) : Measurable fun ω => loopIntegral ω (f ω) (g ω) W := by
  unfold loopIntegral
  exact faceSupMeas_measurable_list_sum
    (fun (p : (ℤ × ℤ) × (ℤ × ℤ)) ω => bondIntegral ω (f ω) (g ω) p.1 p.2)
    (fun p => faceSupMeas_measurable_bondIntegral f g hf hg p.1 p.2) _

/-- The list sum of a mapped list is the sum over cyclically adjacent pairs of the loop integrals. -/
theorem faceSupMeas_listSum_map {ι : Type*} (ω : Config) (fs : ι → ℤ × ℤ → ℝ) (l : List ι)
    (W : List (ℤ × ℤ)) :
    listSum ω (l.map fs) W =
      ((l.zip (l.rotate 1)).map fun p => loopIntegral ω (fs p.1) (fs p.2) W).sum := by
  unfold listSum
  rw [← List.map_rotate, List.zip_map, List.map_map]
  rfl

/-- List sums over a fixed list of indices are measurable in the environment when the potentials are
measurable at each site (the sibling statement `measurable_listSum`, proved here
directly). -/
theorem faceSupMeas_measurable_listSum {ι : Type*} (fs : ι → Config → ℤ × ℤ → ℝ)
    (hfs : ∀ i x, Measurable fun ω => fs i ω x) (l : List ι) (W : List (ℤ × ℤ)) :
    Measurable fun ω => listSum ω (l.map fun i => fs i ω) W := by
  have h : (fun ω : Config => listSum ω (l.map fun i => fs i ω) W) = fun ω =>
      ((l.zip (l.rotate 1)).map fun p => loopIntegral ω (fs p.1 ω) (fs p.2 ω) W).sum :=
    funext fun ω => faceSupMeas_listSum_map ω (fun i => fs i ω) l W
  rw [h]
  exact faceSupMeas_measurable_list_sum
    (fun (p : ι × ι) ω => loopIntegral ω (fs p.1 ω) (fs p.2 ω) W)
    (fun p => faceSupMeas_measurable_loopIntegral (fs p.1) (fs p.2) (hfs p.1) (hfs p.2) W) _

end AhlbergHoffman.A2.Faces
