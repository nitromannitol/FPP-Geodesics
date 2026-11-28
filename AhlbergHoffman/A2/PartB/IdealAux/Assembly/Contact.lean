/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Assembly.Canonical

/-!
# Coalescence of a compatible family with directions in one contact arc

A compatible family `G` is the family of paths of its displacement arrows `G ω x 1 - x`. The
conclusion of the contact sector lemma (as a premise identical to it, on the environment as its own stationary
extension) then gives coalescence.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The conclusion of the contact sector lemma (`ae_coalesce_of_dir_subset_contactArc`) on the environment as a
stationary extension of itself. -/
def ContactCoalescence (P : Measure Config) : Prop :=
  ∀ (μ : PlaneNorm), IsShapeNorm P μ →
    ∀ {Q : Measure Config} {τ : ℤ × ℤ → Config → Config} {π : Config → Config},
      R418.IsStationaryExtension P Q τ π →
      ∀ {d : Config → ℤ × ℤ → ℤ × ℤ}, (∀ x, Measurable fun w => d w x) →
      (∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z)) →
      (∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) →
      ∀ {r : Plane →L[ℝ] ℝ}, IsSupporting μ r →
      (∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r) →
      ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)

/-- The path of the displacement arrows of a compatible family is the family. -/
theorem arrowPath_displacement {ω : Config} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hRay : ∀ x, G ω x ∈ rays ω x)
    (hcompat : ∀ x i k, G ω (G ω x i) k = G ω x (i + k)) (x : ℤ × ℤ) :
    arrowPath (fun y => G ω y 1 - y) x = G ω x := by
  funext k
  induction k with
  | zero => exact ((hRay x).1).symm
  | succ k ih =>
    unfold arrowPath at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    have := hcompat x k 1
    simp only [add_sub_cancel, this]

/-- Coalescence of a compatible family whose directions lie in one contact arc. -/
theorem ae_coalesce_of_dir_subset_contactArc_family
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hA27 : ContactCoalescence P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hcov : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ,
      G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hcompat : ∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k))
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    (hdir : ∀ᵐ ω ∂P, ∀ x, dir (G ω x) ⊆ contactArc μ r) :
    ∀ᵐ ω ∂P, ∀ x y, Coalesce (G ω x) (G ω y) := by
  have hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hd : ∀ x, Measurable fun ω => (fun y => G ω y 1 - y) x := fun x =>
    (((measurable_pi_apply 1).comp ((measurable_pi_apply x).comp hG))).sub measurable_const
  have hdcov : ∀ᵐ ω ∂P, ∀ z x, (fun y => G (R418.envAct z ω) y 1 - y) x =
      (fun y => G ω y 1 - y) (x + z) := by
    filter_upwards [hcov] with ω h z x
    have h1 : G (R418.envAct z ω) x = fun k => G ω (x + z) k - z := by
      rw [R418.envAct, ← latticeShift_eq_shift]; exact h x z
    simp only [h1]
    abel
  have hpath : ∀ᵐ ω ∂P, ∀ x, arrowPath (fun y => G ω y 1 - y) x = G ω x := by
    filter_upwards [hRay, hcompat] with ω h1 h2 x using arrowPath_displacement h1 h2 x
  have hmain := hA27 μ hμ hE (d := fun ω y => G ω y 1 - y) hd hdcov
    (by filter_upwards [hpath, hRay] with ω h1 h2 x
        simpa only [id, h1 x] using h2 x) hr
    (by filter_upwards [hpath, hdir] with ω h1 h2 x
        simpa only [h1 x] using h2 x)
  filter_upwards [hmain, hpath] with ω h1 h2 x y
  simpa only [h2 x, h2 y] using h1 x y

end AhlbergHoffman.A2.PartB.Ideal
