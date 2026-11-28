/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Core

/-!
# A coalescing compatible family is canonical

The common Busemann cocycle of a measurable covariant coalescing ray family is a dominated
covariant cocycle of the environment. The environmental slope lemma (as a
premise identical to its conclusion) gives a deterministic slope, so the family is canonical.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The conclusion of the environmental slope lemma (`exists_slope_of_environmental`), for a fixed law `P`. -/
def SlopeOfEnvironmental (P : Measure Config) : Prop :=
  ∀ {b : Config → ℤ × ℤ → ℤ × ℤ → ℝ},
    (∀ x y, Measurable fun ω => b ω x y) →
    (∀ᵐ ω ∂P, ∀ z x y, b (latticeShift z ω) x y = b ω (x + z) (y + z)) →
    (∀ᵐ ω ∂P, IsCocycle (b ω)) → (∀ᵐ ω ∂P, IsDominated ω (b ω)) →
    ∃ r : Plane →L[ℝ] ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun z : ℤ × ℤ => |b ω 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite
        (𝓝 0)) ∧
      ∀ z : ℤ × ℤ, ∫ ω, b ω 0 z ∂P = r (toPlane z)

/-- A measurable covariant coalescing family of rays is canonical for some slope. -/
theorem exists_isCanonicalFamily_of_coalescing
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hA12 : SlopeOfEnvironmental P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hcov : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ,
      G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hcoal : ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, Coalesce (G ω x) (G ω y)) :
    ∃ s, IsCanonicalFamily P G s := by
  have hE := isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hgood : ∀ᵐ ω ∂P, (∀ x, G ω x ∈ rays ω x) ∧ ∀ x y, R418.Coalesce (G ω x) (G ω y) := by
    filter_upwards [hRay, hcoal] with ω h1 h2 using ⟨h1, h2⟩
  have hBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (R418.familyBusemann G ω) := by
    filter_upwards [hgood] with ω h using R418.isBusemann_familyBusemann h.1 h.2
  have hTm : ∀ x n, Measurable fun ω => (passageTime ω x (G ω 0 n) : ℝ) := by
    intro x n
    have hU : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real x v
    exact hU.comp (measurable_id.prodMk
      ((measurable_pi_apply n).comp ((measurable_pi_apply 0).comp hG)))
  have hm : ∀ x y, AEMeasurable (fun ω => R418.familyBusemann G ω x y) P := by
    intro x y
    refine aemeasurable_of_tendsto_metrizable_ae' (fun n => ((hTm x n).sub (hTm y n)).aemeasurable)
      ?_
    filter_upwards [hBus] with ω h
    exact h 0 x y
  have hcov' : ∀ z, ∀ᵐ ω ∂P, ∀ x y,
      R418.familyBusemann G (R418.envAct z ω) x y = R418.familyBusemann G ω (x + z) (y + z) := by
    intro z
    filter_upwards [hBus, hE.ae_act z hBus, hcov] with ω h1 h2 h3 x y
    refine tendsto_nhds_unique (h2 0 x y) ((h1 z (x + z) (y + z)).congr fun n => ?_)
    have h3' : G (R418.envAct z ω) 0 = fun k => G ω (0 + z) k - z := by
      rw [R418.envAct, ← latticeShift_eq_shift]; exact h3 0 z
    simp only [h3', zero_add, R418.passageTime_envAct, sub_add_cancel]
  obtain ⟨b, hbm, hbc, hbae⟩ := hE.exists_covariant_cocycle hm hcov'
  have hbBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (b ω) := by
    filter_upwards [hBus, hbae] with ω h1 h2
    rwa [h2]
  obtain ⟨r, hr, -⟩ := hA12 hbm
    (Filter.Eventually.of_forall fun ω z x y => by
      rw [latticeShift_eq_shift]; exact hbc ω z x y)
    (by filter_upwards [hbBus] with ω h using isCocycle_of_isBusemann (h 0))
    (by filter_upwards [hbBus] with ω h using isDominated_of_isBusemann (h 0))
  refine ⟨r, ⟨hG, hRay, hcov, hcoal⟩, ?_⟩
  filter_upwards [hbBus, hr] with ω h1 h2 using ⟨b ω, h1 0, h2⟩

end AhlbergHoffman.A2.PartB.Ideal
