/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Shape.RootsAux
public import AhlbergHoffman.R418.Rayb.Cocycle
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Measurable Busemann functions of canonical families on an extension -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Calibration

theorem measurable_familyBusemann {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : Measurable G) (x y : ℤ × ℤ) :
    Measurable (fun ω => R418.familyBusemann G ω x y) := by
  have hT : ∀ x n, Measurable (fun ω => (passageTime ω x (G ω 0 n) : ℝ)) := by
    intro x n
    have hm : Measurable (fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z => Shape.measurable_passageTime_real x z
    exact hm.comp (measurable_id.prodMk ((measurable_pi_apply n).comp
      ((measurable_pi_apply 0).comp hG)))
  exact (StronglyMeasurable.limUnder (fun n =>
    ((hT x n).sub (hT y n)).stronglyMeasurable)).measurable

theorem exists_busemann_on_extension {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) :
    ∃ b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ,
      (∀ x y, Measurable fun w => b w x y) ∧
      (∀ w z x y, b (τ z w) x y = b w (x + z) (y + z)) ∧
      ∀ᵐ w ∂Q, (∀ x, IsBusemann (π w) (G (π w) x) (b w)) ∧
        Tendsto (fun z => |b w 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  let b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ := fun w => R418.familyBusemann G (π w)
  have hbus : ∀ᵐ w ∂Q, ∀ x, IsBusemann (π w) (G (π w) x) (b w) := by
    filter_upwards [hE.ae_factor hG.1.2.1, hE.ae_factor hG.1.2.2.2] with w hr hc x
    exact R418.isBusemann_familyBusemann hr hc x
  have hcov : ∀ z, ∀ᵐ w ∂Q, ∀ x y, b (τ z w) x y = b w (x + z) (y + z) := by
    intro z
    filter_upwards [hbus, hE.ae_act z hbus, hE.ae_factor hG.1.2.2.1] with w hb ht hc x y
    have hpath : G (π (τ z w)) 0 = fun n => G (π w) z n - z := by
      rw [hE.factor_act, ← latticeShift_apply_eq_envAct]
      simpa only [zero_add] using hc 0 z
    exact tendsto_nhds_unique (ht 0 x y) ((hb z (x + z) (y + z)).congr fun n => by
      simp only [hpath, hE.passageTime_factor_act, sub_add_cancel])
  obtain ⟨b', hbm, hbc, hbe⟩ := hE.exists_covariant_cocycle
    (fun x y => ((measurable_familyBusemann hG.1.1 x y).comp hE.measurable_factor).aemeasurable)
    hcov
  refine ⟨b', hbm, hbc, ?_⟩
  filter_upwards [hbus, hbe, hE.ae_factor hG.2] with w hb he hlin
  rw [he]
  refine ⟨hb, ?_⟩
  obtain ⟨B, hB, hlin⟩ := hlin
  rwa [R418.isBusemann_unique hB (hb 0)] at hlin

end AhlbergHoffman.A2.PartC.Calibration
