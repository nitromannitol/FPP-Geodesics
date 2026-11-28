/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxMeasurable
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartA.CocycleShapeAux
public import AhlbergHoffman.A2.Core

/-!
# Rational sublevel classes of line values

The five certificates for the class of interior rays whose line value is below a rational threshold: it is Borel,
covariant under all lattice shifts, constant on coalescing rays, contained in the interior, and order convex.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_sublevel_certificates
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Z2 → ℕ → Z2}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (w : Z2) (positive upper : Bool) (q : ℚ)
    (hmono : ∀ᵐ ω ∂P, ∀ (x : Z2) (g h : ℕ → Z2),
      theoremCInterior Ga Gb ω g → theoremCInterior Ga Gb ω h → EndsCCW (Ga ω x) g h →
        theoremCLineValue ω g w positive upper ≤ theoremCLineValue ω h w positive upper) :
    let V := theoremCSublevel Ga Gb w positive upper q
    MeasurableSet {p : Config × (ℕ → Z2) | p.2 ∈ V p.1} ∧
    (∀ᵐ ω ∂P, ∀ z (g : ℕ → Z2), g ∈ V (latticeShift z ω) ↔ (fun k => g k + z) ∈ V ω) ∧
    (∀ᵐ ω ∂P, ∀ g h : ℕ → Z2, g ∈ rays ω (g 0) → h ∈ rays ω (h 0) → Coalesce g h →
      (g ∈ V ω ↔ h ∈ V ω)) ∧
    (∀ᵐ ω ∂P, ∀ g ∈ V ω, g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0))) ∧
    (∀ᵐ ω ∂P, ∀ g₁ ∈ V ω, ∀ g₂ ∈ V ω, ∀ g : ℕ → Z2, g ∈ rays ω (g 0) →
      EndsCCW (Ga ω (g 0)) g₁ g → EndsCCW (Ga ω (g 0)) g g₂ → g ∈ V ω) := by
  intro V
  have hmet := ae_isMetricConfig P hP
  have hU := ae_uniformShape_of_assumptionA2 P hP hμ
  have hself : ∀ {ω : Config} {g : ℕ → Z2} {x : Z2}, g ∈ rays ω x → g ∈ rays ω (g 0) :=
    fun hg => ⟨rfl, hg.2⟩
  refine ⟨?_, ?_, ?_, Filter.Eventually.of_forall fun ω g hg => hg.1, ?_⟩
  · have hval := (theoremC_busemann_and_line_data.2.2.1 w positive upper)
    have hends := measurableSet_endsCCW (measurable_family_eval hGa.1.1)
      (measurable_snd (α := Config)) (measurable_family_eval hGb.1.1)
    exact (measurableSet_isRay.inter hends).inter
      (measurableSet_lt hval measurable_const)
  · filter_upwards [hmet, hU, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.1, hGb.1.2.2.1]
      with ω hω hUω hAr hBr hAcov hBcov
    intro z g
    have hshift : (g ∈ rays (latticeShift z ω) (g 0) ∧
        EndsCCW (Ga (latticeShift z ω) (g 0)) g (Gb (latticeShift z ω) (g 0))) ↔
        ((fun k => g k + z) ∈ rays ω (g 0 + z) ∧
          EndsCCW (Ga ω (g 0 + z)) (fun k => g k + z) (Gb ω (g 0 + z))) := by
      rw [theoremC_mem_rays_latticeShift_iff]
      refine and_congr_right fun hgz => ?_
      rw [hAcov, hBcov]
      have := theoremC_endsCCW_shift_iff hω (z := z) (hAr (g 0 + z)) (hBr (g 0 + z)) hgz
      simpa only [add_sub_cancel_right] using this
    constructor
    · rintro ⟨hint, hv⟩
      have hi := hshift.1 hint
      refine ⟨hi, ?_⟩
      have hv' : theoremCLineValue (latticeShift z ω) g w positive upper < (q : ℝ) := hv
      rwa [theoremC_lineValue_shift hUω hi.1.2] at hv'
    · rintro ⟨hint, hv⟩
      have hi := hshift.2 hint
      refine ⟨hi, ?_⟩
      rwa [theoremC_lineValue_shift hUω hint.1.2]
  · filter_upwards [hmet, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2]
      with ω hω hAr hBr hAc hBc
    have hdir : ∀ g h : ℕ → Z2, g ∈ rays ω (g 0) → h ∈ rays ω (h 0) → Coalesce g h →
        EndsCCW (Ga ω (g 0)) g (Gb ω (g 0)) → EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) := by
      intro g h hg hh hc he
      exact endsCCW_of_coalesce (Glue.isRay_planar hω.1 (hAr (g 0)).2)
        (Glue.isRay_planar hω.1 hg.2) (Glue.isRay_planar hω.1 (hBr (g 0)).2)
        (Glue.isRay_planar hω.1 (hAr (h 0)).2) (Glue.isRay_planar hω.1 hh.2)
        (Glue.isRay_planar hω.1 (hBr (h 0)).2) (hAc _ _) hc (hBc _ _) he
    intro g h hg hh hc
    have hsymm : Coalesce h g := by
      obtain ⟨i, j, hij⟩ := hc
      exact ⟨j, i, fun k => (hij k).symm⟩
    have hval := theoremC_busemann_and_line_data.2.2.2 ω g h hg.2 hh.2 hc w positive upper
    constructor
    · rintro ⟨⟨_, he⟩, hv⟩
      exact ⟨⟨hh, hdir g h hg hh hc he⟩, hval ▸ hv⟩
    · rintro ⟨⟨_, he⟩, hv⟩
      exact ⟨⟨hg, hdir h g hh hg hsymm he⟩, hval ▸ hv⟩
  · filter_upwards [hmet, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2, hmono]
      with ω hω hAr hBr hAc hBc hm
    intro g₁ _ g₂ hg₂ g hg h₁ h₂
    have hrefl : Coalesce g₂ g₂ := ⟨0, 0, fun _ => rfl⟩
    have hE : EndsCCW (Ga ω (g 0)) g₂ (Gb ω (g 0)) :=
      endsCCW_of_coalesce (Glue.isRay_planar hω.1 (hAr (g₂ 0)).2)
        (Glue.isRay_planar hω.1 hg₂.1.1.2) (Glue.isRay_planar hω.1 (hBr (g₂ 0)).2)
        (Glue.isRay_planar hω.1 (hAr (g 0)).2) (Glue.isRay_planar hω.1 hg₂.1.1.2)
        (Glue.isRay_planar hω.1 (hBr (g 0)).2) (hAc _ _) hrefl (hBc _ _) hg₂.1.2
    have hint : theoremCInterior Ga Gb ω g := ⟨hg, endsCCW_trans h₂ hE⟩
    exact ⟨hint, lt_of_le_of_lt (hm (g 0) g g₂ hint hg₂.1 h₂) hg₂.2⟩

end AhlbergHoffman.A2.PartA
