/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxMeasurable
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.Core

/-!
# Sublevel classes of a covariant tail-invariant monotone label

The class of interior rays on which a covariant, tail-invariant, order-monotone Borel label is at most `q`
is measurable, covariant, tail-invariant, contained in the interior, and order convex (the five
certificates of the convex-class lemma `ae_gap_convex_class`).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2

/-- The interior rays on which the label `F` is at most `q`. -/
def labelIndepSublevel (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (F : Config → (ℕ → ℤ × ℤ) → ℝ) (q : ℝ)
    (ω : Config) : Set (ℕ → ℤ × ℤ) :=
  {g | (g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0))) ∧ F ω g ≤ q}

theorem labelIndep_sublevel_certificates
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCoalescingFamily P Ga) (hGb : IsCoalescingFamily P Gb)
    (F : Config → (ℕ → ℤ × ℤ) → ℝ)
    (hFm : Measurable (fun p : Config × (ℕ → ℤ × ℤ) => F p.1 p.2))
    (hFcov : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (h : ℕ → ℤ × ℤ), h ∈ rays (latticeShift z ω) (h 0) →
      F (latticeShift z ω) h = F ω (fun k => h k + z))
    (hFtail : ∀ᵐ ω ∂P, ∀ h h' : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) → h' ∈ rays ω (h' 0) → Coalesce h h' →
      F ω h = F ω h')
    (hmono : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
      h ∈ rays ω (h 0) → EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) → EndsCCW (Ga ω x) g h → F ω g ≤ F ω h)
    (q : ℝ) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ labelIndepSublevel Ga Gb F q p.1} ∧
    (∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ labelIndepSublevel Ga Gb F q (latticeShift z ω) ↔
      (fun k => g k + z) ∈ labelIndepSublevel Ga Gb F q ω) ∧
    (∀ᵐ ω ∂P, ∀ g h : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → h ∈ rays ω (h 0) → Coalesce g h →
      (g ∈ labelIndepSublevel Ga Gb F q ω ↔ h ∈ labelIndepSublevel Ga Gb F q ω)) ∧
    (∀ᵐ ω ∂P, ∀ g ∈ labelIndepSublevel Ga Gb F q ω,
      g ∈ rays ω (g 0) ∧ EndsCCW (Ga ω (g 0)) g (Gb ω (g 0))) ∧
    (∀ᵐ ω ∂P, ∀ g₁ ∈ labelIndepSublevel Ga Gb F q ω, ∀ g₂ ∈ labelIndepSublevel Ga Gb F q ω,
      ∀ g : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) →
      EndsCCW (Ga ω (g 0)) g₁ g → EndsCCW (Ga ω (g 0)) g g₂ → g ∈ labelIndepSublevel Ga Gb F q ω) := by
  have hmet := ae_isMetricConfig P hP
  refine ⟨?_, ?_, ?_, Filter.Eventually.of_forall fun ω g hg => hg.1, ?_⟩
  · have hends := PartA.measurableSet_endsCCW (PartA.measurable_family_eval hGa.1)
      (measurable_snd (α := Config)) (PartA.measurable_family_eval hGb.1)
    exact (PartA.measurableSet_isRay.inter hends).inter
      (measurableSet_le hFm measurable_const)
  · filter_upwards [hmet, hGa.2.1, hGb.2.1, hGa.2.2.1, hGb.2.2.1, hFcov]
      with ω hω hAr hBr hAcov hBcov hFc
    intro z g
    have hshift : (g ∈ rays (latticeShift z ω) (g 0) ∧
        EndsCCW (Ga (latticeShift z ω) (g 0)) g (Gb (latticeShift z ω) (g 0))) ↔
        ((fun k => g k + z) ∈ rays ω (g 0 + z) ∧
          EndsCCW (Ga ω (g 0 + z)) (fun k => g k + z) (Gb ω (g 0 + z))) := by
      rw [PartA.theoremC_mem_rays_latticeShift_iff]
      refine and_congr_right fun hgz => ?_
      rw [hAcov, hBcov]
      have := PartA.theoremC_endsCCW_shift_iff hω (z := z) (hAr (g 0 + z)) (hBr (g 0 + z)) hgz
      simpa only [add_sub_cancel_right] using this
    constructor
    · rintro ⟨hint, hv⟩
      refine ⟨hshift.1 hint, ?_⟩
      rwa [hFc z g hint.1] at hv
    · rintro ⟨hint, hv⟩
      refine ⟨hshift.2 hint, ?_⟩
      rwa [hFc z g (hshift.2 hint).1]
  · filter_upwards [hmet, hGa.2.1, hGb.2.1, hGa.2.2.2, hGb.2.2.2, hFtail]
      with ω hω hAr hBr hAc hBc hFt
    have hdir : ∀ g h : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → h ∈ rays ω (h 0) → Coalesce g h →
        EndsCCW (Ga ω (g 0)) g (Gb ω (g 0)) → EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) := by
      intro g h hg hh hc he
      exact PartA.endsCCW_of_coalesce (Glue.isRay_planar hω.1 (hAr (g 0)).2)
        (Glue.isRay_planar hω.1 hg.2) (Glue.isRay_planar hω.1 (hBr (g 0)).2)
        (Glue.isRay_planar hω.1 (hAr (h 0)).2) (Glue.isRay_planar hω.1 hh.2)
        (Glue.isRay_planar hω.1 (hBr (h 0)).2) (hAc _ _) hc (hBc _ _) he
    intro g h hg hh hc
    have hsymm : Coalesce h g := by
      obtain ⟨i, j, hij⟩ := hc
      exact ⟨j, i, fun k => (hij k).symm⟩
    have hval := hFt g h hg hh hc
    constructor
    · rintro ⟨⟨_, he⟩, hv⟩
      exact ⟨⟨hh, hdir g h hg hh hc he⟩, hval ▸ hv⟩
    · rintro ⟨⟨_, he⟩, hv⟩
      exact ⟨⟨hg, hdir h g hh hg hsymm he⟩, hval ▸ hv⟩
  · filter_upwards [hmet, hGa.2.1, hGb.2.1, hGa.2.2.2, hGb.2.2.2, hmono]
      with ω hω hAr hBr hAc hBc hm
    intro g₁ _ g₂ hg₂ g hg h₁ h₂
    have hrefl : Coalesce g₂ g₂ := ⟨0, 0, fun _ => rfl⟩
    have hE : EndsCCW (Ga ω (g 0)) g₂ (Gb ω (g 0)) :=
      PartA.endsCCW_of_coalesce (Glue.isRay_planar hω.1 (hAr (g₂ 0)).2)
        (Glue.isRay_planar hω.1 hg₂.1.1.2) (Glue.isRay_planar hω.1 (hBr (g₂ 0)).2)
        (Glue.isRay_planar hω.1 (hAr (g 0)).2) (Glue.isRay_planar hω.1 hg₂.1.1.2)
        (Glue.isRay_planar hω.1 (hBr (g 0)).2) (hAc _ _) hrefl (hBc _ _) hg₂.1.2
    have hint : EndsCCW (Ga ω (g 0)) g (Gb ω (g 0)) := PartA.endsCCW_trans h₂ hE
    exact ⟨⟨hg, hint⟩, (hm (g 0) g g₂ hg hint hg₂.1.1 hg₂.1.2 h₂).trans hg₂.2⟩

end AhlbergHoffman.A2.PartD
