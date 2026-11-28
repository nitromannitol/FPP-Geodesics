/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B10Below
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Left

/-!
# Every interior ray has a ray of the convex class below it: the reference sector
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.B10

theorem ae_exists_below (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hB05 : GapSetAux.IdealCutStmt P)
    (hA21 : GapSetAux.CompareStmt P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (μ : PlaneNorm) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {V : Config → Set (ℕ → ℤ × ℤ)} (hV : VHyp P Ga Gb V) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ h ∈ rays ω x, EndsCCW (Ga ω x) h (Gb ω x) →
      ∃ w ∈ V ω, Coalesce w h ∨ EndsCCW (Ga ω x) w h := by
  have haD : a ∈ slopeSet P := hab.1
  have hbD : b ∈ slopeSet P := hab.2.1
  obtain ⟨qU, rE, FU, FE, hFU, hFE, hqU, hrE⟩ :=
    exists_rotated_reference_families P haD hrot
  have hsect : SlopeCCW qU rE a := by
    have h := slopeCCW_rot3_rot2_self_of_supporting (hsupp haD)
    have e3 : qU = quarterRotateSlope (quarterRotateSlope (quarterRotateSlope a)) := by
      ext x
      simp only [quarterRotateSlope, ContinuousLinearMap.comp_apply,
        AhlbergHoffman.A2.PartA.planeRotL_apply]
      exact hqU x
    have e2 : rE = quarterRotateSlope (quarterRotateSlope a) := by
      ext x
      simp only [quarterRotateSlope, ContinuousLinearMap.comp_apply,
        AhlbergHoffman.A2.PartA.planeRotL_apply]
      exact hrE x
    rw [e3, e2]
    exact h
  have hqUD : qU ∈ slopeSet P := ⟨FU, hFU⟩
  have hau : a ≠ qU := fun h => (AhlbergHoffman.A2.PartA.slopeCCW_pairwise_ne hsect).2.2 h.symm
  have hrot' : SlopeCCW rE a qU := hsect.rotate
  have hgap : ∀ r ∈ slopeSet P, ¬ SlopeCCW a r b := hab.2.2.2
  rcases gap_endpoint_before_reference hab hqUD (hsupp haD) (hsupp hbD) (hsupp hqUD)
    hau with hbq | hbq
  · subst hbq
    have hE := hA21 hFE hGa hGb
    exact ae_exists_below_core P hP hB05 hA21 hqU hgap hsect
      ⟨hGa, hGb, hGb, hFE, by filter_upwards [hE] with ω h x; exact (h x).2 hrot',
        by filter_upwards [hE] with ω h x; exact (h x).2 hrot',
        Filter.Eventually.of_forall fun ω x => Or.inl rfl⟩ hV
  · have hE1 := hA21 hFE hGa hFU
    have hE2 := hA21 hFE hGa hGb
    have hE3 := hA21 hGa hGb hFU
    exact ae_exists_below_core P hP hB05 hA21 hqU hgap hsect
      ⟨hGa, hGb, hFU, hFE, by filter_upwards [hE1] with ω h x; exact (h x).2 hrot',
        by filter_upwards [hE2] with ω h x; exact (h x).2 (GapSetAux.slopeCCW_chain_outer hrot' hbq),
        by filter_upwards [hE3] with ω h x; exact Or.inr ((h x).2 hbq)⟩ hV

end AhlbergHoffman.A2.PartB.B10
