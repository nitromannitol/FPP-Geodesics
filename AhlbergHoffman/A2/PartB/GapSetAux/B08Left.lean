/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B08Core
public import AhlbergHoffman.A2.PartB.GapSetAux.Reference
public import AhlbergHoffman.A2.PartB.GapSetAux.SlopeSector
public import AhlbergHoffman.Statements.IsSupporting

/-!
# Inward prefix density at the lower end of a gap
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.GapSetAux

theorem slopeCCW_chain_outer {e a b u : Plane →L[ℝ] ℝ} (h1 : SlopeCCW e a u)
    (h2 : SlopeCCW a b u) : SlopeCCW e a b := by
  obtain ⟨he, ha, hu, o1⟩ := h1
  obtain ⟨_, hb, _, o2⟩ := h2
  refine ⟨he, ha, hb, ?_⟩
  rcases o1 with o1 | o1 | o1 <;> rcases o2 with o2 | o2 | o2 <;>
  first
  | (exfalso; order)
  | (left; constructor <;> order)
  | (right; left; constructor <;> order)
  | (right; right; constructor <;> order)

/-- Inward prefix density at `G_a`, from the ideal cut, the comparison lemma, the quarter-turn
symmetry of the slope set and the supporting property of slopes. -/
theorem ae_gap_approach_left (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hB05 : IdealCutStmt P) (hA21 : CompareStmt P)
    (hrot : ∀ s : Plane →L[ℝ] ℝ, s ∈ slopeSet P →
      ∃ s' ∈ slopeSet P, ∀ x : Plane, s' x = s (planeRot x))
    (μ : PlaneNorm) (hsupp : slopeSet P ⊆ {r | IsSupporting μ r})
    (hRc : ∀ (ω : Config) (x : ℤ × ℤ), IsCompact (rays ω x))
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (x : ℤ × ℤ) (m : ℕ), ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧
        AgreeUpTo g (Ga ω x) m := by
  have haD : a ∈ slopeSet P := hab.1
  have hbD : b ∈ slopeSet P := hab.2.1
  obtain ⟨qU, rE, FU, FE, hFU, hFE, hqU, hrE⟩ := exists_rotated_reference_families P haD hrot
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
  rcases gap_endpoint_before_reference hab hqUD (hsupp haD) (hsupp hbD) (hsupp hqUD) hau with
    hbq | hbq
  · subst hbq
    have hE := hA21 hFE hGa hGb
    exact ae_gap_approach_left_core P hP hB05 hA21 hRc hqU hgap hGa hGb hGb hFE hsect
      (by filter_upwards [hE] with ω h x; exact (h x).2 hrot')
      (by filter_upwards [hE] with ω h x; exact (h x).2 hrot')
      (Filter.Eventually.of_forall fun ω x => Or.inl rfl)
  · have hE1 := hA21 hFE hGa hFU
    have hE2 := hA21 hFE hGa hGb
    have hE3 := hA21 hGa hGb hFU
    exact ae_gap_approach_left_core P hP hB05 hA21 hRc hqU hgap hGa hGb hFU hFE hsect
      (by filter_upwards [hE1] with ω h x; exact (h x).2 hrot')
      (by filter_upwards [hE2] with ω h x; exact (h x).2 (slopeCCW_chain_outer hrot' hbq))
      (by filter_upwards [hE3] with ω h x; exact Or.inr ((h x).2 hbq))

end AhlbergHoffman.A2.PartB.GapSetAux
