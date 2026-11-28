/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.GapMassEnds
public import AhlbergHoffman.A2.PartD.Route.GapMassMeasure
public import AhlbergHoffman.A2.PartD.Route.CutMassMeasurable
public import AhlbergHoffman.A2.PartD.Route.MetricEventMeasurable

/-!
# The expected gap mass and the cut order on rays of a gap
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- **Cut order versus the order of `𝒪_J`**:
under A2, for a component `J = (a, b)`, canonical `G_a, G_b` and the canonical cut family `G_{-a}`, almost
surely, no ray of `𝒪_J` (at any root) has the end of `G_{-a}`, and for rays `g, g'` of `𝒪_J` (at any
roots) the cut order at `end(G_{-a}(0))` is the order of `𝒪_J` read from `G_a`:
`end(g) ⪯ end(g') ↔ end(g) = end(g') ∨ (G_a, g, g')` in strict counterclockwise order. Argument: the slopes
`-a, a, b` are in counterclockwise order with `b` in the open half-circle after `a` (`J` lies in a corner arc,
and `D` is `D₄`-symmetric), so by the correspondence between the order of slopes and the order of ends the ends
`G_{-a}, G_a, g, g', G_b` are in cyclic counterclockwise order. -/
theorem ae_endsLE_iff_endsCCW_of_mem_gap_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a)) :
    ∀ᵐ ω ∂P, ∀ (x x' : ℤ × ℤ) (g g' : ℕ → ℤ × ℤ), g ∈ rays ω x → EndsCCW (Ga ω x) g (Gb ω x) →
      g' ∈ rays ω x' → EndsCCW (Ga ω x') g' (Gb ω x') →
        ¬ Coalesce g (Gm ω 0) ∧
          (EndsLE (Gm ω 0) g g' ↔ Coalesce g g' ∨ EndsCCW (Ga ω x) g g') := by
  filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1, hGa.1.2.2.2,
    hGb.1.2.2.2, hGm.1.2.2.2, ae_endsCCW_neg_gap P hP hab hGa hGb hGm] with
    ω hmet hra hrb hrm hca hcb hcm hcyc x x' g g' hg hgC hg' hg'C
  have rz : ∀ {h : ℕ → ℤ × ℤ} {v : ℤ × ℤ}, h ∈ rays ω v → h ∈ rays ω (h 0) := fun h => by
    have := h.1
    rw [this]
    exact h
  have hMAB : EndsCCW (Gm ω 0) (Ga ω x) (Gb ω x) :=
    (PartA.endsCCW_congr_coalesce hmet (rz (hrm x)) (rz (hrm 0)) (PartA.coalesce_symmetric (hcm 0 x))).1
      (hcyc x)
  have hg'C' : EndsCCW (Ga ω x) g' (Gb ω x) :=
    (gapMassEnds_congr3 hmet (rz (hrb x')) (rz (hrb x)) (hcb x' x)).1
      ((gapMassEnds_congr1 hmet (rz (hra x')) (rz (hra x)) (hca x' x)).1 hg'C)
  exact gapMassEnds_main hmet (rz (hrm 0)) (rz (hra x)) (rz hg) (rz hg') hMAB hgC hg'C'

private theorem gapMass_measurable_coord {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (x : ℤ × ℤ) (k : ℕ) : Measurable fun ω => G ω x k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hG)

private theorem gapMass_aemeasurable_cutMass (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u))
    {Gc : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGc : Measurable Gc) {h : Config → ℕ → ℤ × ℤ}
    (hh : Measurable h) :
    AEMeasurable (fun ω => cutMass (M ω 0) ω 0 (Gc ω 0) (h ω)) P := by
  have hD := measurable_cutMass_indicator_metric M hM (gapMass_measurable_coord hGc) 0
  have hcomp := hD.comp (measurable_id.prodMk hh)
  refine hcomp.aemeasurable.congr ?_
  filter_upwards [ae_isMetricConfig P hP] with ω hω
  have : (ω, h ω) ∈ {p : Config × (ℕ → ℤ × ℤ) | IsMetricConfig p.1} := hω
  simp [Set.indicator_of_mem this]

/-- **The mean mass of a gap**, with the positivity of the mass of a nonempty `𝒪_J(u)` (`splitMeasure_gap_pos_proof`)
as a hypothesis. -/
theorem integral_cutMass_gap_of
    (hD31 : ∀ {ω : Config}, IsMetricConfig ω → ∀ {u : ℤ × ℤ} {m : ProbabilityMeasure (ℕ → ℤ × ℤ)},
      IsSplitMeasure ω u m → ∀ {E L U : ℕ → ℤ × ℤ}, E ∈ rays ω u → L ∈ rays ω u → U ∈ rays ω u →
        EndsCCW E L U → ∀ {g : ℕ → ℤ × ℤ}, g ∈ rays ω u → EndsCCW L g U →
          0 < m {g' | g' ∈ rays ω u ∧ EndsCCW L g' U})
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (hM : ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u)) :
    (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) - ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P =
        ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P ∧
      0 < ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P := by
  have hmGa : Measurable fun ω => Ga ω 0 :=
    measurable_pi_iff.mpr (gapMass_measurable_coord hGa.1.1 0)
  have hmGb : Measurable fun ω => Gb ω 0 :=
    measurable_pi_iff.mpr (gapMass_measurable_coord hGb.1.1 0)
  have hmGm : Measurable fun ω => Gm ω 0 :=
    measurable_pi_iff.mpr (gapMass_measurable_coord hGm.1.1 0)
  have hcyc := ae_endsCCW_neg_gap P hP hab hGa hGb hGm
  have hgood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ Gm ω 0 ∈ rays ω 0 ∧ Ga ω 0 ∈ rays ω 0 ∧
      Gb ω 0 ∈ rays ω 0 ∧ EndsCCW (Gm ω 0) (Ga ω 0) (Gb ω 0) := by
    filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1, hcyc] with
      ω h1 h2 h3 h4 h5
    exact ⟨h1, h4 0, h2 0, h3 0, h5 0⟩
  -- the three cut masses
  have hA := gapMass_aemeasurable_cutMass P hP M hM hGm.1.1 hmGa
  have hX := gapMass_aemeasurable_cutMass P hP M hM hGb.1.1 hmGm
  have hY := gapMass_aemeasurable_cutMass P hP M hM hGm.1.1 hmGm
  have hl_eq : ∀ᵐ ω ∂P, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) =
      1 - cutMass (M ω 0) ω 0 (Gb ω 0) (Gm ω 0) + cutMass (M ω 0) ω 0 (Gm ω 0) (Gm ω 0) := by
    filter_upwards [hgood] with ω ⟨hω, hE, hL, hU, hc⟩
    refine gapMassM_cutMassLT_eq_sub hω (hM ω hω 0) hE hU ?_
    intro h
    exact gapMassEnds_ne13 hω (gapMassSets_rz hE) (gapMassSets_rz hU) hc
      ((PartB.Ideal.coalesce_iff_eq_of_mem_rays hω hE hU).2 h.symm)
  have hl_meas : AEMeasurable (fun ω => cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0)) P := by
    have h1 : AEMeasurable (fun ω => 1 - cutMass (M ω 0) ω 0 (Gb ω 0) (Gm ω 0) +
        cutMass (M ω 0) ω 0 (Gm ω 0) (Gm ω 0)) P :=
      ((aemeasurable_const (b := (1 : ℝ))).sub hX).add hY
    refine h1.congr ?_
    filter_upwards [hl_eq] with ω h
    exact h.symm
  have ho_eq : ∀ᵐ ω ∂P, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) =
      cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) - cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) := by
    filter_upwards [hgood] with ω ⟨hω, hE, hL, hU, hc⟩
    rw [gapMassM_cutMassLT_eq_add hω (M ω 0) hE hL hU hc]
    ring
  have ho_meas : AEMeasurable
      (fun ω => ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ)) P := by
    refine (hl_meas.sub hA).congr ?_
    filter_upwards [ho_eq] with ω h
    exact h.symm
  have hl_int : Integrable (fun ω => cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0)) P := by
    refine Integrable.of_bound hl_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    unfold cutMassLT
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast ProbabilityMeasure.apply_le_one _ _
  have ha_int : Integrable (fun ω => cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0)) P := by
    refine Integrable.of_bound hA.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (cutMass_nonneg _ _ _ _ _)]
    exact cutMass_le_one _ _ _ _ _
  have hint : ∫ ω, ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) ∂P =
      (∫ ω, cutMassLT (M ω 0) ω 0 (Gm ω 0) (Gb ω 0) ∂P) -
        ∫ ω, cutMass (M ω 0) ω 0 (Gm ω 0) (Ga ω 0) ∂P := by
    rw [integral_congr_ae ho_eq, integral_sub hl_int ha_int]
  refine ⟨hint.symm, ?_⟩
  have ho_int : Integrable
      (fun ω => ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ)) P := by
    refine Integrable.of_bound ho_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast ProbabilityMeasure.apply_le_one _ _
  have hpos : ∀ᵐ ω ∂P, 0 < ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ) := by
    filter_upwards [hgood, hne] with ω ⟨hω, hE, hL, hU, hc⟩ hn
    obtain ⟨g, hg, hgc⟩ := hn 0
    exact_mod_cast hD31 hω (hM ω hω 0) hE hL hU hc hg hgc
  rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ω => NNReal.coe_nonneg _) ho_int]
  by_contra hcon
  have hz : P (Function.support
      (fun ω => ((M ω 0 {g | g ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) g (Gb ω 0)} : ℝ≥0) : ℝ))) = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hcon)
  have hnull := measure_eq_zero_iff_ae_notMem.1 hz
  obtain ⟨ω, h1, h2⟩ := (hpos.and hnull).exists
  exact h2 (Function.mem_support.2 h1.ne')

end AhlbergHoffman.A2.PartD
