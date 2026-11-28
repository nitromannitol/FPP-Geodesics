/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.SelectedBusemann
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.EndpointSequences
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Ranked

/-! # Measurable ordered Busemann data and its integrable variation length -/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The measurable all-root selection produces an ordered
cocycle table and an integrable cumulative-variation length. The inputs are the
canonical families and the facts in `GapFacts`. -/
theorem exists_measurable_ranked_data
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hfacts : GapFacts P Ga Gb)
    (hnonempty : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g}) :
    ∃ σ : Config → ℕ → Ray, ∃ C : Config → ℕ → Cocycle,
    ∃ Ba Bb : Config → Cocycle, ∃ L : Config → ℝ,
      (∀ n, Measurable (fun ω => σ ω n)) ∧
      (∀ n x y, Measurable (fun ω => C ω n x y)) ∧
      (∀ x y, Measurable (fun ω => Ba ω x y)) ∧
      (∀ x y, Measurable (fun ω => Bb ω x y)) ∧
      (∀ z ω, Set.range (fun n k => σ (latticeShift z ω) n k + z) = Set.range (σ ω)) ∧
      Measurable L ∧ Integrable L P ∧
      (∫ ω, L ω ∂P) ≤ 4 * ∑' e : EdgeIndex,
        edgeCoeff e * ∫ ω, (passageTime ω e.1 (edgeHead e) : ℝ) ∂P ∧
      (∀ ω, L ω = indexedVariationParam
        (withEndpoints 0 2 (fun n => endRank (Ga ω 0) (σ ω) (σ ω n)))
        (withEndpoints (Ba ω) (Bb ω) (C ω)) 0 2) ∧
      ∀ᵐ ω ∂P,
        (∀ n, Interior Ga Gb ω (σ ω n 0) (σ ω n)) ∧
        (∀ x g, Interior Ga Gb ω x g → ∀ m,
          ∃ n, σ ω n 0 = x ∧ AgreeUpTo (σ ω n) g m) ∧
        (∀ n, IsBusemann ω (σ ω n) (C ω n)) ∧
        (∀ x, IsBusemann ω (Ga ω x) (Ba ω)) ∧
        (∀ x, IsBusemann ω (Gb ω x) (Bb ω)) ∧
        (∀ n, 0 < endRank (Ga ω 0) (σ ω) (σ ω n)) ∧
        ∃ F : ℝ → Cocycle,
          (∀ n, F (withEndpoints 0 2 (fun i => endRank (Ga ω 0) (σ ω) (σ ω i)) n) =
            withEndpoints (Ba ω) (Bb ω) (C ω) n) ∧
          (∀ t ∈ Set.range (withEndpoints 0 2 (fun i => endRank (Ga ω 0) (σ ω) (σ ω i))),
            Additive (F t) ∧ IsDominated ω (F t)) ∧
          ∀ x y, eVariationOn (fun t => F t x y)
            (Set.range (withEndpoints 0 2 (fun i => endRank (Ga ω 0) (σ ω) (σ ω i)))) ≤
              ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
  obtain ⟨σ, hσm, hσcov, hσ⟩ :=
    exists_measurable_covariant_interiorSelections P hP hGa hGb hfacts hnonempty
  obtain ⟨C, hCm, hC⟩ := exists_measurable_selected_busemann P hσm
    (hσ.mono fun _ h n => (h.1 n).1)
  obtain ⟨Ba, hBam, hBa, _⟩ := exists_measurable_canonical_busemann P hP.ergodic.1 hGa
  obtain ⟨Bb, hBbm, hBb, _⟩ := exists_measurable_canonical_busemann P hP.ergodic.1 hGb
  let q : Config → ℕ → ℝ := fun ω =>
    withEndpoints 0 2 (fun n => endRank (Ga ω 0) (σ ω) (σ ω n))
  let D : Config → ℕ → Cocycle := fun ω => withEndpoints (Ba ω) (Bb ω) (C ω)
  have hqm (n : ℕ) : Measurable (fun ω => q ω n) := by
    rcases n with _ | (_ | n)
    · exact measurable_const
    · exact measurable_const
    · exact measurable_endRank ((measurable_pi_apply 0).comp hGa.1.1) (hσm n) hσm
  have hDm (n : ℕ) (x y : Vertex) : Measurable (fun ω => D ω n x y) := by
    rcases n with _ | (_ | n)
    · exact hBam x y
    · exact hBbm x y
    · exact hCm n x y
  have hfull := ae_interior_nonempty_of_pos P hP hGa hGb hnonempty
  have hdata : ∀ᵐ ω ∂P,
      (∀ n, Interior Ga Gb ω (σ ω n 0) (σ ω n)) ∧
      (∀ x g, Interior Ga Gb ω x g → ∀ m,
        ∃ n, σ ω n 0 = x ∧ AgreeUpTo (σ ω n) g m) ∧
      (∀ n, IsBusemann ω (σ ω n) (C ω n)) ∧
      (∀ x, IsBusemann ω (Ga ω x) (Ba ω)) ∧
      (∀ x, IsBusemann ω (Gb ω x) (Bb ω)) ∧
      (∀ n, 0 < endRank (Ga ω 0) (σ ω) (σ ω n)) ∧
      ∃ F : ℝ → Cocycle, (∀ n, F (q ω n) = D ω n) ∧
        (∀ t ∈ Set.range (q ω), Additive (F t) ∧ IsDominated ω (F t)) ∧
        ∀ x y, eVariationOn (fun t => F t x y) (Set.range (q ω)) ≤
          ENNReal.ofReal (4 * (passageTime ω x y : ℝ)) := by
    filter_upwards [hfacts.metric, hfacts.inward, hfacts.cofinal, hfull, hσ, hC,
      hBa, hBb, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2]
      with ω hω hin hcof hne hs hc hba hbb hga hgb hca hcb
    have hpos := endRank_selected_pos_of_cofinal (hin hne) hcof hs.1 hs.2
    refine ⟨hs.1, hs.2, hc, hba, hbb, hpos, ?_⟩
    apply exists_ranked_cocycle hω (hfacts.variation ω hω)
      (by simpa only [(hga 0).1] using hga 0)
      (by simpa only [(hgb 0).1] using hgb 0)
      (fun n => (hs.1 n).1) (fun n => interior_global_order hca hcb (hs.1 n))
      hpos hc (hba 0) (hbb 0)
  have hv : ∀ᵐ ω ∂P, ∀ e : EdgeIndex,
      indexedVariation (q ω) (fun n => edgeValue (D ω n) e) 0 2 ≤
        ENNReal.ofReal (4 * (passageTime ω e.1 (edgeHead e) : ℝ)) := by
    filter_upwards [hdata] with ω hd e
    obtain ⟨F, hF, _, hvar⟩ := hd.2.2.2.2.2.2
    rw [indexedVariation_eq_eVariationOn (F := fun t => edgeValue (F t) e)
      (fun n => congrArg (fun F => edgeValue F e) (hF n))]
    exact (eVariationOn.mono _ inter_subset_left).trans (hvar e.1 (edgeHead e))
  let L : Config → ℝ := fun ω => indexedVariationParam (q ω) (D ω) 0 2
  obtain ⟨hLi, hLint⟩ := integrable_indexedVariationParam P hP hqm hDm
    measurable_const measurable_const hv
  exact ⟨σ, C, Ba, Bb, L, hσm, hCm, hBam, hBbm, hσcov,
    measurable_indexedVariationParam hqm hDm measurable_const measurable_const,
    hLi, hLint, fun _ => rfl, hdata⟩

end AhlbergHoffman.A2.PartB.CornerFlux
