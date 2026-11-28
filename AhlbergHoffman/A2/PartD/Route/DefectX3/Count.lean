/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.Data
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.Obligations.Count

/-! # Nullity of the finite-walk failure events by the resampling count -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The positive-length event is null, by the resampling count lemma and the conditional-redraw inequality. -/
theorem defectX3_measure_positiveFailure_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) {t δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hlow : ∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
      ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω)
    (hheavy : Tendsto (fun n => P (PartB.Transfer.heavyEvent t γ n)) atTop (𝓝 1))
    (v y : ℤ × ℤ) :
    P (defectX3PositiveFailure G δ v y) = 0 := by
  obtain ⟨b, Gfull, A, C, elig, R, hb, hGfull, hGae, hA, hsub, hC, hClim,
      helig, hR, hRA, hcount, hsum, hmap⟩ :=
    defectX3_exists_positive_resampling_data P hP hG hδ hγ hheavy v y
  have hcond (n : ℕ) (e : Edge) (he : ¬ PartB.IsBoxEdge n e) :
      (fun ω => δ * P[(A ∩ C n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
        P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
    have h := PartB.condExp_indicator_le_of_lower P e (hlow e)
      ((hA.inter (hC n)).inter (helig n e)) ((hR n e).union hGfull.compl) (hmap n e he)
    filter_upwards [h, PartB.Transfer.condExp_indicator_union_compl_ae_eq P e (R := R n e) hGae]
      with ω hω heq
    simpa only [heq] using hω
  have hA0 := PartB.measure_eq_zero_of_resampling_count P hA hC hClim hγ hb hδ
    elig helig R hR hRA hcount hsum hcond
  have hnull : P (defectX3PositiveFailure G δ v y ∩ Gfull) = 0 := measure_mono_null hsub hA0
  have hnullG : P Gfullᶜ = 0 := ae_iff.mp hGae
  apply measure_mono_null (show defectX3PositiveFailure G δ v y ⊆
    (defectX3PositiveFailure G δ v y ∩ Gfull) ∪ Gfullᶜ from fun ω hω => by
      by_cases hωG : ω ∈ Gfull
      · exact Or.inl ⟨hω, hωG⟩
      · exact Or.inr hωG)
  exact measure_union_null hnull hnullG

end AhlbergHoffman.A2.PartD
