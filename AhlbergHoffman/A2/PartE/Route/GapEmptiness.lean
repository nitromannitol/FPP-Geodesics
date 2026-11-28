/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.ShortFacts
public import AhlbergHoffman.A2.PartE.Route.VarParam
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.PartE.Route.RecurrentBound
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# The final contradiction and the emptiness of every corner end interval

Both theorems take the inputs as explicit hypotheses stated exactly as the corresponding lemmas.

* `false_of_isContourEvent_route_of_sigma`: with the shape norm `μ` and `u = u_J`, `P_+` is a probability
  measure, `P_+((Σ_- ∪ Σ_+)ᶜ) = 0` and, by the hypothesis `h981`, `P_+(Σ_σ) = 0` for both signs.
* `gap_end_interval_empty_route_of_inputs`: by contradiction, from the variation data of the parametrization lemma
  (`exists_isVarParam_of_gap`), `G_{-a}` (`exists_isCanonicalFamily_neg`), the contour graphs (hypothesis `h921`),
  the event `Ω_**` (hypothesis `h931`) and the contradiction `h998`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **The contradiction** (`false_of_isContourEvent`), given the record-return step (`h981`: `P_+(Σ_σ) = 0` for both signs,
`plusMeasure_sigmaSet_eq_zero`, stated for the shape norm and `u_J` of the argument). -/
theorem false_of_isContourEvent_route_of_sigma (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (h981 : ∀ {μ : PlaneNorm} (_ : IsShapeNorm P μ) {u : Plane} (_ : IsGapDirection μ a b u) (σ : Bool),
      plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) = 0) :
    False := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨u, hu⟩ := exists_isGapDirection_of_gap P hP hab hμ
  have := isProbabilityMeasure_plusMeasure_route P hP hab hGa hGb hD hΩ hμ hu
  have hcompl := plusMeasure_compl_sigmaSet_union_route P hP hab hGm hGa hGb hD hG hΩ hμ hu
  have hunion : plusMeasure P D Ω u
      (sigmaSet D G Gm Ga Gb Ω u false ∪ sigmaSet D G Gm Ga Gb Ω u true) = 0 :=
    measure_union_null (h981 hμ hu false) (h981 hμ hu true)
  have hall := measure_union_null hunion hcompl
  rw [Set.union_compl_self, measure_univ] at hall
  exact one_ne_zero hall

/-- **Emptiness of every complementary corner end interval** (`gap_end_interval_empty`), given the contour graphs
(`h921`, `exists_isContourGraph`), the event `Ω_**` (`h931`, `exists_isContourEvent`) and the
contradiction (`h998`, `false_of_isContourEvent`), each stated for the data of the argument. -/
theorem gap_end_interval_empty_route_of_inputs (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (h921 : ∀ {D : VarData}, IsVarParam P Ga Gb D → ∃ G : ContourField, IsContourGraph P Ga Gb D G)
    (h931 : ∀ {Gm : Config → Vertex → Ray}, IsCanonicalFamily P Gm (-a) →
      ∀ {D : VarData}, IsVarParam P Ga Gb D → ∀ {G : ContourField}, IsContourGraph P Ga Gb D G →
        ∃ Ω : Set Config, IsContourEvent P Gm Ga Gb D G Ω)
    (h998 : ∀ {Gm : Config → Vertex → Ray}, IsCanonicalFamily P Gm (-a) →
      ∀ {D : VarData}, IsVarParam P Ga Gb D → ∀ {G : ContourField}, IsContourGraph P Ga Gb D G →
        ∀ {Ω : Set Config}, IsContourEvent P Gm Ga Gb D G Ω → False) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) := by
  by_contra hcon
  have hne : 0 < P {ω | ∃ x g, Interior Ga Gb ω x g} := by
    refine pos_iff_ne_zero.2 fun h0 => hcon ?_
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨x, g, hg, h⟩ := hω
    exact ⟨x, g, hg, h⟩
  obtain ⟨D, hD⟩ := exists_isVarParam_of_gap P hP hab hGa hGb hne
  obtain ⟨Gm, hGm⟩ := exists_isCanonicalFamily_neg P hP hab.1
  obtain ⟨G, hG⟩ := h921 hD
  obtain ⟨Ω, hΩ⟩ := h931 hGm hD hG
  exact h998 hGm hD hG hΩ

end AhlbergHoffman.A2.PartE
