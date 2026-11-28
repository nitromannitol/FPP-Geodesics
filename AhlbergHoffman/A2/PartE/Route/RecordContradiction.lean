/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.CrossSection
public import AhlbergHoffman.A2.PartE.Route.HitLine
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.RecordLeaves
public import AhlbergHoffman.A2.PartE.Route.RecordWrappers
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure
public import AhlbergHoffman.A2.PartE.Route.StepCocycleMeasurable
public import AhlbergHoffman.A2.PartE.Route.VertexKey
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW

/-!
# Zero-defect edges, the line is `G_a`, and `P_+(Σ_σ) = 0`

Facts for the last step of the gap-emptiness theorem.

The conclusions of the lemmas on the return-block structure of the line (`lineVertex_iterate_inducedMap`), the telescoping identity (`sum_recordDefect_iterate`) and the vanishing of the defect
(`recordDefect_ae_eq_zero`) are taken as the hypotheses `h187`,
`h188`, `h190`; the other results on the cross-section, the record set, the first-return map, the defect along a tight trajectory, zero-defect edges and the end order are used directly.

* `edgeDefect_lineVertex_eq_zero_route_of_h187_h188_h190`: `D_Ũ = 0` almost surely (`h190`) and `S_Ũ`
  preserves `P_Ũ`, so `D_Ũ(S_Ũ^i χ) = 0` for all `i` at almost every `χ`; by `h188` the sums
  `∑_{k<K̃_q} Δ_a(ℓ_k, ℓ_{k+1})` vanish, `Δ_a ≥ 0` and `K̃_q ≥ q` (`h187`) give `Δ_a(ℓ_k, ℓ_{k+1}) = 0`.
* `lineVertex_eq_Ga_route_of_h187_h188_h190`: zero-defect edges and the lemma that a zero-defect edge is the first step of `G_a`, moved from `P` to `P_Ũ` by
  `π_Ω # P_σ ≪ P`, and induction on `k`.
* `plusMeasure_sigmaSet_eq_zero_route_of_h187_h188_h190`: if `P_+(Σ_σ) > 0`, the cross-section lemma gives `R₀`, the record-return lemma gives
  `P_σ(Ũ) > 0`, the previous item gives that the line from `ℓ_0 = w_0 ∈ Λ_*^σ` is `G_a(ℓ_0)`, which coalesces with `g_0^σ`
  (`forward_ray_coalesce_route`), contradicting the end order contradiction.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- A point of the record set lies in `Σ_σ`. -/
private theorem recFinal_mem_sigmaSet {D : VarData} {G : ContourField} {Gm Ga Gb : Config → Vertex → Ray}
    {Ω : Set Config} {u : Plane} {σ : Bool} {R₀ : ℕ} {ξ : CrossState D}
    (hξ : ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) : ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ :=
  hξ.1.1.1

/-- **Zero-defect edges.** For `P_Ũ`-almost every `χ`, `Δ_a(ℓ_k(χ), ℓ_{k+1}(χ); ω) = 0` for every `k ≥ 0`.
With the conclusions of the return-block, telescoping and vanishing-defect lemmas as the hypotheses `h187`, `h188`, `h190`. -/
theorem edgeDefect_lineVertex_eq_zero_route_of_h187_h188_h190 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (h187 :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (q : ℤ) ≤ (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) ∧
        ∀ k : ℕ, lineVertex D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) k + zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q) =
          lineVertex D G σ ξ ((∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat + k))
    (h188 :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
          edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
            (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) ∧
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) : ℝ) -
          D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)))
    (h190 :
    ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])[recordDefect D G Gm Ga Gb Ω u σ R₀ | MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] =ᵐ[(sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]] 0 ∧
      ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = 0) :
    ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), ∀ k : ℕ,
      edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1)) (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k) = 0 := by
  have hprob := (sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos).1
  have hmeasU := (measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀).2.2
  have h180 := (inducedMap_recordSet_measurePreserving_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀).1
  have hac : (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀] ≪
      sigmaMeasure D G P Gm Ga Gb Ω u σ := ProbabilityTheory.cond_absolutelyContinuous
  have hD0 : ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]),
      ∀ i : ℕ, recordDefect D G Gm Ga Gb Ω u σ R₀
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ) = 0 :=
    ae_all_iff.2 fun i => (h180.iterate i).quasiMeasurePreserving.ae h190.2
  have hmem : ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]),
      ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ := ProbabilityTheory.ae_cond_mem hmeasU
  filter_upwards [hD0, hmem, hac.ae_le h187, hac.ae_le h188] with ξ hD0 hξ h187' h188'
  intro k
  have hξΩ : ξ.ω ∈ Ω := (recFinal_mem_sigmaSet hξ).1.2.1
  have hq := (h187' hξ (k + 1)).1
  have hsum := (h188' hξ (k + 1)).1
  have hz : ∑ j ∈ Finset.range (∑ i ∈ Finset.range (k + 1), recordStep D G Gm Ga Gb Ω u σ R₀
        ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
      edgeDefect D ξ.ω (lineVertex D G σ ξ j) (lineVertex D G σ ξ (j + 1))
        (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) j) = 0 := by
    rw [← hsum]
    exact Finset.sum_eq_zero fun i _ => hD0 i
  have hnn : ∀ j : ℕ, 0 ≤ edgeDefect D ξ.ω (lineVertex D G σ ξ j) (lineVertex D G σ ξ (j + 1))
      (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) j) := fun j =>
    (edgeDefect_sum_fieldRay_route P hΩ σ hξΩ (wPos D G σ ξ 0) 0).1 j
  refine (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 hz k (Finset.mem_range.2 ?_)
  omega

/-- **The forward ray from `ℓ_0(χ)` is `G_a`.** For `P_Ũ`-almost every `χ`, `ℓ_k(χ) = G_a(ℓ_0(χ); ω)_k` for every `k ≥ 0`.
With the conclusions of the return-block, telescoping and vanishing-defect lemmas as the hypotheses `h187`, `h188`, `h190` (through the zero-defect edges). -/
theorem lineVertex_eq_Ga_route_of_h187_h188_h190 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (h187 :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (q : ℤ) ≤ (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) ∧
        ∀ k : ℕ, lineVertex D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) k + zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q) =
          lineVertex D G σ ξ ((∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat + k))
    (h188 :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
          edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
            (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) ∧
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) : ℝ) -
          D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)))
    (h190 :
    ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])[recordDefect D G Gm Ga Gb Ω u σ R₀ | MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] =ᵐ[(sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]] 0 ∧
      ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = 0) :
    ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), ∀ k : ℕ, lineVertex D G σ ξ k = Ga ξ.ω (wPos D G σ ξ 0) k := by
  have h191 := edgeDefect_lineVertex_eq_zero_route_of_h187_h188_h190 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ
    hpos R₀ h187 h188 h190
  obtain ⟨-, -, -, -, -, hmap⟩ := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have hac : (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀] ≪
      sigmaMeasure D G P Gm Ga Gb Ω u σ := ProbabilityTheory.cond_absolutelyContinuous
  have hGaP := Ga_eq_cons_of_edgeDefect_eq_zero_route P hP hGa hD
  have hray : ∀ᵐ ω ∂P, ∀ x : Vertex, Ga ω x 0 = x := by
    filter_upwards [hGa.1.2.1] with ω h x
    exact (h x).1
  have hGaσ := ae_of_ae_map (crossMeas_measurable_ω D).aemeasurable (hmap.ae_le hGaP)
  have hrayσ := ae_of_ae_map (crossMeas_measurable_ω D).aemeasurable (hmap.ae_le hray)
  filter_upwards [h191, hac.ae_le hGaσ, hac.ae_le hrayσ] with ξ h1 h2 h3
  have key : ∀ k j : ℕ, Ga ξ.ω (lineVertex D G σ ξ j) k = lineVertex D G σ ξ (j + k) := by
    intro k
    induction k with
    | zero => intro j; exact h3 _
    | succ k ih =>
      intro j
      have h := (h2 (lineVertex D G σ ξ j) (lineVertex D G σ ξ (j + 1))
        (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) j) (h1 j)).2 k
      rw [← h, ih (j + 1), show j + 1 + k = j + (k + 1) by omega]
  intro k
  have h := key k 0
  rw [zero_add] at h
  exact h.symm

/-- **`P_+(Σ_σ) = 0`.** With the conclusions of the return-block, telescoping and vanishing-defect lemmas, quantified over `hpos`, `R₀`, `hR₀` as in their statements, as the hypotheses `h187`, `h188`, `h190`. -/
theorem plusMeasure_sigmaSet_eq_zero_route_of_h187_h188_h190 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (h187 : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) → ∀ (R₀ : ℕ),
    0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) →
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (q : ℤ) ≤ (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) ∧
        ∀ k : ℕ, lineVertex D G σ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[q] ξ) k + zPos D ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q) =
          lineVertex D G σ ξ ((∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat + k))
    (h188 : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) → ∀ (R₀ : ℕ),
    0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) →
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ → ∀ q : ℕ,
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (∑ k ∈ Finset.range (∑ i ∈ Finset.range q, recordStep D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)).toNat,
          edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
            (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)) ∧
      (∑ i ∈ Finset.range q, recordDefect D G Gm Ga Gb Ω u σ R₀ ((inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))^[i] ξ)) =
        (passageTime ξ.ω (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)) : ℝ) -
          D.b ξ.ω 0 (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (recordSet D G Gm Ga Gb Ω u σ R₀) ξ q)))
    (h190 : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) → ∀ (R₀ : ℕ),
    0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀) →
    ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀])[recordDefect D G Gm Ga Gb Ω u σ R₀ | MeasurableSpace.invariants (inducedMap (crossStep D) (recordSet D G Gm Ga Gb Ω u σ R₀))] =ᵐ[(sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]] 0 ∧
      ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]), recordDefect D G Gm Ga Gb Ω u σ R₀ ξ = 0) :
    plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) = 0 := by
  by_contra hne
  have hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ) := pos_iff_ne_zero.2 hne
  obtain ⟨⟨R₀, hR₀⟩, -⟩ := exists_recurrent_crossSection_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have h193 := lineVertex_eq_Ga_route_of_h187_h188_h190 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ
    hpos R₀ (h187 hpos R₀ hR₀) (h188 hpos R₀ hR₀) (h190 hpos R₀ hR₀)
  have hUpos := (recordSet_recurrent_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀).2
  have hprob := (sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos).1
  have hmeasU := (measurable_stepCocycle_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀).2.2
  have hacU : (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀] ≪
      sigmaMeasure D G P Gm Ga Gb Ω u σ := ProbabilityTheory.cond_absolutelyContinuous
  have hacσ : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hprobU : IsProbabilityMeasure
      ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hUpos.ne'
  have hE194 := not_coalesce_Ga_sideRay_route P hΩ u
  have hmem : ∀ᵐ ξ ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|recordSet D G Gm Ga Gb Ω u σ R₀]),
      ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ := ProbabilityTheory.ae_cond_mem hmeasU
  obtain ⟨ξ, hξ, h1, h2⟩ := (hmem.and (h193.and (hacU.ae_le (hacσ.ae_le hE194)))).exists
  have hsig := recFinal_mem_sigmaSet hξ
  have hv : wPos D G σ ξ 0 ∈ hitSet D G ξ σ := by
    rw [wPos_zero]
    exact firstVertex_mem hsig.2
  obtain ⟨-, -, hcoal⟩ := forward_ray_coalesce_route P hΩ hsig.1 σ hv
  have hfun : fieldRay G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) = Ga ξ.ω (wPos D G σ ξ 0) :=
    funext h1
  exact h2 hsig.1 σ (wPos D G σ ξ 0) (hfun ▸ hcoal 0)

end AhlbergHoffman.A2.PartE
