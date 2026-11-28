/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P2.Gauge.Projection
public import AhlbergHoffman.Strict.R415.P4.Probability.Supports
public import Mathlib.Data.Int.Basic
public import AhlbergHoffman.Strict.R415.P7.Links.ExtractionData
public import AhlbergHoffman.Strict.R415.P7.Probability.UniformRows

/-! # Selected row comparisons

Outside the bad row event, every admissible row and omission set is controlled, including choices
made from the whole realization (`selected_row_deviation_le`). Stationary row means turn this into
lower and upper bounds for the selected row sums (`selected_row_sum_ge_mean`,
`selected_row_sum_le_mean`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P7

open P4

/-- A realization outside RowBad controls every admissible row and
omission set, including choices made from the whole realization. -/
theorem selected_row_deviation_le {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d : ℝ) (j : ℕ → ℤ) (O : Finset ℕ) (ω : Ω)
    (hω : ω ∉ RowBad Q W N n δ η ε d)
    (hO : O ⊆ range N) (hfirst : ((j 0).natAbs : ℝ) ≤ (N : ℝ)^d)
    (hvariation : (rowVariation N j : ℝ) ≤ δ*N) (homit : (O.card : ℝ) ≤ η*N) :
    |∑ i ∈ range N \ O, (W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q)| ≤ ε*N := by
  by_contra! hbad
  exact hω ⟨j,O,hO,hfirst,hvariation,homit,hbad⟩

/-- Stationary row means turn the centered comparison into the literal
selected-cardinality comparison used in the master inequality. -/
theorem selected_row_sum_ge_mean {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d m : ℝ) (j : ℕ → ℤ) (O : Finset ℕ) (ω : Ω)
    (hω : ω ∉ RowBad Q W N n δ η ε d)
    (hO : O ⊆ range N) (hfirst : ((j 0).natAbs : ℝ) ≤ (N : ℝ)^d)
    (hvariation : (rowVariation N j : ℝ) ≤ δ*N) (homit : (O.card : ℝ) ≤ η*N)
    (hmean : ∀ i ∈ range N \ O, (∫ ω, W n i (j i) ω ∂Q) = m) :
    ((range N \ O).card : ℝ)*m-ε*N ≤ ∑ i ∈ range N \ O, W n i (j i) ω := by
  have h := selected_row_deviation_le Q W N n δ η ε d j O ω hω hO hfirst hvariation homit
  have he : (∑ i ∈ range N \ O, (W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q)) =
      (∑ i ∈ range N \ O, W n i (j i) ω)-((range N \ O).card : ℝ)*m := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [sum_congr rfl hmean, sum_const, nsmul_eq_mul]
  rw [he, abs_le] at h
  linarith only [h.1]

theorem selected_row_sum_le_mean {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (W : ℕ → ℕ → ℤ → Ω → ℝ)
    (N n : ℕ) (δ η ε d m : ℝ) (j : ℕ → ℤ) (O : Finset ℕ) (ω : Ω)
    (hω : ω ∉ RowBad Q W N n δ η ε d)
    (hO : O ⊆ range N) (hfirst : ((j 0).natAbs : ℝ) ≤ (N : ℝ)^d)
    (hvariation : (rowVariation N j : ℝ) ≤ δ*N) (homit : (O.card : ℝ) ≤ η*N)
    (hmean : ∀ i ∈ range N \ O, (∫ ω, W n i (j i) ω ∂Q) = m) :
    (∑ i ∈ range N \ O, W n i (j i) ω) ≤ ((range N \ O).card : ℝ)*m+ε*N := by
  have h := selected_row_deviation_le Q W N n δ η ε d j O ω hω hO hfirst hvariation homit
  have he : (∑ i ∈ range N \ O, (W n i (j i) ω - ∫ ω, W n i (j i) ω ∂Q)) =
      (∑ i ∈ range N \ O, W n i (j i) ω)-((range N \ O).card : ℝ)*m := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [sum_congr rfl hmean,sum_const,nsmul_eq_mul]
  rw [he,abs_le] at h
  linarith only [h.2]

/-- Literal equality of the finite link inventory and the selected row
inventory. P6 produces this from its column/link enumeration. The equality
for every test function is cap-independent. -/
def RepresentsRow {k : ℕ} (D : PieceData k) {Ω : Type*}
    (W : ℕ → ℕ → ℤ → Ω → ℝ) (N n : ℕ) (j : ℕ → ℤ) (O : Finset ℕ) (ω : Ω) : Prop :=
  D.linkCount = (range N \ O).card ∧
  ∀ f : ℝ → ℝ, (∑ a, ((D.links a).map f).sum) = ∑ i ∈ range N \ O, f (W n i (j i) ω)

theorem RepresentsRow.cappedSum_ge_mean {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {D : PieceData k} {W : ℕ → ℕ → ℤ → Ω → ℝ} {N n : ℕ}
    {j : ℕ → ℤ} {O : Finset ℕ} {ω : Ω}
    (hD : RepresentsRow D W N n j O ω) (Q : Measure Ω)
    (δ η ε d m J M : ℝ)
    (hω : ω ∉ RowBad Q (fun n i j ω => clip J M (W n i j ω)) N n δ η ε d)
    (hO : O ⊆ range N) (hfirst : ((j 0).natAbs : ℝ) ≤ (N : ℝ)^d)
    (hvariation : (rowVariation N j : ℝ) ≤ δ*N) (homit : (O.card : ℝ) ≤ η*N)
    (hmean : ∀ i ∈ range N \ O, (∫ ω, clip J M (W n i (j i) ω) ∂Q) = m) :
    (D.linkCount : ℝ)*m-ε*N ≤ D.cappedSum J M := by
  rw [PieceData.cappedSum, hD.2 (clip J M), hD.1]
  exact selected_row_sum_ge_mean Q _ N n δ η ε d m j O ω
    hω hO hfirst hvariation homit hmean

end AhlbergHoffman.Strict.R415.P7
