/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MulLeTsumMeasureMemUpdateAuxGeometry

/-!
# Pathwise lower count in (9.1)

Source: Part I, Section 9 and (9.1) (on A ∩ C, summing the conditional probabilities that the tested bond lies in its own output's D_n gives at least p_L (n/2 − o(n)); every witnessing ray gives this pathwise bound).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Pathwise lower count in (9.1)** (Part I, Section 9 and (9.1)). Let `g` be an injective path and suppose that for `n ≥ N`
more than half of the first `n` edges of `g` are heavy, and that every heavy edge `e_i` with `i₀ ≤ i < n` lies in
`D n` of the configuration obtained by lowering it to a fresh value of law `F(· | [0, l])`, for almost every value. Then
for `n ≥ N` the sum over all bonds outside a finite set `Λ` of the probability that the bond lies in `D n` after
replacing its weight by a draw of `F` is at least `F[0, l] (n/2 − i₀ − |Λ|)`. -/
theorem mul_le_tsum_measure_mem_update (F : Measure ℝ≥0) [IsProbabilityMeasure F] (l h : ℝ≥0) (ω : Config)
    (g : ℕ → ℤ × ℤ) (hadj : ∀ k, grid.Adj (g k) (g (k + 1))) (hinj : Function.Injective g) (i₀ N : ℕ)
    (hN : ∀ n, N ≤ n →
      n < 2 * ((Finset.range n).filter (fun i => h < ω (R413.toEdge (g i) (g (i + 1))))).card)
    (D : ℕ → Config → Set Edge) (Λ : Finset Edge)
    (hD : ∀ n i : ℕ, i₀ ≤ i → i < n → h < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)),
        R413.toEdge (g i) (g (i + 1)) ∈ D n (Function.update ω (R413.toEdge (g i) (g (i + 1))) s))
    (n : ℕ) (hn : N ≤ n) :
    F (Set.Iic l) * ((n / 2 - i₀ - Λ.card : ℕ) : ℝ≥0∞) ≤
      ∑' e : Edge, if e ∈ Λ then 0 else F {s | e ∈ D n (Function.update ω e s)} := by
  classical
  have hinjE := MulLeTsumMeasureMemUpdateAux.toEdge_injective hadj hinj
  set e : ℕ → Edge := fun i => R413.toEdge (g i) (g (i + 1)) with he
  set S : Finset ℕ := ((Finset.range n).filter (fun i => h < ω (e i))).filter
    (fun i => i₀ ≤ i ∧ e i ∉ Λ) with hS
  have hcard : n / 2 - i₀ - Λ.card ≤ S.card :=
    MulLeTsumMeasureMemUpdateAux.card_good_ge e hinjE (fun i => h < ω (e i)) n i₀ Λ (hN n hn)
  calc F (Set.Iic l) * ((n / 2 - i₀ - Λ.card : ℕ) : ℝ≥0∞)
      ≤ F (Set.Iic l) * (S.card : ℝ≥0∞) := by gcongr
    _ = ∑ i ∈ S, F (Set.Iic l) := by simp [mul_comm]
    _ ≤ ∑ i ∈ S, F {s | e i ∈ D n (Function.update ω (e i) s)} := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [hS, Finset.mem_filter, Finset.mem_range] at hi
        exact MulLeTsumMeasureMemUpdateAux.measure_le_of_ae_cond F _ measurableSet_Iic
          (hD n i hi.2.1 hi.1.1 hi.1.2)
    _ = ∑ e' ∈ S.image e, F {s | e' ∈ D n (Function.update ω e' s)} :=
        (Finset.sum_image (f := fun e' => F {s | e' ∈ D n (Function.update ω e' s)})
          hinjE.injOn).symm
    _ = ∑ e' ∈ S.image e, if e' ∈ Λ then 0 else F {s | e' ∈ D n (Function.update ω e' s)} := by
        refine Finset.sum_congr rfl fun e' he' => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he'
        simp only [hS, Finset.mem_filter] at hi
        simp [hi.2.2]
    _ ≤ ∑' e' : Edge, if e' ∈ Λ then 0 else F {s | e' ∈ D n (Function.update ω e' s)} :=
        ENNReal.sum_le_tsum _

end AhlbergHoffman.Ordinary
