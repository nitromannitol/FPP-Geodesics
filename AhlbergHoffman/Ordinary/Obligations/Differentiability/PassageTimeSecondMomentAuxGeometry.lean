/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Infra.Shape.Moments
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Passage times along a column segment are dominated by a sum of edge costs

For a root `A`, a column `c` and a segment `[y₁, y₂]`, every passage time `T(A, (c, y))` with
`y₁ ≤ y ≤ y₂` is at most one sum `Z` of `N = |c - A₁| + |y₁ - A₂| + (y₂ - y₁)` edge costs
(`Shape.hCost`, `Shape.vCost`): the horizontal steps from `A` to `(c, A₂)`, the vertical steps up
to `(c, y₁)`, and the vertical steps along the column. A second-moment bound for `Z` follows from
the Cauchy-Schwarz inequality for sums.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.PassageTimeSecondMomentAux

/-! ### Step positions -/

/-- The `k`-th horizontal step site when moving from `y` by the integer `a`. -/
def hPt (y : ℤ × ℤ) (a : ℤ) (k : ℕ) : ℤ × ℤ :=
  if 0 ≤ a then y + ((k : ℤ), 0) else y - ((k : ℤ) + 1, 0)

/-- The `k`-th vertical step site when moving from `y` by the integer `b`. -/
def vPt (y : ℤ × ℤ) (b : ℤ) (k : ℕ) : ℤ × ℤ :=
  if 0 ≤ b then y + (0, (k : ℤ)) else y - (0, (k : ℤ) + 1)

/-- A horizontal displacement by `a` costs at most the sum of `|a|` horizontal edge costs. -/
theorem passageTime_le_sum_hCost (ω : Config) (y : ℤ × ℤ) (a : ℤ) :
    passageTime ω y (y + (a, 0)) ≤
      ∑ k ∈ Finset.range a.natAbs, Shape.hCost ω (hPt y a k) := by
  have h := Shape.passageTime_le_hSum_int ω y a
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte] at h
    have hn : a.natAbs = a.toNat := by omega
    simpa only [hn, Shape.hSum, hPt, ha, ↓reduceIte] using h
  · simp only [ha, ↓reduceIte] at h
    have hn : a.natAbs = (-a).toNat := by omega
    simpa only [hn, Shape.hSum', hPt, ha, ↓reduceIte] using h

/-- A vertical displacement by `b` costs at most the sum of `|b|` vertical edge costs. -/
theorem passageTime_le_sum_vCost (ω : Config) (y : ℤ × ℤ) (b : ℤ) :
    passageTime ω y (y + (0, b)) ≤
      ∑ k ∈ Finset.range b.natAbs, Shape.vCost ω (vPt y b k) := by
  have h := Shape.passageTime_le_vSum_int ω y b
  by_cases hb : 0 ≤ b
  · simp only [hb, ↓reduceIte] at h
    have hn : b.natAbs = b.toNat := by omega
    simpa only [hn, Shape.vSum, vPt, hb, ↓reduceIte] using h
  · simp only [hb, ↓reduceIte] at h
    have hn : b.natAbs = (-b).toNat := by omega
    simpa only [hn, Shape.vSum', vPt, hb, ↓reduceIte] using h

/-! ### The dominating sum -/

/-- The index type of the edge costs in the dominating sum. -/
abbrev Idx := ℕ ⊕ ℕ ⊕ ℕ

/-- The finite index set: `|c - A₁|` horizontal, `|y₁ - A₂|` vertical and `(y₂ - y₁)⁺` column costs. -/
def idxSet (A : ℤ × ℤ) (c y₁ y₂ : ℤ) : Finset Idx :=
  (Finset.range (c - A.1).natAbs).disjSum
    ((Finset.range (y₁ - A.2).natAbs).disjSum (Finset.range (y₂ - y₁).toNat))

/-- The edge costs of the dominating sum, indexed by `Idx`. -/
def cost (A : ℤ × ℤ) (c y₁ : ℤ) : Idx → Config → ℝ≥0
  | Sum.inl k => fun ω ↦ Shape.hCost ω (hPt A (c - A.1) k)
  | Sum.inr (Sum.inl k) => fun ω ↦ Shape.vCost ω (vPt (c, A.2) (y₁ - A.2) k)
  | Sum.inr (Sum.inr k) => fun ω ↦ Shape.vCost ω ((c, y₁) + (0, (k : ℤ)))

theorem card_idxSet (A : ℤ × ℤ) (c y₁ y₂ : ℤ) :
    (idxSet A c y₁ y₂).card = (c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat := by
  simp only [idxSet, Finset.card_disjSum, Finset.card_range]
  ring

theorem measurable_cost (A : ℤ × ℤ) (c y₁ : ℤ) (i : Idx) : Measurable (cost A c y₁ i) := by
  rcases i with k | k | k
  · exact Shape.measurable_hCost _
  · exact Shape.measurable_vCost _
  · exact Shape.measurable_vCost _

/-- Every passage time along the column segment is at most the sum of the edge costs. -/
theorem passageTime_le_sum_cost (ω : Config) (A : ℤ × ℤ) (c y₁ y₂ y : ℤ)
    (hy : y ∈ Finset.Icc y₁ y₂) :
    passageTime ω A (c, y) ≤ ∑ i ∈ idxSet A c y₁ y₂, cost A c y₁ i ω := by
  have hy' := Finset.mem_Icc.1 hy
  -- the three legs
  have h1 := passageTime_le_sum_hCost ω A (c - A.1)
  have h2 := passageTime_le_sum_vCost ω (c, A.2) (y₁ - A.2)
  have h3 := Shape.passageTime_le_vSum ω (c, y₁) (y - y₁).toNat
  have e1 : A + (c - A.1, 0) = (c, A.2) := by ext <;> simp
  have e2 : ((c, A.2) : ℤ × ℤ) + (0, y₁ - A.2) = (c, y₁) := by ext <;> simp
  have e3 : ((c, y₁) : ℤ × ℤ) + (0, (((y - y₁).toNat : ℕ) : ℤ)) = (c, y) := by
    ext <;> simp; omega
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  -- monotonicity of the last sum
  have h3' : Shape.vSum ω (c, y₁) (y - y₁).toNat ≤ Shape.vSum ω (c, y₁) (y₂ - y₁).toNat := by
    refine Finset.sum_le_sum_of_subset ?_
    exact Finset.range_mono (by omega)
  have hsum : ∑ i ∈ idxSet A c y₁ y₂, cost A c y₁ i ω =
      ∑ k ∈ Finset.range (c - A.1).natAbs, Shape.hCost ω (hPt A (c - A.1) k) +
        (∑ k ∈ Finset.range (y₁ - A.2).natAbs, Shape.vCost ω (vPt (c, A.2) (y₁ - A.2) k) +
          Shape.vSum ω (c, y₁) (y₂ - y₁).toNat) := by
    simp only [idxSet, Finset.sum_disjSum, cost, Shape.vSum]
  rw [hsum]
  calc passageTime ω A (c, y)
      ≤ passageTime ω A (c, A.2) + passageTime ω (c, A.2) (c, y) :=
        Shape.passageTime_triangle ω A (c, A.2) (c, y)
    _ ≤ passageTime ω A (c, A.2) +
          (passageTime ω (c, A.2) (c, y₁) + passageTime ω (c, y₁) (c, y)) := by
        gcongr
        exact Shape.passageTime_triangle ω (c, A.2) (c, y₁) (c, y)
    _ ≤ _ := by
        gcongr
        exact h3.trans h3'

/-! ### Second moment of a sum -/

/-- The second moment of a sum of `N` variables, each with second moment at most `K`,
is at most `N² K`. -/
theorem lintegral_sq_sum_le {P : Measure Config} {ι : Type*} (s : Finset ι)
    (f : ι → Config → ℝ≥0) (hf : ∀ i, Measurable (f i)) (K : ℝ≥0∞)
    (hK : ∀ i ∈ s, ∫⁻ ω, (f i ω : ℝ≥0∞) ^ 2 ∂P ≤ K) :
    ∫⁻ ω, (((∑ i ∈ s, f i ω : ℝ≥0)) : ℝ≥0∞) ^ 2 ∂P ≤ (s.card : ℝ≥0∞) ^ 2 * K := by
  have hpt : ∀ ω, (((∑ i ∈ s, f i ω : ℝ≥0)) : ℝ≥0∞) ^ 2 ≤
      (s.card : ℝ≥0∞) * ∑ i ∈ s, (f i ω : ℝ≥0∞) ^ 2 := by
    intro ω
    have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ f i ω)
    have h' := (ENNReal.coe_le_coe.2 h : (((∑ i ∈ s, f i ω) ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ _)
    simpa [ENNReal.ofNNReal_finsetSum] using h'
  calc ∫⁻ ω, (((∑ i ∈ s, f i ω : ℝ≥0)) : ℝ≥0∞) ^ 2 ∂P
      ≤ ∫⁻ ω, (s.card : ℝ≥0∞) * ∑ i ∈ s, (f i ω : ℝ≥0∞) ^ 2 ∂P := lintegral_mono hpt
    _ = (s.card : ℝ≥0∞) * ∑ i ∈ s, ∫⁻ ω, (f i ω : ℝ≥0∞) ^ 2 ∂P := by
        rw [lintegral_const_mul' _ _ (by simp)]
        congr 1
        exact lintegral_finsetSum _ fun i _ ↦ ((hf i).coe_nnreal_ennreal).pow_const 2
    _ ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, K := by
        gcongr with i hi
        exact hK i hi
    _ = (s.card : ℝ≥0∞) ^ 2 * K := by
        simp [Finset.sum_const, sq, mul_assoc]

end AhlbergHoffman.Ordinary.PassageTimeSecondMomentAux
