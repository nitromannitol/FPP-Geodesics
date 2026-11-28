/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.MonotoneLimitAuxOrder
public import AhlbergHoffman.A2.PartA.Obligations.Compare
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence from the circular variation estimate

For rays in strict angular order, the circular variation estimate bounds every partial sum of
successive Busemann differences by four passage times. The resulting summable increments
give convergence for every fixed pair of lattice vertices.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem sum_abs_busemann_increments_le {ω : Config} (hω : IsMetricConfig ω)
    {g : ℕ → ℕ → ℤ × ℤ} {B : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hg : ∀ n, g n ∈ rays ω (g n 0)) (hB : ∀ n, IsBusemann ω (g n) (B n))
    (ho : (∀ i j k : ℕ, i < j → j < k → EndsCCW (g i) (g j) (g k)) ∨
      ∀ i j k : ℕ, i < j → j < k → EndsCCW (g k) (g j) (g i))
    (x y : ℤ × ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, |B (i + 1) x y - B i x y| ≤
      4 * (passageTime ω x y : ℝ) := by
  have hbound (p : Fin (n + 1) → ℕ)
      (hp : ∀ i j k : Fin (n + 1), i < j → j < k →
        EndsCCW (g (p i)) (g (p j)) (g (p k))) :
      ∑ i : Fin n, |B (p i.succ) x y - B (p i.castSucc) x y| ≤
        4 * (passageTime ω x y : ℝ) := by
    have hb := sum_abs_busemann_sub_le hω (fun i => hg (p i)) hp (fun i => hB (p i)) x y
    rw [Fin.sum_univ_castSucc] at hb
    have heq (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := by
      exact finRotate_of_lt i.isLt
    simp only [heq] at hb
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hb
  rcases ho with ho | ho
  · have hb := hbound (fun i => i.val) (fun i j k hij hjk => ho i j k hij hjk)
    simp only [Fin.val_succ, Fin.val_castSucc] at hb
    rw [Fin.sum_univ_eq_sum_range (fun i => |B (i + 1) x y - B i x y|) n] at hb
    exact hb
  · have hb := hbound (fun i => n - i.val) (by
      intro i j k hij hjk
      apply ho (n - k.val) (n - j.val) (n - i.val) <;>
        have hi := i.isLt <;> have hj := j.isLt <;> have hk := k.isLt <;>
        change i.val < j.val at hij <;> change j.val < k.val at hjk <;> omega)
    have heq : (∑ i : Fin n,
        |B (n - i.succ.val) x y - B (n - i.castSucc.val) x y|) =
        ∑ i ∈ Finset.range n, |B (i + 1) x y - B i x y| := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [Fin.sum_univ_eq_sum_range (fun i => |B (n - (i + 1)) x y - B (n - i) x y|) n]
      calc
        (∑ i ∈ Finset.range n, |B (n - (i + 1)) x y - B (n - i) x y|) =
            ∑ i ∈ Finset.range n, |B ((n - 1 - i) + 1) x y - B (n - 1 - i) x y| := by
          apply Finset.sum_congr rfl
          intro i hi
          have hin : i < n := Finset.mem_range.mp hi
          rw [show n - (i + 1) = n - 1 - i by omega,
            show n - i = (n - 1 - i) + 1 by omega, abs_sub_comm]
        _ = _ := Finset.sum_range_reflect (fun i => |B (i + 1) x y - B i x y|) n
    exact heq ▸ hb

theorem busemann_tendsto_of_ordered {ω : Config} (hω : IsMetricConfig ω)
    {g : ℕ → ℕ → ℤ × ℤ} {B : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hg : ∀ n, g n ∈ rays ω (g n 0)) (hB : ∀ n, IsBusemann ω (g n) (B n))
    (ho : (∀ i j k : ℕ, i < j → j < k → EndsCCW (g i) (g j) (g k)) ∨
      ∀ i j k : ℕ, i < j → j < k → EndsCCW (g k) (g j) (g i))
    (x y : ℤ × ℤ) : ∃ c : ℝ, Tendsto (fun n => B n x y) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have hsum := summable_of_sum_range_le (fun n => abs_nonneg (B (n + 1) x y - B n x y))
    (sum_abs_busemann_increments_le hω hg hB ho x y)
  simpa only [Real.dist_eq, abs_sub_comm] using hsum

theorem ae_busemann_tendsto_of_strict_arg (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {s : ℕ → Plane →L[ℝ] ℝ}
    {G : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ n, IsCanonicalFamily P (G n) (s n))
    (ho : StrictMono (fun n => (slopeComplex (s n)).arg) ∨
      StrictAnti (fun n => (slopeComplex (s n)).arg))
    {B : ℕ → Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : ∀ n, ∀ᵐ ω ∂P, IsBusemann ω (G n ω 0) (B n ω)) :
    ∀ᵐ ω ∂P, ∀ x y, ∃ c : ℝ, Tendsto (fun n => B n ω x y) atTop (𝓝 c) := by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hs (n : ℕ) : slopeComplex (s n) ≠ 0 :=
    isSupporting_ne_zero_slopeComplex (isSupporting_of_isCanonicalFamily P hP μ hμ (hG n))
  have horders : ∀ᵐ ω ∂P, ∀ i j k : ℕ, ∀ x : ℤ × ℤ,
      EndsCCW (G i ω x) (G j ω x) (G k ω x) ↔ SlopeCCW (s i) (s j) (s k) := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      ae_endsCCW_iff_slopeCCW P hP (hG i) (hG j) (hG k)
  have hrays : ∀ᵐ ω ∂P, ∀ n, G n ω 0 ∈ rays ω 0 :=
    ae_all_iff.mpr fun n => ((hG n).1.2.1).mono fun _ hw => hw 0
  filter_upwards [ae_isMetricConfig P hP, horders, hrays, ae_all_iff.mpr hB]
    with ω hω horders hrays hBω x y
  apply busemann_tendsto_of_ordered hω
    (fun n => by simpa only [(hrays n).1] using hrays n) hBω ?_ x y
  rcases ho with ho | ho
  · exact Or.inl fun i j k hij hjk => (horders i j k 0).mpr
      (slopeCCW_of_arg_lt (hs i) (hs j) (hs k) (ho hij) (ho hjk))
  · exact Or.inr fun i j k hij hjk => (horders k j i 0).mpr
      (slopeCCW_of_arg_lt (hs k) (hs j) (hs i) (ho hjk) (ho hij))

end AhlbergHoffman.A2.PartA
