/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.BoundarySite
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL1.PartialSums
public import AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# Sublinear boundary sums
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

private theorem defl1_iterate_shift (z : ℤ × ℤ) (i : ℕ) (ω : Config) :
    (latticeShift z)^[i] ω = latticeShift ((i : ℤ) • z) ω := by
  induction i with
  | zero => simp [latticeShift_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, latticeShift_latticeShift]
    congr 1
    rw [Nat.cast_succ, add_smul, one_smul]

/-- Almost surely the Cesàro means along `θ_z` of an integrable function converge. -/
theorem ae_cesaro_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : IsTranslationInvariant P)
    (z : ℤ × ℤ) {f : Config → ℝ} (hf : Integrable f P) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, Tendsto (fun m : ℕ =>
      (∑ i ∈ range m, f (latticeShift ((i : ℤ) • z) ω)) / m) atTop (nhds A) := by
  filter_upwards [ae_tendsto_birkhoffAverage_condExp (hP z) hf] with ω hω
  refine ⟨_, hω.congr fun m => ?_⟩
  simp only [birkhoffAverage, birkhoffSum, defl1_iterate_shift, smul_eq_mul]
  rw [div_eq_inv_mul]

theorem siteBound_nonneg (ω : Config) (n t : ℤ × ℤ) (j : ℤ) : 0 ≤ siteBound ω n t j := by
  unfold siteBound
  split_ifs <;> positivity

theorem integrable_siteBound_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hm : HasMomentTwoPlus P) (n t : ℤ × ℤ) :
    Integrable (fun ω : Config => siteBound ω n t 0) P := by
  unfold siteBound
  by_cases hd : n.1 ≠ 0 ∧ n.2 ≠ 0
  · simp only [ite_eq_left hd]
    exact (integrable_weight hm _).add (integrable_weight hm _)
  · simp only [ite_eq_right hd]
    exact integrable_weight hm _

private theorem defl1_sum_Ico_nat (g : ℤ → ℝ) (a b : ℕ) :
    ∑ l ∈ Finset.Ico (a : ℤ) (b : ℤ), g l = ∑ i ∈ Finset.Ico a b, g i := by
  refine (Finset.sum_nbij' (fun l => l.toNat) (fun i => (i : ℤ)) ?_ ?_ ?_ ?_ ?_)
  · intro l hl
    simp only [Finset.mem_Ico] at hl ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro l hl
    simp only [Finset.mem_Ico] at hl
    omega
  · intro i _
    simp
  · intro l hl
    simp only [Finset.mem_Ico] at hl
    congr 1
    omega

private theorem defl1_sum_Ico_neg (g : ℤ → ℝ) (a b : ℕ) :
    ∑ l ∈ Finset.Ico (-(b : ℤ)) (-(a : ℤ)), g l = ∑ i ∈ Finset.Ico a b, g (-1 - i) := by
  refine (Finset.sum_nbij' (fun l => (-1 - l).toNat) (fun i => -1 - (i : ℤ)) ?_ ?_ ?_ ?_ ?_)
  · intro l hl
    simp only [Finset.mem_Ico] at hl ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro l hl
    simp only [Finset.mem_Ico] at hl
    omega
  · intro i _
    simp
  · intro l hl
    simp only [Finset.mem_Ico] at hl
    congr 1
    omega

/-- **Sublinear boundary sums.** -/
theorem ae_boundary_sums_sublinear_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n) (t : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ ∀ j k : ℤ, |(k : ℝ) - j| ≤ δ * |(j : ℝ)| →
      ∑ l ∈ Finset.Ico (min j k) (max j k), siteTime ω n t l ≤ ENNReal.ofReal (ε * |(j : ℝ)| + C) := by
  have hTI : IsTranslationInvariant P := hP.ergodic.1
  have hint := integrable_siteBound_zero P hP.moment n t
  have fw := ae_cesaro_shift P hTI (tangent n) hint
  have hint' : Integrable (fun ω : Config => siteBound (latticeShift (-tangent n) ω) n t 0) P :=
    (hTI (-tangent n)).integrable_comp_of_integrable hint
  have bw := ae_cesaro_shift P hTI (-tangent n) hint'
  filter_upwards [fw, bw] with ω ⟨A, hA⟩ ⟨B, hB⟩ ε hε
  have hA' : Tendsto (fun m : ℕ => (∑ i ∈ range m, siteBound ω n t (i : ℤ)) / m) atTop (nhds A) := by
    refine hA.congr fun m => ?_
    refine congrArg (· / (m : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    exact (siteBound_eq_shift ω hn t i).symm
  have hB' : Tendsto (fun m : ℕ => (∑ i ∈ range m, siteBound ω n t (-1 - (i : ℤ))) / m) atTop
      (nhds B) := by
    refine hB.congr fun m => ?_
    refine congrArg (· / (m : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [latticeShift_latticeShift, siteBound_eq_shift ω hn t (-1 - (i : ℤ))]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp [tangent] <;> ring
  obtain ⟨δ₁, hδ₁, C₁, h₁⟩ := partialSums_window_le (a := fun i : ℕ => siteBound ω n t (i : ℤ))
    (fun i => siteBound_nonneg _ _ _ _) hA' hε
  obtain ⟨δ₂, hδ₂, C₂, h₂⟩ := partialSums_window_le (a := fun i : ℕ => siteBound ω n t (-1 - (i : ℤ)))
    (fun i => siteBound_nonneg _ _ _ _) hB' hε
  refine ⟨min (min δ₁ δ₂) (1 / 2), max C₁ C₂, by positivity, fun j k hjk => ?_⟩
  set δ := min (min δ₁ δ₂) (1 / 2) with hδ
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ0 : 0 < δ := by positivity
  have hmain : ∀ x : ℝ, ∑ l ∈ Finset.Ico (min j k) (max j k), siteBound ω n t l ≤ x →
      ∑ l ∈ Finset.Ico (min j k) (max j k), siteTime ω n t l ≤ ENNReal.ofReal x := by
    intro x hx
    calc _ ≤ ∑ l ∈ Finset.Ico (min j k) (max j k), ENNReal.ofReal (siteBound ω n t l) :=
          Finset.sum_le_sum fun l _ => siteTime_le_siteBound ω hn t l
      _ = ENNReal.ofReal (∑ l ∈ Finset.Ico (min j k) (max j k), siteBound ω n t l) :=
          (ENNReal.ofReal_sum_of_nonneg fun l _ => siteBound_nonneg ω n t l).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hx
  have hjk' := abs_le.1 hjk
  rcases le_or_gt 0 j with hj | hj
  · have hk : 0 ≤ k := by
      have : (0 : ℝ) ≤ k := by
        have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
        rw [abs_of_nonneg hj'] at hjk'
        nlinarith
      exact_mod_cast this
    lift j to ℕ using hj
    lift k to ℕ using hk
    apply hmain
    rw [← Nat.cast_min, ← Nat.cast_max, defl1_sum_Ico_nat (fun l => siteBound ω n t l)]
    have := h₁ j k (by
      have e : |((k : ℤ) : ℝ) - ((j : ℤ) : ℝ)| = |(k : ℝ) - j| := by push_cast; rfl
      have e2 : |((j : ℤ) : ℝ)| = j := by simp
      rw [e, e2] at hjk
      nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have e3 : |(((j : ℕ) : ℤ) : ℝ)| = j := by simp
    rw [e3]
    exact this.trans (by linarith [le_max_left C₁ C₂])
  · have hj' : (j : ℝ) < 0 := by exact_mod_cast hj
    have hk : k < 0 := by
      have : (k : ℝ) < 0 := by
        rw [abs_of_neg hj'] at hjk'
        nlinarith
      exact_mod_cast this
    obtain ⟨J, rfl⟩ : ∃ J : ℕ, j = -(J : ℤ) := ⟨(-j).toNat, by omega⟩
    obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = -(K : ℤ) := ⟨(-k).toNat, by omega⟩
    apply hmain
    rw [min_neg_neg, max_neg_neg, ← Nat.cast_min, ← Nat.cast_max,
      defl1_sum_Ico_neg (fun l => siteBound ω n t l)]
    have := h₂ J K (by
      have e : |(((-(K : ℤ)) : ℤ) : ℝ) - (((-(J : ℤ)) : ℤ) : ℝ)| = |(K : ℝ) - J| := by
        push_cast
        rw [← abs_neg]; congr 1; ring
      have e2 : |(((-(J : ℤ)) : ℤ) : ℝ)| = J := by simp
      rw [e, e2] at hjk
      nlinarith [Nat.cast_nonneg (α := ℝ) J])
    have e3 : |(((-(J : ℤ)) : ℤ) : ℝ)| = J := by simp
    rw [e3]
    exact this.trans (by linarith [le_max_right C₁ C₂])

end AhlbergHoffman.A2.PartD
