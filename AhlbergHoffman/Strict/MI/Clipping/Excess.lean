/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.OneEdge

/-! # Tonelli's excess-cost estimate -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

theorem walkCost_eq_sum_edgeFinset (ω : Config) {u v : ℤ × ℤ}
    (path : grid.Walk u v) (hp : path.IsPath) :
    walkCost ω path = ∑ e ∈ (walkEdges path).toFinset, ω e := by
  rw [List.sum_toFinset _ (nodup_walkEdges hp)]
  simp only [walkCost, walkEdges, List.map_map]
  rfl

theorem tsum_pathUses {u v : ℤ × ℤ} (γ : Config → grid.Walk u v) (ω : Config)
    (hp : (γ ω).IsPath) :
    ∑' e : Edge, (pathUses γ e).indicator (1 : Config → ℝ≥0∞) ω = (γ ω).length := by
  classical
  rw [tsum_eq_sum (s := (walkEdges (γ ω)).toFinset) (fun e he => by
    exact Set.indicator_of_notMem (by simpa only [pathUses, mem_ofPred_eq, List.mem_toFinset] using he) _)]
  have hsum : ∀ e ∈ (walkEdges (γ ω)).toFinset,
      (pathUses γ e).indicator (1 : Config → ℝ≥0∞) ω = 1 := by
    intro e he
    exact Set.indicator_of_mem (by simpa only [pathUses, mem_ofPred_eq, List.mem_toFinset] using he) _
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
    List.toFinset_card_of_nodup (nodup_walkEdges hp), length_walkEdges]

theorem excessCost_eq_tsum (M : ℝ≥0) {u v : ℤ × ℤ}
    (γ : Config → grid.Walk u v) (ω : Config) (hp : (γ ω).IsPath) :
    (excessCost M ω (γ ω) : ℝ≥0∞) =
      ∑' e : Edge, ((ω e - M : ℝ≥0) : ℝ≥0∞) *
        (pathUses γ e).indicator (1 : Config → ℝ≥0∞) ω := by
  classical
  rw [excessCost, walkCost_eq_sum_edgeFinset _ _ hp, ENNReal.ofNNReal_finsetSum,
    tsum_eq_sum (s := (walkEdges (γ ω)).toFinset) (fun e he => by
      rw [Set.indicator_of_notMem (by simpa only [pathUses, mem_ofPred_eq, List.mem_toFinset] using he), mul_zero])]
  apply Finset.sum_congr rfl
  intro e he
  rw [Set.indicator_of_mem (by simpa only [pathUses, mem_ofPred_eq, List.mem_toFinset] using he),
    Pi.one_apply, mul_one]
  rfl

/-- The source expectation inequality for any measurable selected version. The version used
at a forced edge is chosen on the entire existence set; uniqueness then identifies the given
version almost surely. -/
theorem lintegral_excessCost_le {P : Measure Config} {F : Measure ℝ≥0}
    (hPF : IsIIDWeights P F) {M : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hcoerc : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ cheapPathEvent M ε n)
    {z : ℤ × ℤ} {γ : Config → grid.Walk 0 z}
    (hγsel : ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (γ ω)) :
    ∫⁻ ω, (excessCost M ω (γ ω) : ℝ≥0∞) ∂P ≤
      (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) *
        ∫⁻ ω, ((γ ω).length : ℝ≥0∞) ∂P := by
  obtain ⟨δ, hδm, hδ⟩ := exists_measurable_selected_version M 0 z
  have hδsel : ∀ᵐ ω ∂P, IsSelectedGeodesic ω M (δ ω) := by
    filter_upwards [hγsel] with ω hω
    exact hδ ω ⟨γ ω, hω⟩
  have heq : γ =ᵐ[P] δ := by
    filter_upwards [hγsel, hδsel] with ω hγ hδ
    exact isSelectedGeodesic_unique hγ hδ
  have hm e : Measurable ((pathUses δ e).indicator (1 : Config → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_pathUses hδm e)
  calc
    _ = ∫⁻ ω, (excessCost M ω (δ ω) : ℝ≥0∞) ∂P :=
      lintegral_congr_ae (heq.mono fun ω hω => by rw [hω])
    _ = ∫⁻ ω, ∑' e : Edge, ((ω e - M : ℝ≥0) : ℝ≥0∞) *
        (pathUses δ e).indicator 1 ω ∂P :=
      lintegral_congr_ae (hδsel.mono fun ω hω => excessCost_eq_tsum M δ ω hω.1)
    _ = ∑' e : Edge, ∫⁻ ω, ((ω e - M : ℝ≥0) : ℝ≥0∞) *
        (pathUses δ e).indicator 1 ω ∂P := by
      rw [lintegral_tsum]
      exact fun e => (by fun_prop : Measurable (fun ω => ((ω e - M : ℝ≥0) : ℝ≥0∞) *
        (pathUses δ e).indicator 1 ω)).aemeasurable
    _ ≤ ∑' e : Edge, (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) * P (pathUses δ e) :=
      ENNReal.tsum_le_tsum fun e => lintegral_excess_mul_pathUses_le hPF hε hcoerc hδm hδ e
    _ = (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) * ∑' e : Edge, P (pathUses δ e) :=
      ENNReal.tsum_mul_left
    _ = (∫⁻ t : ℝ≥0, ((t - M : ℝ≥0) : ℝ≥0∞) ∂F) *
        ∫⁻ ω, (δ ω).length ∂P := by
      congr 1
      simp_rw [← lintegral_indicator_one (measurableSet_pathUses hδm _)]
      rw [← lintegral_tsum (fun e => (hm e).aemeasurable)]
      exact lintegral_congr_ae (hδsel.mono fun ω hω => tsum_pathUses δ ω hω.1)
    _ = _ := by
      congr 1
      exact lintegral_congr_ae (heq.symm.mono fun ω hω => by simp only [hω])

end AhlbergHoffman.Strict.MI
