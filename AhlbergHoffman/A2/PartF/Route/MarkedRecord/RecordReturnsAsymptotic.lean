/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsIntegrableAux
public import AhlbergHoffman.A2.PartE.Route.RecordBirkhoff
/-!
# Asymptotic estimates for marked record vertices

Bounded perturbations identify the velocities of
record vertices and crossing vertices. A sublinear cocycle expansion gives
the corresponding scalar limit along any sequence with nonzero velocity.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux
open PartE
theorem markedW_sub_markedXMinus_le {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows} {σ : Bool} {ξ : MarkedState D}
    (hq : ξ.q = 0) (n : ℤ) {R₀ : ℕ}
    (hy : (markedY0 C J O D G σ (markedIter D n ξ)).1.natAbs + (markedY0 C J O D G σ (markedIter D n ξ)).2.natAbs ≤ R₀) :
    ‖toPlane (markedW C J O D G σ ξ n) - toPlane (markedXMinus D ξ n)‖ ≤ R₀ + 2 := by
  rw [← stepAsym_toPlane_sub]
  have h : markedW C J O D G σ ξ n - markedXMinus D ξ n = markedY0 C J O D G σ (markedIter D n ξ) -
      (corner (markedAt D ξ n).q (markedAt D ξ n).i - (markedAt D ξ n).q) := by
    simp only [markedW, markedZ, markedXMinus, hq, sub_zero]
    abel
  rw [h, stepAsym_toPlane_sub]
  have h1 : ‖toPlane (markedY0 C J O D G σ (markedIter D n ξ))‖ ≤ R₀ := by
    refine (stepAsym_norm_le _).trans ?_
    have : ((((markedY0 C J O D G σ (markedIter D n ξ)).1.natAbs + (markedY0 C J O D G σ (markedIter D n ξ)).2.natAbs : ℕ)) : ℝ) ≤ R₀ := by
      exact_mod_cast hy
    push_cast at this
    simpa using this
  have h2 := stepAsym_corner_sub_le (markedAt D ξ n).q (markedAt D ξ n).i
  calc ‖toPlane (markedY0 C J O D G σ (markedIter D n ξ)) -
        toPlane (corner (markedAt D ξ n).q (markedAt D ξ n).i - (markedAt D ξ n).q)‖
      ≤ ‖toPlane (markedY0 C J O D G σ (markedIter D n ξ))‖ +
        ‖toPlane (corner (markedAt D ξ n).q (markedAt D ξ n).i - (markedAt D ξ n).q)‖ := norm_sub_le _ _
    _ ≤ R₀ + 2 := add_le_add h1 h2

theorem tendsto_sublinear_cocycle {ρ : Plane →L[ℝ] ℝ} {T : Vertex → ℝ} {x₀ : Vertex} {c : ℝ} {u : Plane}
    (hshape : Tendsto (fun z : Vertex => |T z - ρ (toPlane (z - x₀))| / ‖toPlane (z - x₀)‖) cofinite
      (𝓝 0))
    (hv : c • u ≠ 0) {N : ℕ → ℤ}
    (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) (hNpos : ∀ᶠ m : ℕ in atTop, 0 < N m)
    {W : ℕ → Vertex}
    (hW : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m)) atTop (𝓝 (c • u))) :
    Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * T (W m)) atTop (𝓝 (c * ρ u)) := by
  have hinv : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => |((N m : ℤ) : ℝ)|⁻¹) (fun m => ?_)
      (tendsto_inv_atTop_zero.comp hN)
    rw [norm_inv, Real.norm_eq_abs]
  have hZ : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m - x₀)) atTop (𝓝 (c • u)) := by
    have h2 := hinv.smul_const (toPlane x₀)
    have h3 := hW.sub h2
    simpa [stepAsym_toPlane_sub, smul_sub] using h3
  have hnormZ : Tendsto (fun m : ℕ => ‖toPlane (W m - x₀)‖) atTop atTop :=
    stepAsym_norm_tendsto hN hv hZ
  have hcof : Tendsto W atTop cofinite :=
    recBirk_tendsto_cofinite (stepAsym_norm_tendsto hN hv hW)
  have h1 := hshape.comp hcof
  have herr : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * (T (W m) - ρ (toPlane (W m - x₀))))
      atTop (𝓝 0) := by
    have h2 := h1.mul hZ.norm
    rw [zero_mul] at h2
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h2.congr' ?_)
    filter_upwards [hnormZ.eventually_gt_atTop 0, hNpos] with m hm hNm
    have hN0 : ((N m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hNm.ne'
    have hNp : (0 : ℝ) < ((N m : ℤ) : ℝ) := by exact_mod_cast hNm
    simp only [Function.comp_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos hNp]
    field_simp
  have hmain : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * ρ (toPlane (W m - x₀))) atTop
      (𝓝 (c * ρ u)) := by
    have h2 := (ρ.continuous.tendsto _).comp hZ
    have h3 : ρ (c • u) = c * ρ u := by
      rw [map_smul, smul_eq_mul]
    rw [h3] at h2
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using h2
  have := herr.add hmain
  rw [zero_add] at this
  refine this.congr fun m => ?_
  ring

theorem sublinear_ratio_of_bound {B : Vertex → ℝ} {ρ : Plane →L[ℝ] ℝ} {x : Vertex}
    (hlin : ∀ ε > 0, ∃ R : ℝ, ∀ z : Vertex, R ≤ ‖toPlane z‖ →
      |B (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖) :
    Tendsto (fun z : Vertex => |B z - ρ (toPlane (z - x))| / ‖toPlane (z - x)‖)
      cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := hlin (ε / 2) (half_pos hε)
  have hnorm := R418.tendsto_norm_toPlane_cofinite.comp (sub_left_injective (b := x)).tendsto_cofinite
  filter_upwards [hnorm.eventually_ge_atTop R, hnorm.eventually_gt_atTop 0] with z hz hz0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  have hb := hR (z - x) hz
  rw [add_sub_cancel] at hb
  exact ((div_le_iff₀ hz0).2 hb).trans_lt (half_lt_self hε)

end MarkedRecordAux
end AhlbergHoffman.A2.PartF
