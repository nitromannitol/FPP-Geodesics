/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0Measurable
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartE.Route.DriftLinear

/-!
# Vanishing marked drift along the crossing sequence

Asymptotic linearity holds for each marked
parameter. The two cocycles have the same slope. Velocity confines the crossing
vertices to linearly growing boxes, where their difference is sublinear.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

theorem linear_ratio_tendsto {B : Cocycle} {ρ : Slope}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
      |B 0 (0 + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖) :
    Tendsto (fun z : Vertex => |B 0 z - ρ (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [Shape.tendsto_norm_toPlane_cofinite.eventually_ge_atTop N,
    Shape.tendsto_norm_toPlane_cofinite.eventually_gt_atTop 0] with z hz hn
  have he := hN z hz
  rw [zero_add] at he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr he) (half_lt_self hε)

theorem exists_nat_linear_bound {y : ℕ → ℝ} {c : ℝ}
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * y n) atTop (𝓝 c)) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N → |y N| ≤ R * N := by
  obtain ⟨C, hC⟩ := hy.abs.bddAbove_range
  obtain ⟨R, hR⟩ := exists_nat_ge C
  refine ⟨R, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have he : |(N : ℝ)⁻¹ * y N| ≤ C := hC ⟨N, rfl⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN0), inv_mul_eq_div] at he
  exact (div_le_iff₀ hN0).mp (he.trans hR)

theorem exists_linear_box {y : ℕ → Vertex} {w : Plane} (x : Vertex)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 w)) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N →
      (|(x.1 : ℝ)| ≤ R * N ∧ |(x.2 : ℝ)| ≤ R * N) ∧
      (|((y N).1 : ℝ)| ≤ R * N ∧ |((y N).2 : ℝ)| ≤ R * N) := by
  have h₀ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((y n).1 : ℝ)) atTop (𝓝 (w 0)) := by
    have he := (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto _).comp hv)
    refine he.congr fun n => ?_
    simp [toPlane]
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((y n).2 : ℝ)) atTop (𝓝 (w 1)) := by
    have he := (((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto _).comp hv)
    refine he.congr fun n => ?_
    simp [toPlane]
  obtain ⟨R₁, hR₁⟩ := exists_nat_linear_bound h₀
  obtain ⟨R₂, hR₂⟩ := exists_nat_linear_bound h₁
  obtain ⟨R₃, hR₃⟩ := exists_nat_ge |(x.1 : ℝ)|
  obtain ⟨R₄, hR₄⟩ := exists_nat_ge |(x.2 : ℝ)|
  refine ⟨R₁ + R₂ + R₃ + R₄, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁' := hR₁ N hN
  have h₂' := hR₂ N hN
  push_cast
  have h₃' : (R₃ : ℝ) ≤ R₃ * N := le_mul_of_one_le_right (Nat.cast_nonneg _) hN'
  have h₄' : (R₄ : ℝ) ≤ R₄ * N := le_mul_of_one_le_right (Nat.cast_nonneg _) hN'
  have hR₁0 : 0 ≤ (R₁ : ℝ) * N := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hR₂0 : 0 ≤ (R₂ : ℝ) * N := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hR₃0 : 0 ≤ (R₃ : ℝ) * N := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hR₄0 : 0 ≤ (R₄ : ℝ) * N := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor <;> constructor <;> nlinarith only [hR₃, hR₄, h₁', h₂', h₃', h₄', hR₁0, hR₂0, hR₃0, hR₄0]

theorem same_slope_difference_tendsto {B A : Cocycle} {ρ : Slope}
    (hB : Additive B) (hA : Additive A)
    (hlB : Tendsto (fun z : Vertex => |B 0 z - ρ (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hlA : Tendsto (fun z : Vertex => |A 0 z - ρ (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    {y : ℕ → Vertex} {w : Plane} (x : Vertex)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (B x (y n) - A x (y n))) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_linear_box x hv
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [PartE.driftLinear_box_bound hB hlB R (by positivity : 0 < ε / 4),
    PartE.driftLinear_box_bound hA hlA R (by positivity : 0 < ε / 4), eventually_ge_atTop 1] with n hb ha hn
  obtain ⟨hx, hy⟩ := hR n hn
  have h₁ := hb x (y n) hx hy
  have h₂ := ha x (y n) hx hy
  have heq : B x (y n) - A x (y n) =
      (B x (y n) - ρ (toPlane (y n - x))) - (A x (y n) - ρ (toPlane (y n - x))) := by ring
  have hbound := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [← heq] at hbound
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hn0)]
  have he := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hn0.le)
  have hsimp : (n : ℝ)⁻¹ * (ε / 4 * n + ε / 4 * n) = ε / 2 := by field_simp; ring
  rw [hsimp] at he
  exact he.trans_lt (half_lt_self hε)

end MarkedDriftAux
open MarkedDriftAux

theorem Route.F841 (hF810 : Stmt.F810) (hF744 : Stmt.F744) (hF711 : Stmt.F711)
    (hF712 : Stmt.F712) (hF801 : Stmt.F801) : Stmt.F841 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G _ M hM ι
  have hac : markedMeasure P μ J O Ms Xb D M ≪ M := Measure.restrict_le_self.absolutelyContinuous
  have hσ : ∀ᵐ ξ : MarkedState D ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedSigma P μ J O Ms Xb D :=
    ae_restrict_mem₀ (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  obtain ⟨V, _, _, hvel, _, _⟩ := hF810 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  filter_upwards [hσ, hac.ae_le (markedCurrent_ae_env hM (hF744 P hP hμ hQ hC hJ hO Ms Xb D hD)),
    hac.ae_le (markedCurrent_ae_env hM (hF711 P hP hμ hQ hC hJ hO Ms Xb D hD)),
    hac.ae_le (markedCurrent_ae_env hM (hF712 P hP hμ hQ hC hJ hO Ms Xb D hD)),
    hvel]
    with ξ hξ hlin hb he hv
  intro hu
  have hup := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).2
  have hI : tPlus D C J O ξ.ω ξ.ρ ξ.t hu ∈ Icc 0 (D.L ξ.ω ξ.ρ) :=
    ⟨ξ.time_window.1.le.trans hup.1, hup.2⟩
  have hL : 0 ≤ D.L ξ.ω ξ.ρ := ξ.time_window.1.le.trans ξ.time_window.2.le
  have key (u : ℝ) (hu' : u ∈ Icc 0 (D.L ξ.ω ξ.ρ)) :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        (D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(n : ℤ))) -
          D.b ξ.ω ξ.ρ u (markedXMinus D ξ 0) (markedXMinus D ξ (-(n : ℤ))))) atTop (𝓝 0) :=
    same_slope_difference_tendsto (hb ξ.ρ hξ.2.1 _ hI).1 (hb ξ.ρ hξ.2.1 u hu').1
      (linear_ratio_tendsto (hlin ξ.ρ hξ.2.1 _ hI 0).1)
      (linear_ratio_tendsto (hlin ξ.ρ hξ.2.1 u hu' 0).1) _ hv.2
  cases ι
  · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hξ.2.1).2] using key _ ⟨hL, le_rfl⟩
  · simpa only [refCocycle, ite_true, ← (he ξ.ρ hξ.2.1).1] using key 0 ⟨le_rfl, hL⟩

end AhlbergHoffman.A2.PartF
