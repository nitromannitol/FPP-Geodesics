/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ZeroAreaClassesAuxGeometry

public section

open MeasureTheory Filter Set Topology
open AhlbergHoffman.A2.Prescribed

namespace AhlbergHoffman.A2.EndBoundary

/-- Uniform little-oh bounds imply convergence after dividing by the box size. -/
theorem zeroClasses_div_tendsto (Z : ℕ → ENNReal)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Z N ≤ ENNReal.ofReal (2 * ε * N)) :
    Tendsto (fun N : ℕ => Z N / N) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases ht : ε = ⊤
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
  filter_upwards [h (ε.toReal / 2) (half_pos hp), eventually_ge_atTop 1] with N hN hpos
  have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  apply (ENNReal.div_le_iff hN0 (ENNReal.natCast_ne_top N)).mpr
  calc Z N ≤ ENNReal.ofReal (2 * (ε.toReal / 2) * N) := hN
    _ = ε * N := by
      have heq : 2 * (ε.toReal / 2) * N = ε.toReal * N := by ring
      rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht,
        ENNReal.ofReal_natCast]

/-- Multiplication by the area cancels the two normalizing factors. -/
theorem zeroClasses_scale (N : ℕ) (hN : N ≠ 0) (r m t : ENNReal) :
    (N : ENNReal) ^ 2 * (8 * (r / N + 2 * (m / N)) * (t / N)) = 8 * (r + 2 * m) * t := by
  have hn : (N : ENNReal) ≠ 0 := by exact_mod_cast hN
  calc (N : ENNReal) ^ 2 * (8 * (r / N + 2 * (m / N)) * (t / N)) =
      8 * (r + 2 * m) * t * ((N : ENNReal) * (N : ENNReal)⁻¹) *
        ((N : ENNReal) * (N : ENNReal)⁻¹) := by
          simp only [div_eq_mul_inv, pow_two]
          ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top N)]; simp

/-- A finite list of nonnegative random variables with a common integral bound. -/
theorem zeroClasses_lintegral_list {α : Type*} (P : Measure Config) (l : List α)
    (f : α → Config → ENNReal) (hf : ∀ a, Measurable (f a)) (C : ENNReal)
    (hC : ∀ a ∈ l, ∫⁻ ω, f a ω ∂P ≤ C) :
    ∫⁻ ω, (l.map fun a => f a ω).sum ∂P ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [lintegral_add_left (hf a)]
    have ha := hC a (by simp)
    have hl := ih (fun b hb => hC b (by simp [hb]))
    calc (∫⁻ ω, f a ω ∂P) + (∫⁻ ω, (l.map fun a => f a ω).sum ∂P) ≤ C + l.length * C :=
        add_le_add ha hl
      _ = (↑(l.length + 1) : ENNReal) * C := by push_cast; ring

theorem zeroClassesTotal_integral (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ N : ℕ, ∫⁻ ω, zeroClassesTotal N ω / N ∂P ≤ C := by
  obtain ⟨C, hC⟩ := (Faces.perimeter_passageTimes P hP).1
  have hstep : ∀ x y : ℤ × ℤ, grid.Adj x y →
      ∫⁻ ω, ENNReal.ofReal (passageTime ω x y : ℝ) ∂P ≤ ENNReal.ofReal C := by
    intro x y hxy
    rw [← ofReal_integral_eq_lintegral_ofReal (hC x y hxy).1
      (Eventually.of_forall fun _ => NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hC x y hxy).2
  have hw : ∀ N p, p ∈ zeroClassesSteps N →
      ∫⁻ ω, zeroClassesWeight p ω ∂P ≤ 2 * ENNReal.ofReal C := by
    intro N p hp
    have hgeom := squarePerimeter_step hp
    have h1 := hstep p.1 p.2 hgeom.2.2.adj
    have h2 : ∫⁻ ω, ENNReal.ofReal
        (passageTime ω (columnProj (1, 0) 0 p.1) (columnProj (1, 0) 0 p.2) : ℝ) ∂P ≤
        ENNReal.ofReal C := by
      rcases zeroClasses_projected_step hgeom.2.2 with heq | hadj
      · simp only [heq, passageTime_self_eq_zero, NNReal.coe_zero, ENNReal.ofReal_zero,
          lintegral_zero]
        exact zero_le
      · exact hstep _ _ hadj
    unfold zeroClassesWeight
    simp_rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
    rw [lintegral_add_left (Shape.measurable_passageTime_real p.1 p.2).ennreal_ofReal]
    simpa only [two_mul] using add_le_add h1 h2
  refine ⟨8 * ENNReal.ofReal C, by finiteness, fun N => ?_⟩
  by_cases hN : N = 0
  · subst N
    simp [zeroClassesTotal, zeroClassesSteps]
  have hn : (N : ENNReal) ≠ 0 := by exact_mod_cast hN
  have hlen : (zeroClassesSteps N).length = 4 * N := by
    simp [zeroClassesSteps]
  have htot := zeroClasses_lintegral_list P (zeroClassesSteps N) zeroClassesWeight
    zeroClassesWeight_measurable (2 * ENNReal.ofReal C) (hw N)
  simp only [hlen, Nat.cast_mul, Nat.cast_ofNat] at htot
  change (∫⁻ ω, zeroClassesTotal N ω ∂P) ≤ 4 * (N : ENNReal) * (2 * ENNReal.ofReal C) at htot
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (zeroClassesTotal_measurable N)]
  calc (∫⁻ ω, zeroClassesTotal N ω ∂P) * (N : ENNReal)⁻¹ ≤
      (4 * N * (2 * ENNReal.ofReal C)) * (N : ENNReal)⁻¹ := mul_le_mul_left htot _
    _ = (8 * ENNReal.ofReal C) * ((N : ENNReal) * (N : ENNReal)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top N)]; simp

end AhlbergHoffman.A2.EndBoundary
