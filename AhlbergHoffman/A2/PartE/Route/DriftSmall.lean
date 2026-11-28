/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartB.CornerAux

/-!
# Three small facts of the drift argument

Facts for the first step of the gap-emptiness theorem.

* `xMinus_mem_box_route`: the localization of the higher endpoints of the first two crossed edges of a
  reference state in the boxes `K_1` and `K_2`; pure cell geometry (`Shape.box`, `corner`, `step`).
* `gapDirection_apply_eq_route`: `a(u_J) = b(u_J) = μ(u_J) > 0` for the direction of a gap
  (corner contact of both endpoints, `endpoints_eq_one_of_arc_eval`).
* `exists_confinement_route`: the confinement `x̃_0^-, x̃_{-N}^- ∈ K_{R N}` of a state of `Σ_good^+`
  from the velocity limit built into `goodSet`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Localization in the boxes -/

/-- The corners of the square with lower-left index `0` lie in the box `K_1`. -/
private theorem driftSmall_corner_zero_mem_box (i : Fin 4) : corner (0 : Vertex) i ∈ Shape.box 1 := by
  fin_cases i <;> simp [corner, Shape.box]

/-- The corners of the neighbour `step j` of the reference square lie in the box `K_2`. -/
private theorem driftSmall_corner_step_mem_box (j k : Fin 4) :
    corner ((0 : Vertex) + step j) k ∈ Shape.box 2 := by
  fin_cases j <;> fin_cases k <;> simp [corner, step, Shape.box]

/-- **Localization in the boxes:** for a crossing state at the reference
cell, the higher endpoint `x̃_0^-` of the crossed edge lies in the box `K_1` and the higher endpoint `x̃_{-1}^-`
of the next crossed edge lies in `K_2`. -/
theorem xMinus_mem_box_route {D : VarData} {ξ : CrossState D} (hq : ξ.q = 0) :
    xMinus D ξ 0 ∈ Shape.box 1 ∧ xMinus D ξ (-1) ∈ Shape.box 2 := by
  refine ⟨?_, ?_⟩
  · have h0 : xMinus D ξ 0 = corner ξ.q ξ.i := by simp [xMinus]
    rw [h0, hq]
    exact driftSmall_corner_zero_mem_box _
  · have h1 : xMinus D ξ (-1) =
        corner (ξ.q + step ξ.i) (succEdge (Profile D.b ξ.ω ξ.t) ξ.s ξ.q ξ.i) := by
      simp [xMinus, crossAt_neg_one, crossingSuccessor, succData]
    rw [h1, hq]
    exact driftSmall_corner_step_mem_box _ _

/-! ### The gap direction touches both endpoints -/

/-- **The gap direction touches both endpoints:** for a gap direction `u = u_J` of a component
`J = (a, b)` of `𝒮 ∖ D`, `a(u) = b(u) = μ(u) > 0`. -/
theorem gapDirection_apply_eq_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    a u = μ.1 u ∧ b u = μ.1 u ∧ 0 < μ.1 u := by
  obtain ⟨p, hpμ, hint, rfl⟩ := hu
  obtain ⟨⟨Ga, hGa⟩, ⟨Gb, hGb⟩, hne, -⟩ := hab
  have ha : IsSupporting μ a :=
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hb : IsSupporting μ b :=
    AhlbergHoffman.A2.PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  obtain ⟨hap, hbp⟩ := AhlbergHoffman.A2.PartB.endpoints_eq_one_of_arc_eval μ ha hb hne p hint
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hpμ
  have hnorm : 0 < ‖p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp0)
  have hμu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
    rw [map_smul_eq_mul, hpμ, mul_one, Real.norm_of_nonneg hnorm.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [hμu, map_smul, hap, smul_eq_mul, mul_one]
  · rw [hμu, map_smul, hbp, smul_eq_mul, mul_one]
  · rw [hμu]
    exact hnorm

/-! ### Confinement -/

/-- A convergent sequence `n⁻¹ • x_n` of the plane has coordinates bounded by a multiple of `n`: for a real
sequence `y` with `n⁻¹ y_n → c`, there is a natural number `R` with `|y_n| ≤ R n` for all `n ≥ 1`. -/
private theorem driftSmall_exists_nat_bound {y : ℕ → ℝ} {c : ℝ}
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * y n) atTop (𝓝 c)) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N → |y N| ≤ R * N := by
  obtain ⟨C, hC⟩ := (hy.abs).bddAbove_range
  obtain ⟨R, hR⟩ := exists_nat_ge C
  refine ⟨R, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |(N : ℝ)⁻¹ * y N| ≤ C := hC ⟨N, rfl⟩
  have h2 : |y N| / N ≤ C := by
    rwa [abs_mul, abs_of_pos (inv_pos.2 hN0), inv_mul_eq_div] at h1
  rw [div_le_iff₀ hN0] at h2
  nlinarith

/-- **Confinement:** for a state of `Σ_good^+` there is an
integer `R` with `x̃_0^-, x̃_{-N}^- ∈ K_{R N}` for all `N ≥ 1`, i.e. all four coordinates have absolute value at
most `R N`. -/
theorem exists_confinement_route {D : VarData} {G : ContourField} {Gm Ga Gb : Config → Vertex → Ray}
    {Ω : Set Config} {u : Plane} {ξ : CrossState D} (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N →
      (|((xMinus D ξ 0).1 : ℝ)| ≤ R * N ∧ |((xMinus D ξ 0).2 : ℝ)| ≤ R * N) ∧
        (|((xMinus D ξ (-(N : ℤ))).1 : ℝ)| ≤ R * N ∧ |((xMinus D ξ (-(N : ℤ))).2 : ℝ)| ≤ R * N) := by
  obtain ⟨-, -, ⟨c, -, -, hneg, -, -⟩, -⟩ := hξ
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((xMinus D ξ (-(n : ℤ))).1 : ℝ)) atTop
      (𝓝 ((-(c • u)) 0)) := by
    have := ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto _).comp hneg
    refine this.congr fun n => ?_
    simp [toPlane]
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((xMinus D ξ (-(n : ℤ))).2 : ℝ)) atTop
      (𝓝 ((-(c • u)) 1)) := by
    have := ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto _).comp hneg
    refine this.congr fun n => ?_
    simp [toPlane]
  obtain ⟨R₁, hR₁⟩ := driftSmall_exists_nat_bound h0
  obtain ⟨R₂, hR₂⟩ := driftSmall_exists_nat_bound h1
  obtain ⟨R₃ , hR₃⟩ := exists_nat_ge |((xMinus D ξ 0).1 : ℝ)|
  obtain ⟨R₄ , hR₄⟩ := exists_nat_ge |((xMinus D ξ 0).2 : ℝ)|
  refine ⟨R₁ + R₂ + R₃ + R₄, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR₁' := hR₁ N hN
  have hR₂' := hR₂ N hN
  have hcast : ((R₁ + R₂ + R₃ + R₄ : ℕ) : ℝ) = R₁ + R₂ + R₃ + R₄ := by push_cast; ring
  rw [hcast]
  have hR₁0 : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have hR₂0 : (0 : ℝ) ≤ R₂ := Nat.cast_nonneg _
  have hR₃0 : (0 : ℝ) ≤ R₃ := Nat.cast_nonneg _
  have hR₄0 : (0 : ℝ) ≤ R₄ := Nat.cast_nonneg _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

end AhlbergHoffman.A2.PartE
