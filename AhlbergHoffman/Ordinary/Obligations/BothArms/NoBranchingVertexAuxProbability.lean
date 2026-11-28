/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Bigeo.Part1.ShiftAux
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoBranchingVertexAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchingProbabilityBound
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.UniformAvoidance

/-!
# Almost surely there is no branching vertex

From the branching bound `(2n+1)² P(B₀) ≤ 16 n (2R+1)² + (16 n)² α_R`, letting `n → ∞` and then
`R → ∞` (`α_R → 0`) gives `P(B₀) = 0`; stationarity gives `P(B_x) = 0` for every site `x`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.NoBranchingVertexAux

/-- The arithmetic of letting `n → ∞` in the branching bound: `m ≤ 64 α`. -/
theorem le_mul_of_forall_bound (m α : ℝ≥0∞) (R : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * m ≤
      ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) + (((16 * n) ^ 2 : ℕ) : ℝ≥0∞) * α) :
    m ≤ 64 * α := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεpos : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨n, hn1, hnε⟩ : ∃ n : ℕ, 1 ≤ n ∧ 4 * ((2 * R + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) * ε := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * ((2 * R + 1 : ℕ) : ℝ) ^ 2 / (ε : ℝ))
    refine ⟨n₀ + 1, by omega, ?_⟩
    have h1 : 4 * ((2 * R + 1 : ℕ) : ℝ) ^ 2 / (ε : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) :=
      hn₀.trans (by exact_mod_cast Nat.le_succ n₀)
    rwa [div_le_iff₀ hεpos] at h1
  have hc0 : (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by positivity : ((2 * n + 1) ^ 2 : ℕ) ≠ 0)
  have hctop : (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hK : ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) ≤ (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) := by
    have : ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0) ≤ (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0) * ε := by
      rw [← NNReal.coe_le_coe]
      push_cast
      push_cast at hnε
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hn0 hεpos.le, mul_nonneg hn0 hn0, mul_nonneg (mul_nonneg hn0 hn0) hεpos.le]
    exact_mod_cast ENNReal.coe_le_coe.2 this
  have hα : (((16 * n) ^ 2 : ℕ) : ℝ≥0∞) ≤ 64 * (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
    have : ((16 * n) ^ 2 : ℕ) ≤ 64 * (2 * n + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  have h2 := h n hn1
  have h3 : (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * m ≤
      (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * (64 * α + ε) := by
    calc (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * m
        ≤ ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) + (((16 * n) ^ 2 : ℕ) : ℝ≥0∞) * α := h2
      _ ≤ (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * (ε : ℝ≥0∞) +
          (64 * (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞)) * α := add_le_add hK (mul_le_mul_left hα _)
      _ = (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * (64 * α + ε) := by ring
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h3

/-- The branching event at the origin is null. -/
theorem measure_branchAt_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    P {ω | BranchAt ω 0} = 0 := by
  set α : ℕ → ℝ≥0∞ := fun R => ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖},
    P {ω | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} with hα
  have hle : ∀ R : ℕ, P {ω | BranchAt ω 0} ≤ 64 * α R := fun R =>
    le_mul_of_forall_bound _ _ R fun n hn => branching_probability_bound P hP n R hn
  have ht : Tendsto (fun R : ℕ => 64 * α R) atTop (𝓝 (64 * 0)) :=
    ENNReal.Tendsto.const_mul (tendsto_iSup_measure_passExcess_nonpos P hP) (Or.inr (by simp))
  have := ge_of_tendsto' ht hle
  simpa using this

/-- The branching event at `x` is the preimage of the one at the origin under the shift by `x`. -/
theorem branchAt_subset_preimage (ω : Config) (x : ℤ × ℤ) (h : BranchAt ω x) :
    BranchAt (R418.envAct x ω) 0 := by
  obtain ⟨p, q, hp, hpb, hq, hqb, hp0, hq0, hpast, hne⟩ := h
  refine ⟨fun n => p n - x, fun n => q n - x, fun a b hab => hp (by simpa using hab), ?_,
    fun a b hab => hq (by simpa using hab), ?_, by simp [hp0], by simp [hq0],
    fun i hi => by simp [hpast i hi], fun h' => hne (by simpa using h')⟩
  · rw [Bigeo.Part1.isBigeodesic_envAct_iff_aux]; simpa using hpb
  · rw [Bigeo.Part1.isBigeodesic_envAct_iff_aux]; simpa using hqb

/-- Almost surely there is no branching vertex. -/
theorem ae_forall_not_branchAt (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ¬ BranchAt ω x := by
  rw [ae_all_iff]
  intro x
  rw [ae_iff]
  simp only [not_not]
  obtain ⟨F, hF, hiid, -, -⟩ := id hP
  refine measure_mono_null (t := R418.envAct x ⁻¹' {ω | BranchAt ω 0})
    (fun ω hω => branchAt_subset_preimage ω x hω) ?_
  rw [(Shape.measurePreserving_shift hiid x).measure_preimage_equiv]
  exact measure_branchAt_zero P hP

end AhlbergHoffman.Ordinary.NoBranchingVertexAux
