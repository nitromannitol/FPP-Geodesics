/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking

/-! # The residual arms

The goal is `E|E_i| ≤ C₁ s`.

On the event that both cuts are actual meetings (`Tracking.lean`), the cut `c_i` sits on wall
`i` at clock `−φ_i/m ± (1+s)8r` and the left center at clock `s/2 − φ_i/m`; symmetrically on
wall `i + 1` (centre `−s/2 − φ_{i+1}/m`). Each residual arm is therefore a forward interval of
wall clock length at most `L = s/2 + (1+s)8r ≤ s`, starting in `[−2, 1)`, and the generic
`Recipes.Primary.abs_arm_le` bounds it by `L` times the corrected periods `−2, …, 1` of its wall.
(A window of nominal length `ℓ ≤ 1` has absolute corrected cost at most `ℓ` times the corrected
periods it meets.) Each corrected period has `L¹` norm at most `Cg β`, so `E|E_i| ≤ 8 Cg L ≤ 8 Cg s`.

The period bound enters only as the explicit premise `hI2` (its exact statement, with
`labelPeriodCost` of `Closure/Improvement/Primary.lean` spelled out). The proof follows
`Recipes/Primary/Arms.lean`, for the aligned walls, cuts and centers.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Clocks of the cuts and the centers -/

/-- The height of a primary wall: `θ_j = j s + φ_j/m`. -/
theorem wallHeight_primary (I : Run P p S) (o : Fin 2) (j : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (ω : I.Ω) :
    wallHeight I (primaryKey o) j ω = (j : ℝ) * Recipes.Primary.slope I +
      ((Gauges.phase I (Gauges.wallCopy I (primaryKey o) j) ω : ℕ) : ℝ) /
        ((I.plan.phaseSize : ℕ) : ℝ) := by
  have hh := wallHeight_eq I WorldKind.primary o 0 j h ω
  rw [zero_smul, Int.cast_zero, zero_mul, sub_zero] at hh
  exact hh

theorem phase_div_mem (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) :
    0 ≤ ((Gauges.phase I r ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) ∧
      ((Gauges.phase I r ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) < 1 := by
  have hm : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
  have hl : ((Gauges.phase I r ω : ℕ) : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by
    exact_mod_cast (Gauges.phase I r ω).2
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr hl⟩

/-- On an actual cut, the wall clock of `c_i` is within `(1+s)8r` of `−θ_i + i s`. -/
theorem cut_wall_clock (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) (hi : CutHit I o i ω) :
    |(primaryWall I o i ω).1.2 ((cutPair I o i ω).2 : ℝ) -
        ((i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω)| ≤
      Recipes.Primary.heightRadius I := by
  have hm := Recipes.Primary.meetPair_spec hi
  have h1 := hm.2.2.1
  have h2 := hm.2.2.2.1
  change _ ≤ (primaryWall I o i ω).1.2 ((cutPair I o i ω).2 : ℝ) at h1
  change (primaryWall I o i ω).1.2 ((cutPair I o i ω).2 : ℝ) ≤ _ at h2
  rw [abs_le]
  constructor <;> linarith

theorem center_clock (I : Run P p S) (o : Fin 2) (j : ℤ) (y : ℝ) (ω : I.Ω) :
    (primaryWall I o j ω).1.2 (primaryCenter I o j y ω) = y - wallHeight I (primaryKey o) j ω :=
  P1.clock_cutParameter _ _

/-! ### The pathwise bound -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The corrected periods `−2, …, 1` of primary wall `j`. -/
def armEnvelope (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) : ℝ :=
  ∑ k ∈ Finset.Icc (-2 : ℤ) 1, |wallPeriodCost hPF hp hMoment hμ I o j k ω|

theorem two_periods_le_armEnvelope (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) (k : ℤ)
    (hk : -2 ≤ k) (hk' : k ≤ 0) :
    |wallPeriodCost hPF hp hMoment hμ I o j k ω| +
        |wallPeriodCost hPF hp hMoment hμ I o j (k + 1) ω| ≤
      armEnvelope hPF hp hMoment hμ I o j ω := by
  have hpair : ({k, k + 1} : Finset ℤ) ⊆ Finset.Icc (-2 : ℤ) 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    rcases hx with rfl | rfl <;> constructor <;> omega
  have hne : k ≠ k + 1 := by omega
  calc
    _ = ∑ x ∈ ({k, k + 1} : Finset ℤ), |wallPeriodCost hPF hp hMoment hμ I o j x ω| := by
      rw [Finset.sum_pair hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => abs_nonneg _)

/-- Pathwise form of (improvement:primary:eq1): on the event that both cuts are actual meetings,
the residual arms of slot `i` are at most `s/2 + (1+s)8r` times the corrected periods `−2, …, 1`
of the two neighbouring walls. -/
theorem abs_residualArms_le (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (h : Recipes.Primary.PhaseExact I o) (hi : CutHit I o i ω) (hi' : CutHit I o (i + 1) ω) :
    |residualArms hPF hp hMoment hμ I o i ω| ≤
      (Recipes.Primary.slope I / 2 + Recipes.Primary.heightRadius I) *
        (armEnvelope hPF hp hMoment hμ I o i ω + armEnvelope hPF hp hMoment hμ I o (i + 1) ω) := by
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hR : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  have hR0 : 0 ≤ Recipes.Primary.heightRadius I := by rw [hR]; positivity
  have hR2 : Recipes.Primary.heightRadius I ≤ Recipes.Primary.slope I / 2 := by
    rw [hR, hsl]
    linarith only [hs0, mul_lt_mul_of_pos_left hs1 hs0]
  have hcl := abs_le.mp (cut_wall_clock I o i ω hi)
  have hcr := abs_le.mp (cut_wall_clock I o (i + 1) ω hi')
  have hθ := wallHeight_primary I o i h ω
  have hθ' := wallHeight_primary I o (i + 1) h ω
  have hφ := phase_div_mem I (Gauges.wallCopy I (primaryKey o) i) ω
  have hφ' := phase_div_mem I (Gauges.wallCopy I (primaryKey o) (i + 1)) ω
  have ha : (primaryWall I o i ω).1.2 (primaryCenter I o i (Recipes.Primary.primaryRow I i) ω) =
      ((i : ℝ) + 1 / 2) * Recipes.Primary.slope I - ((i : ℝ) * Recipes.Primary.slope I +
        ((Gauges.phase I (Gauges.wallCopy I (primaryKey o) i) ω : ℕ) : ℝ) /
          ((I.plan.phaseSize : ℕ) : ℝ)) := by
    rw [center_clock, hθ]
    rfl
  have hb : (primaryWall I o (i + 1) ω).1.2
      (primaryCenter I o (i + 1) (Recipes.Primary.primaryRow I i) ω) =
      ((i : ℝ) + 1 / 2) * Recipes.Primary.slope I - (((i : ℝ) + 1) * Recipes.Primary.slope I +
        ((Gauges.phase I (Gauges.wallCopy I (primaryKey o) (i + 1)) ω : ℕ) : ℝ) /
          ((I.plan.phaseSize : ℕ) : ℝ)) := by
    rw [center_clock, hθ']
    simp only [Recipes.Primary.primaryRow]
    push_cast
    ring
  rw [hθ] at hcl
  rw [hθ'] at hcr
  push_cast at hcr
  have hLb := Recipes.Primary.abs_arm_le I.f.h (primaryEnvironment I o ω) (primaryWall I o i ω)
    (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) i ω) ((cutPair I o i ω).2 : ℝ)
    (primaryCenter I o i (Recipes.Primary.primaryRow I i) ω)
    (Recipes.Primary.slope I / 2 + Recipes.Primary.heightRadius I)
    (armEnvelope hPF hp hMoment hμ I o i ω)
    (by rw [ha]; linarith only [hR2, hcl.1, hcl.2])
    (by rw [ha]; linarith only [hR2, hcl.1, hcl.2])
    (by linarith)
    (by linarith only [hs0, hs1, hsl, hR2, hcl.1, hcl.2, hφ.1, hφ.2])
    (by linarith only [hs0, hs1, hsl, hR2, hcl.1, hcl.2, hφ.1, hφ.2])
    (fun k hk hk' => two_periods_le_armEnvelope hPF hp hMoment hμ I o i ω k hk hk')
  have hRb := Recipes.Primary.abs_arm_le I.f.h (primaryEnvironment I o ω)
    (primaryWall I o (i + 1) ω)
    (phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (i + 1) ω)
    (primaryCenter I o (i + 1) (Recipes.Primary.primaryRow I i) ω)
    ((cutPair I o (i + 1) ω).2 : ℝ)
    (Recipes.Primary.slope I / 2 + Recipes.Primary.heightRadius I)
    (armEnvelope hPF hp hMoment hμ I o (i + 1) ω)
    (by rw [hb]; linarith only [hR2, hcr.1, hcr.2])
    (by rw [hb]; linarith only [hR2, hcr.1, hcr.2])
    (by linarith)
    (by rw [hb]; linarith only [hs0, hs1, hsl, hφ'.1, hφ'.2])
    (by rw [hb]; linarith only [hs0, hs1, hsl, hφ'.1, hφ'.2])
    (fun k hk hk' => two_periods_le_armEnvelope hPF hp hMoment hμ I o (i + 1) ω k hk hk')
  calc
    |residualArms hPF hp hMoment hμ I o i ω| ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add hLb hRb

/-! ### I8 from I2 -/

/-- **I8 from I2.** `E|E_i| ≤ 8 Cg s`, where `Cg` is I2's constant. -/
theorem error_bound_of
    (hI2 : ∃ Cg : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
        (k : ℤ),
        Integrable (fun ω => P2.correctedPeriod I.f.h (Gauges.environment I w ω)
          (Gauges.road I w c ω) (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k)
          (I.Q F) ∧
        (∫ ω, |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
          (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k| ∂I.Q F) ≤
          Cg.at I * I.β) :
    ∃ C₁ : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o : Fin 2) (i : ℤ),
        Integrable (error hPF hp hMoment hμ I o i) (I.Q F) ∧
        (∫ ω, |error hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ C₁.at I * (I.request.s : ℝ) := by
  obtain ⟨Cg, hCg⟩ := hI2
  refine ⟨fun f H Cnet => 8 * Cg f H Cnet, ?_⟩
  intro S I hI o i
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hβ := I.β_pos
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hC : ∀ j k : ℤ, Integrable (wallPeriodCost hPF hp hMoment hμ I o j k) (I.Q F) ∧
      (∫ ω, |wallPeriodCost hPF hp hMoment hμ I o j k ω| ∂I.Q F) ≤ Cg.at I * I.β :=
    fun j k => hCg S I hI (primaryKey o) (Gauges.wallCopy I (primaryKey o) j) k
  have hCg0 : 0 ≤ Cg.at I := by
    have h0 := (integral_nonneg (fun ω => abs_nonneg
      (wallPeriodCost hPF hp hMoment hμ I o 0 0 ω)) (μ := I.Q F)).trans (hC 0 0).2
    exact nonneg_of_mul_nonneg_left h0 hβ
  have henv : ∀ j : ℤ, Integrable (armEnvelope hPF hp hMoment hμ I o j) (I.Q F) ∧
      (∫ ω, armEnvelope hPF hp hMoment hμ I o j ω ∂I.Q F) ≤ 4 * (Cg.at I * I.β) := by
    intro j
    have hint : ∀ k ∈ Finset.Icc (-2 : ℤ) 1,
        Integrable (fun ω => |wallPeriodCost hPF hp hMoment hμ I o j k ω|) (I.Q F) :=
      fun k _ => (hC j k).1.abs
    refine ⟨integrable_finsetSum _ hint, ?_⟩
    unfold armEnvelope
    rw [integral_finsetSum _ hint]
    calc ∑ k ∈ Finset.Icc (-2 : ℤ) 1, (∫ ω, |wallPeriodCost hPF hp hMoment hμ I o j k ω| ∂I.Q F)
        ≤ ∑ k ∈ Finset.Icc (-2 : ℤ) 1, Cg.at I * I.β :=
          Finset.sum_le_sum fun k _ => (hC j k).2
      _ = 4 * (Cg.at I * I.β) := by
          rw [Finset.sum_const, Int.card_Icc]
          norm_num
  set L : ℝ := Recipes.Primary.slope I / 2 + Recipes.Primary.heightRadius I with hLdef
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hR : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  have hL0 : 0 ≤ L := by
    rw [hLdef, hR, hsl]
    positivity
  have hLs : L ≤ (I.plan.g.s : ℝ) := by
    rw [hLdef, hR, hsl]
    linarith only [hs0, mul_lt_mul_of_pos_left hs1 hs0]
  have hbound : ∀ᵐ ω ∂I.Q F, ‖error hPF hp hMoment hμ I o i ω‖ ≤
      L / I.β * (armEnvelope hPF hp hMoment hμ I o i ω +
        armEnvelope hPF hp hMoment hμ I o (i + 1) ω) := by
    filter_upwards [ae_cutHit I hPF hI o] with ω hω
    have ha := abs_residualArms_le hPF hp hMoment hμ I o i ω h (hω i) (hω (i + 1))
    rw [Real.norm_eq_abs]
    unfold error
    rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
    calc |residualArms hPF hp hMoment hμ I o i ω| ≤ L * (armEnvelope hPF hp hMoment hμ I o i ω +
          armEnvelope hPF hp hMoment hμ I o (i + 1) ω) := ha
      _ = L / I.β * (armEnvelope hPF hp hMoment hμ I o i ω +
          armEnvelope hPF hp hMoment hμ I o (i + 1) ω) * I.β := by
          field_simp
  have hgint : Integrable (fun ω => L / I.β * (armEnvelope hPF hp hMoment hμ I o i ω +
      armEnvelope hPF hp hMoment hμ I o (i + 1) ω)) (I.Q F) :=
    ((henv i).1.add (henv (i + 1)).1).const_mul _
  have hmeas := (measurable_error hPF hp hMoment hμ I o i).aestronglyMeasurable (μ := I.Q F)
  refine ⟨hgint.mono' hmeas hbound, ?_⟩
  calc (∫ ω, |error hPF hp hMoment hμ I o i ω| ∂I.Q F)
      ≤ ∫ ω, L / I.β * (armEnvelope hPF hp hMoment hμ I o i ω +
          armEnvelope hPF hp hMoment hμ I o (i + 1) ω) ∂I.Q F :=
        integral_mono_ae (hgint.mono' hmeas hbound).abs hgint
          (hbound.mono fun ω hω => by rwa [Real.norm_eq_abs] at hω)
    _ = L / I.β * ((∫ ω, armEnvelope hPF hp hMoment hμ I o i ω ∂I.Q F) +
          ∫ ω, armEnvelope hPF hp hMoment hμ I o (i + 1) ω ∂I.Q F) := by
        rw [integral_const_mul, integral_add (henv i).1 (henv (i + 1)).1]
    _ ≤ L / I.β * (4 * (Cg.at I * I.β) + 4 * (Cg.at I * I.β)) :=
        mul_le_mul_of_nonneg_left (add_le_add (henv i).2 (henv (i + 1)).2)
          (div_nonneg hL0 hβ.le)
    _ = 8 * Cg.at I * L := by
        field_simp
        ring
    _ ≤ 8 * Cg.at I * (I.plan.g.s : ℝ) :=
        mul_le_mul_of_nonneg_left hLs (by positivity)
    _ = StructuralConstant.at (fun f H Cnet => 8 * Cg f H Cnet) I * (I.request.s : ℝ) := by
        rw [← hI.geometry_s]
        simp only [StructuralConstant.at]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
