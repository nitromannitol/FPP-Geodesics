/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Metric.Moving
public import AhlbergHoffman.Statements.AssumptionA1

/-!
# The `metric` lemma: uniform shape estimates, ergodicity, integrability

* `ae_abs_passageTime_sub_le`: on one event, for every `ε > 0` there is `K` with
  `|T(x, y) - μ(y - x)| ≤ ε (|x| + |y|) + K` for all `x, y` (from the moving-root estimate and the
  shape theorem at the finitely many remaining roots);
* `ae_boxshape`: the box shape estimate, `max_{x, y ∈ [-Rn, Rn]²} |T(x, y) - μ(y - x)| = o(n)`;
* `ae_eq_const_of_comp_ae_eq`: the lattice action on the i.i.d. environment is ergodic: an
  invariant function is almost surely constant;
* `integrable_passageTime_of_assumptionA1`: every fixed `T(x, y)` is integrable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

variable {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm}

/-- **Uniform shape estimate.** Almost surely, for every `ε > 0` there is `K` with
`|T(x, y) - μ(y - x)| ≤ ε (|x| + |y|) + K` for all `x, y`. -/
theorem ae_abs_passageTime_sub_le [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ x y : ℤ × ℤ,
      |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤
        ε * (‖toPlane x‖ + ‖toPlane y‖) + K := by
  classical
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ x in cofinite, ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤
        (1 / ((k : ℝ) + 1)) * max ‖toPlane x‖ ‖toPlane z‖ :=
    ae_all_iff.2 fun k => ae_eventually_abs_passageTime_sub_le hP hμ (by positivity)
  filter_upwards [h1, ae_forall_root_tendsto hP hμ] with ω h1 h2 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), ∀ x ∉ S, ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤
        (1 / ((k : ℝ) + 1)) * max ‖toPlane x‖ ‖toPlane z‖ :=
    ⟨(Filter.eventually_cofinite.1 (h1 k)).toFinset, fun x hx => by simpa using hx⟩
  choose K hK0 hK using fun x => exists_bound_of_tendsto
    (f := fun z => (passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)) (h2 x) hε
  refine ⟨∑ x ∈ S, K x, Finset.sum_nonneg fun x _ => hK0 x, fun x y => ?_⟩
  have hsum0 : 0 ≤ ∑ x ∈ S, K x := Finset.sum_nonneg fun x _ => hK0 x
  have hz : x + (y - x) = y := by abel
  have hzP : toPlane (y - x) = toPlane y - toPlane x := toPlane_sub y x
  have hnz : ‖toPlane y - toPlane x‖ ≤ ‖toPlane x‖ + ‖toPlane y‖ := by
    have := norm_sub_le (toPlane y) (toPlane x)
    linarith
  by_cases hx : x ∈ S
  · have := hK x (y - x)
    rw [hz, hzP] at this
    have hKx : K x ≤ ∑ x ∈ S, K x := Finset.single_le_sum (fun x _ => hK0 x) hx
    nlinarith [mul_le_mul_of_nonneg_left hnz hε.le]
  · have := hS x hx (y - x)
    rw [hz, hzP] at this
    have hmax : max ‖toPlane x‖ ‖toPlane y - toPlane x‖ ≤ ‖toPlane x‖ + ‖toPlane y‖ :=
      max_le (by linarith [norm_nonneg (toPlane y)]) hnz
    have hk' : 1 / ((k : ℝ) + 1) * max ‖toPlane x‖ ‖toPlane y - toPlane x‖ ≤
        ε * (‖toPlane x‖ + ‖toPlane y‖) :=
      mul_le_mul hk.le hmax (le_max_of_le_left (norm_nonneg _)) hε.le
    linarith

/-- **The box shape estimate.** For every fixed `R`, almost surely
`max_{x, y ∈ [-Rn, Rn]²} |T(x, y) - μ(y - x)| = o(n)`. -/
theorem ae_boxshape [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hμ : IsShapeNorm P μ) (R : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (Shape.supNorm x : ℝ) ≤ R * n → (Shape.supNorm y : ℝ) ≤ R * n →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * n := by
  filter_upwards [ae_abs_passageTime_sub_le hP hμ] with ω hω ε hε
  obtain ⟨K, hK0, hK⟩ := hω (ε / (8 * (|R| + 1))) (by positivity)
  filter_upwards [eventually_ge_atTop ⌈2 * K / ε⌉₊] with n hn x y hx hy
  have hn' : 2 * K / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hKn : K ≤ ε / 2 * n := by
    rw [div_le_iff₀ hε] at hn'
    linarith
  have hRn : R * n ≤ |R| * n := mul_le_mul_of_nonneg_right (le_abs_self R) (Nat.cast_nonneg n)
  have hxn := (norm_toPlane_le_two_mul_supNorm x).trans (by linarith : 2 * (Shape.supNorm x : ℝ) ≤
    2 * (|R| * n))
  have hyn := (norm_toPlane_le_two_mul_supNorm y).trans (by linarith : 2 * (Shape.supNorm y : ℝ) ≤
    2 * (|R| * n))
  have h1 := hK x y
  have h2 : ε / (8 * (|R| + 1)) * (‖toPlane x‖ + ‖toPlane y‖) ≤ ε / 2 * n := by
    have h3 : ‖toPlane x‖ + ‖toPlane y‖ ≤ 4 * (|R| + 1) * n := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc ε / (8 * (|R| + 1)) * (‖toPlane x‖ + ‖toPlane y‖)
        ≤ ε / (8 * (|R| + 1)) * (4 * (|R| + 1) * n) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε / 2 * n := by field_simp; ring
  linarith

/-- **Ergodicity of the lattice action**: a strongly measurable
function of the i.i.d. environment, almost surely invariant under one nonzero lattice shift, is
almost surely constant. -/
theorem ae_eq_const_of_comp_ae_eq [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    {f : Config → X} (hf : AEStronglyMeasurable f P) {v : ℤ × ℤ} (hv : v ≠ 0)
    (h : ∀ᵐ ω ∂P, f (envAct v ω) = f ω) : ∃ c, ∀ᵐ ω ∂P, f ω = c := by
  obtain ⟨c, hc⟩ := (Bridge.ergodic_edgeShift hv hP).ae_eq_const_of_ae_eq_comp_ae hf h
  exact ⟨c, hc⟩

/-- Every fixed passage time is integrable under A1. -/
theorem integrable_passageTime_of_assumptionA1 [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (x y : ℤ × ℤ) : Integrable (fun ω => (passageTime ω x y : ℝ)) P := by
  obtain ⟨F, hF, hiid, -, hmom⟩ := hP
  exact Shape.integrable_passageTime hiid hmom x y

end AhlbergHoffman.R418
