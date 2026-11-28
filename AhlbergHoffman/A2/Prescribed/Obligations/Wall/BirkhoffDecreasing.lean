/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# Birkhoff sums of a decreasing dominated family are eventually small
Part II, Section 3.1 ("backward Birkhoff bounds the upper limit after division by k by E[V_{0,m} | I_q]; on the common event for all m these conditional means decrease to zero by 2 D_0 in L^1").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Birkhoff sums of a decreasing dominated family are eventually small** (Part II, Section 3.1). Let `T`
preserve a probability measure `P`, and `f m` be nonnegative measurable functions dominated by an integrable `g`, almost
surely decreasing in `m` to `0`. Then, almost surely, for every `ε > 0` there are `m` and `K` such that
`Σ_{j<k} f m (T^j a) ≤ ε k` for all `k ≥ K`. -/
theorem ae_exists_birkhoffSum_le_of_decreasing {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (T : α → α) (hT : MeasurePreserving T P P) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ m, Measurable (f m)) (hg : Integrable g P)
    (hf0 : ∀ᵐ a ∂P, ∀ m, 0 ≤ f m a ∧ f m a ≤ g a)
    (_hanti : ∀ᵐ a ∂P, ∀ m, f (m + 1) a ≤ f m a)
    (hlim : ∀ᵐ a ∂P, Tendsto (fun m => f m a) atTop (𝓝 0)) :
    ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ∃ m K : ℕ, ∀ k : ℕ, K ≤ k →
      ∑ j ∈ Finset.range k, f m (T^[j] a) ≤ ε * k := by
  classical
  -- monotonicity in `m` (`hanti`) is not needed: the conditional means are compared through
  -- their integrals
  have hdom : ∀ m, ∀ᵐ a ∂P, ‖f m a‖ ≤ g a := fun m => by
    filter_upwards [hf0] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (ha m).1]
    exact (ha m).2
  have hfi : ∀ m, Integrable (f m) P := fun m =>
    hg.mono' (hf m).aestronglyMeasurable (hdom m)
  -- the integrals of `f m` tend to `0` by dominated convergence
  have hint : Tendsto (fun m => ∫ a, f m a ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (F := f)
      (f := fun _ => (0 : ℝ)) g (fun m => (hfi m).aestronglyMeasurable) hg hdom hlim
    simpa using h
  -- the conditional means `P[f m | invariants T]` are eventually below any `ε`, almost surely
  have hnull : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ a ∂P, ∃ m, (P[f m | MeasurableSpace.invariants T]) a < ε := by
    intro ε hε
    rw [ae_iff]
    set A : Set α := {a | ¬ ∃ m, (P[f m | MeasurableSpace.invariants T]) a < ε} with hA
    have hbound : ∀ m, ε * P.real A ≤ ∫ a, f m a ∂P := fun m => by
      have hnn : 0 ≤ᵐ[P] P[f m | MeasurableSpace.invariants T] :=
        condExp_nonneg (by filter_upwards [hf0] with a ha using (ha m).1)
      have hmk := mul_meas_ge_le_integral_of_nonneg hnn integrable_condExp ε
      rw [integral_condExp (MeasurableSpace.invariants_le T)] at hmk
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hmk
      refine measureReal_mono (fun a ha => ?_)
      by_contra hlt
      exact ha ⟨m, not_le.1 hlt⟩
    have h0 : ε * P.real A ≤ 0 := ge_of_tendsto' hint hbound
    have h1 : P.real A = 0 :=
      le_antisymm (by nlinarith [measureReal_nonneg (μ := P) (s := A)]) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h1
  have hbirk : ∀ᵐ a ∂P, ∀ m, Tendsto (fun k : ℕ => birkhoffAverage ℝ T (f m) k a) atTop
      (𝓝 ((P[f m | MeasurableSpace.invariants T]) a)) :=
    ae_all_iff.2 fun m => AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT (hfi m)
  have hnull' : ∀ᵐ a ∂P, ∀ n : ℕ, ∃ m,
      (P[f m | MeasurableSpace.invariants T]) a < 1 / ((n : ℝ) + 1) :=
    ae_all_iff.2 fun n => hnull _ (by positivity)
  filter_upwards [hbirk, hnull'] with a hb hn ε hε
  obtain ⟨n, hn1⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hn n
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hb m).eventually (gt_mem_nhds (hm.trans hn1)))
  refine ⟨m, max K 1, fun k hk => ?_⟩
  have h1 := hK k (le_trans (le_max_left _ _) hk)
  have hk1 : (0 : ℝ) < k := by exact_mod_cast (le_trans (le_max_right _ _) hk)
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul] at h1
  rw [inv_mul_lt_iff₀ hk1] at h1
  linarith

end AhlbergHoffman.A2.Prescribed
