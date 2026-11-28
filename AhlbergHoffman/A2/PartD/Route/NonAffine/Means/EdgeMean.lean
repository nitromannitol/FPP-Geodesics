/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.NonAffine.Means.EdgeTail
public import AhlbergHoffman.Infra.WeakLimit
public import AhlbergHoffman.R418.Exist.Limit
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.A2.Core

/-!
# Convergence of the edge means along a weakly convergent subsequence

Uniform integrability of `b̃(0, e)` along the mixtures `Q_m^#` comes from the tail bound of
`EdgeTail.lean` (`|b^{(u)}(0, e)| ≤ T_ω(u, u + e)`, stationarity, integrability of `T(0, e)`); then the weak
limit of expectations (`WeakLimit.tendsto_integral_of_tendsto_of_uniformIntegrable`) applies.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- **Convergence of the mean slope** (uniform integrability): along a weakly
convergent subsequence, `E_{Q_m^#}[b̃(0, e)] → E_{Q^#}[b̃(0, e)]` for `e ∈ {e₁, e₂}` (`|b^{(u)}(0, e)| ≤ ω_{u,u+e}`,
bounded in `L^{2+ε}(Q_m^#)` by the moment condition in A2 and Jensen, hence uniformly integrable). -/
theorem tendsto_integral_edge_mixture_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ) (Q : Measure (Config × CocycleSpace))
    (hmix : IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q) :
    ∀ e ∈ ({(1, 0), (0, 1)} : Set (ℤ × ℤ)), Tendsto (fun m =>
      ∫ x, x.2.1 0 e ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop (𝓝 (∫ x, x.2.1 0 e ∂Q)) := by
  intro e _
  have hmp : ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P := hP.ergodic.1
  have i1 : BorelSpace Config := Pi.borelSpace
  have i2 : BorelSpace (ℤ × ℤ → ℤ × ℤ → ℝ) := Pi.borelSpace
  have i3 : BorelSpace (ℤ × ℤ → ℤ × ℤ) := Pi.borelSpace
  have i4 : BorelSpace CocycleSpace := Prod.borelSpace
  have i5 : BorelSpace (Config × CocycleSpace) := Prod.borelSpace
  have i6 : TopologicalSpace.PseudoMetrizableSpace (Config × CocycleSpace) := inferInstance
  have i7 : TopologicalSpace.SeparableSpace (Config × CocycleSpace) := inferInstance
  have hq0 : ∀ m, (P.prod (uniformBox (L m))) (S m) ≠ 0 := fun m =>
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hqs) (hq m)).ne'
  have hqt : ∀ m, (P.prod (uniformBox (L m))) (S m) ≠ ∞ := fun m => measure_ne_top _ _
  have hprob : ∀ m, IsProbabilityMeasure (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) := fun m =>
    ⟨empMixture_univ P hHm hBm (S m) (L m) (hS m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) (hq0 m) (hqt m)⟩
  let ν : ℕ → ProbabilityMeasure (Config × CocycleSpace) := fun m =>
    ⟨empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))), hprob (φ m)⟩
  have hQ : IsProbabilityMeasure Q := by
    have h1 := hmix (BoundedContinuousFunction.const _ 1)
    have h2 : Tendsto (fun m => ∫ x, (BoundedContinuousFunction.const (Config × CocycleSpace) (1 : ℝ)) x
        ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ m))))) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun m => ?_
      have := hprob (φ m)
      simp
    have h3 := tendsto_nhds_unique h1 h2
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h3
    refine ⟨?_⟩
    exact (ENNReal.toReal_eq_one_iff _).1 h3
  have hν : Tendsto ν atTop (𝓝 (⟨Q, hQ⟩ : ProbabilityMeasure (Config × CocycleSpace))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hmix
  have hui : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∫⁻ x, ENNReal.ofReal (|x.2.1 0 e| - M)
      ∂(ν n : Measure (Config × CocycleSpace)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := R418.Exist.exists_lintegral_ofReal_sub_le
      (integrable_passageTime_of_moment hP.moment 0 e) (ε := qs * ε) (by positivity)
    refine ⟨M, hM0, fun n => ?_⟩
    refine (lintegral_tail_empMixture hHm hBm hmp hBH (S (φ n)) (L (φ n)) (hS (φ n)) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq (φ n))) e M).trans ?_
    calc _ ≤ (ENNReal.ofReal qs)⁻¹ * ENNReal.ofReal (qs * ε) :=
          mul_le_mul' (ENNReal.inv_le_inv.2 (hq (φ n))) hM
      _ = ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_mul hqs.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hqs).ne' ENNReal.ofReal_ne_top, one_mul]
  exact (WeakLimit.tendsto_integral_of_tendsto_of_uniformIntegrable hν (continuous_edgeCoord e)
    hui).2

end AhlbergHoffman.A2.PartD
