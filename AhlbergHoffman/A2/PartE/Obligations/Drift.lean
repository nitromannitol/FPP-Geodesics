/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.PartE.Obligations.Crossing
public import AhlbergHoffman.A2.PartE.Obligations.Atkinson
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import AhlbergHoffman.A2.PartE.Route.AtkinsonAe
import AhlbergHoffman.A2.PartE.Route.CrossOrbit
import AhlbergHoffman.A2.PartE.Route.DriftBox
import AhlbergHoffman.A2.PartE.Route.DriftChord
import AhlbergHoffman.A2.PartE.Route.DriftLinear
import AhlbergHoffman.A2.PartE.Route.DriftRecurrent
import AhlbergHoffman.A2.PartE.Route.DriftSmall
import AhlbergHoffman.A2.PartE.Route.DriftSum
import AhlbergHoffman.A2.PartE.Route.RecurrentBound

/-!
# The observable `f`, zero conditional drift and the recurrent bound

The first two steps of the gap-emptiness theorem.
The observable `f(χ) = (b_{t^+} - B_a)(x̃_0^-, x̃_{-1}^-)` is `driftObservable D` (`B_a = b_0`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **Integrability of the observable:** `f ∈ L¹(P_+)`. The argument: `|f(χ)| ≤ 2 W_{K_2}(ω)` and `∫ ds dt ≤ 24 W_{K_2}(ω)` on the fibre over `ω`, so `∫ |f| dM ≤ 48 E[W_{K_2}²] < ∞` (assumption A2 (ii)). -/
theorem integrable_driftObservable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    Integrable (driftObservable D) (plusMeasure P D Ω u) := by
  exact integrable_driftObservable_route P hP hD hG hΩ

/-- **Zero conditional drift:** `E_{P_+}[f | 𝓘_{S⁻¹}] = 0` `P_+`-almost surely. The argument: `S_N^{(-)}(χ) = (b_{t^+} - B_a)(x̃_0^-, x̃_{-N}^-)` (parametrization lemma), `|S_N^{(-)}| ≤ |(b - a)(x̃_{-N}^- - x̃_0^-)| + o(N)` on `Σ_good^+` (the segment bound extended to `b_u`), `(b - a)(u_J) = 0`, so `N⁻¹ S_N^{(-)} → 0` and Birkhoff's theorem applies. -/
theorem condExp_driftObservable_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    (plusMeasure P D Ω u)[driftObservable D | MeasurableSpace.invariants (crossBack D)] =ᵐ[plusMeasure P D Ω u] 0 := by
  exact condExp_driftObservable_eq_zero_route P hP hab hGa hGb hD hG hΩ hμ hu

/-- **The recurrent bound:** for `P_+`-a.e. `χ` there are `M_0(χ) < ∞` and infinitely many `N` with `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ M_0` and `|(B_a - b_{t^-})(x̃_0^-, x̃_{-N}^+)| ≤ M_0` (`B_a = b_0`, `t^+ = sideTime false`, `t^- = sideTime true`). The argument: the induced recurrence lemma on `(Σ_cross^+, S⁻¹, P_+)` with `U = U_M^0` and `ε = 1`, then the parametrization lemma on the gap of `K(ω)` containing `t`. -/
theorem ae_recurrent_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M₀ : ℝ, ∃ᶠ N : ℕ in atTop,
      |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ M₀ ∧
        |D.b ξ.ω 0 (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ)))| ≤ M₀ := by
  exact ae_recurrent_bound_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-! ### Step 1: the observable `f`, integrability and zero conditional drift -/

/-- **The observable `f` is Borel:** `f(χ) = (b_{t^+(ω)} - B_a)(x̃_0^-(χ), x̃_{-1}^-(χ))` (`driftObservable`, `B_a = b_0`) is Borel: on the event `ω ∈ Ω` it agrees with a Borel function on the space of crossing states, hence it is almost everywhere measurable for `P_+`, which is carried by `{ω ∈ Ω}` (`Σ_cross^+ ⊆ Σ_cross`, whose environments lie in `Ω`). The argument: `t^+(ω)` and `b_t(x, y)` are Borel in `(ω, t)` (parametrization lemma: `t^+ = lim_n inf ({𝔏} ∪ {V(g) : V(g) ≥ t - 1/n})`, with `0, 𝔏 ∈ K(ω)` and the parameters in `[0, 𝔏]` on `Ω`), and `χ ↦ x̃_0^-(χ), x̃_{-1}^-(χ)` is a Borel function with countable range (the cell, the edge and the successor map `measurable_crossingSuccessor`). -/
theorem aemeasurable_driftObservable (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (_hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    AEMeasurable (driftObservable D) (plusMeasure P D Ω u) := by
  exact aemeasurable_driftObservable_route P hD hG

/-- **The `S`-orbit of the backward iterates** `S^{-n} χ = (S⁻¹)^n χ` (`crossBack`, a lattice translation of the fixed-environment orbit by `z_{-n}(χ)`, `zPos`): for `P_+`-almost every `χ` and every `n ≥ 0`, the state `S^{-n}χ` is at the reference cell (`q = 0`), lives in the environment `θ_{z_{-n}(χ)} ω`, at the parameter `r_{z_{-n}(χ)}(t)` of the original state, and its `k`-th crossed vertices are those of `χ` of index `k - n` moved by `-z_{-n}(χ)`: `x̃_k^∓(S^{-n}χ) = x̃_{k-n}^∓(χ) - z_{-n}(χ)`. The argument: `S⁻¹` is the translated successor (`translateState`, the marked shift `Φ_z(ω, t, s) = (θ_z ω, r_z(t), (s - a_t(z)) / m_z(t))` of the parametrization lemma), whose profile covariance (`TransAt`, almost surely by `ae_levelMeasure_transAt`) gives `crossingSuccessor_cov`/`crossingPredecessor_cov`; `goodTimes_covariant` and `nodes_covariant` of `IsContourEvent` keep `t ∈ 𝒟(ω)` and the nodes under the shifts; the successive marked shifts compose (`r_w^{θ_z ω} ∘ r_z^ω = r_{z+w}^ω`) and the exceptional null set is `S`-invariant. The inputs are the invariance of `P_+` under `S`, `ae_rParam_comp_route` (the composition of the marked shifts) and `map_env_plusMeasure_ac` (to carry the almost sure covariance of the environment over to `P_+`). -/
theorem ae_crossBack_iterate_orbit (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℕ,
      ((crossBack D)^[n] ξ).q = 0 ∧
        ((crossBack D)^[n] ξ).ω = latticeShift (zPos D ξ (-(n : ℤ))) ξ.ω ∧
          ((crossBack D)^[n] ξ).t = rParam D.L D.b ξ.ω (zPos D ξ (-(n : ℤ))) ξ.t ∧
            ∀ k : ℤ,
              xMinus D ((crossBack D)^[n] ξ) k = xMinus D ξ (k - (n : ℤ)) - zPos D ξ (-(n : ℤ)) ∧
                xPlus D ((crossBack D)^[n] ξ) k = xPlus D ξ (k - (n : ℤ)) - zPos D ξ (-(n : ℤ)) := by
  exact ae_crossBack_iterate_orbit_route P hP hD hΩ u

/-- **The observable along the backward orbit:** `f(S^{-j}χ) = (b_{t^+(ω)} - B_a)(x̃_{-j}^-, x̃_{-(j+1)}^-)` for `P_+`-almost every `χ` and every `j ≥ 0` (`B_a = b_0`, `t^+ = sideTime false` of the original state `χ`). The argument: by the parametrization lemma, `b^{θ_z ω}_{r_z(t)}(x - z, y - z) = b^ω_t(x, y)` and `t^+(θ_z ω) = r_z(t^+(ω))` (`r_z` maps `K(ω)` onto `K(θ_z ω)` increasingly: field `nodes_covariant` of `IsContourEvent`), applied to the orbit bookkeeping above (`x̃_0^-(S^{-j}χ) = x̃_{-j}^-(χ) - z_{-j}(χ)`, `x̃_{-1}^-(S^{-j}χ) = x̃_{-j-1}^-(χ) - z_{-j}(χ)`). -/
theorem ae_driftObservable_crossBack_iterate (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ j : ℕ,
      driftObservable D ((crossBack D)^[j] ξ) =
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ (-(j : ℤ))) (xMinus D ξ (-(j : ℤ) - 1)) -
          D.b ξ.ω 0 (xMinus D ξ (-(j : ℤ))) (xMinus D ξ (-(j : ℤ) - 1)) := by
  exact ae_driftObservable_crossBack_iterate_route P hP hD hΩ

/-- **The backward Birkhoff sum telescopes:** for `P_+`-almost every `χ` and every `N ≥ 0`, `S_N^{(-)}(χ) = ∑_{j<N} f(S^{-j}χ) = (b_{t^+(ω)} - B_a)(x̃_0^-(χ), x̃_{-N}^-(χ))` (`B_a = b_0`, `t^+ = sideTime false`). The argument: the previous lemma gives the summands `(b_{t^+} - B_a)(x̃_{-j}^-, x̃_{-(j+1)}^-)`, and `b_{t^+}`, `B_a = b_0` are additive cocycles on `Ω` (parametrization lemma), so the sum telescopes. -/
theorem ae_sum_driftObservable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (_hGa : IsCanonicalFamily P Ga a)
    (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, driftObservable D ((crossBack D)^[j] ξ) =
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) := by
  exact ae_sum_driftObservable_route P hP hD hΩ

/-- **Localization in `K_2`** (cell form): for a crossing state at the reference cell (`q = 0`, as for every state of `Σ_cross`), the higher endpoint `x̃_0^-` of the crossed edge lies in the box `K_1 = [-1, 1]² ∩ ℤ²` (a corner of the reference square `[0, 1]²`) and the higher endpoint `x̃_{-1}^-` of the next crossed edge (`S⁻¹` moves to the adjacent square `q + step i`, `step i ∈ {(0,-1), (1,0), (0,1), (-1,0)}`) lies in `[-1, 2]² ∩ ℤ² ⊆ K_2`. The argument: the crossed squares are the reference square and its neighbour, whose corners lie in `[-1, 2]²`. -/
theorem xMinus_mem_box {D : VarData} {ξ : CrossState D} (hq : ξ.q = 0) :
    xMinus D ξ 0 ∈ Shape.box 1 ∧ xMinus D ξ (-1) ∈ Shape.box 2 := by
  exact xMinus_mem_box_route hq

/-- **The pointwise bound** `|f(χ)| ≤ 2 T_ω(x̃_0^-, x̃_{-1}^-) ≤ 2 W_{K_2}(ω)` for every state `χ ∈ Σ_cross` (`W_{K_R}` is `boxWeight`, the total weight of the edges of the box `K_R`; the passage time of two vertices of `K_2` is at most the weight of a monotone staircase path of `K_2`). The argument: `|b_t(x, y)| ≤ T(x, y)` for `t ∈ [0, 𝔏]` (parametrization lemma, applied at `t^+(ω)` and `0`), the localization in `K_2`, and `T(x, y) ≤ W_{K_2}(ω)` for `x, y ∈ K_2`. -/
theorem abs_driftObservable_le (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) :
    |driftObservable D ξ| ≤ 2 * (passageTime ξ.ω (xMinus D ξ 0) (xMinus D ξ (-1)) : ℝ) ∧
      (passageTime ξ.ω (xMinus D ξ 0) (xMinus D ξ (-1)) : ℝ) ≤ boxWeight ξ.ω 2 := by
  exact abs_driftObservable_le_route P hΩ hξ

/-- **The weight bound** (cell form): the environment marginal of the measure `M` on `Σ_cross` has density at most `4 W_{K_1}(ω)` with respect to `P`: `∫_{Σ_cross} ds dt ≤ 4 W_{K_1}(ω)` on the fibre over `ω` (the triangle form has the constant `24 W_{K_2}` for the six edges of the triangulation; the cell form has the four edges of the reference square, each with `∫ |a_t(x⁻) - a_t(x⁺)| dt ≤ 4 T(x⁻, x⁺) ≤ 4 ω_e`, and the four edges are distinct edges of `E(K_1)`). The argument: the parametrization lemma, `∫_0^𝔏 |a_t(y) - a_t(x)| dt ≤ 4 T(x, y)` (`Cur.lintegral_abs_profile_le`, as in `levelMeasure_outSet_lt_top`), `T(x, y) ≤ ω_e` for an edge `e = {x, y}`, and Tonelli for the level measure `P ⊗ dt ⊗ ds` (`currentMeasure_apply`). -/
theorem map_env_crossMeasure_le (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (_hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    (crossMeasure P D Ω).map (fun ξ : CrossState D => ξ.ω) ≤
      P.withDensity (fun ω => ENNReal.ofReal (4 * boxWeight ω 1)) := by
  exact map_env_crossMeasure_le_route P hD

/-- **`W_{K_R} ∈ L²(P)`** for every `R` (`W_{K_R} = boxWeight`, the total weight of the finitely many edges of the box `K_R`). The argument: assumption A2 (ii), `E[ω_e^{2+ε}] < ∞` for every edge, so each edge weight is in `L^{2+ε} ⊆ L²` on a probability space (`memLp_weight`), and a finite sum of `L²` functions is in `L²`. -/
theorem memLp_two_boxWeight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (R : ℕ) : MemLp (fun ω => boxWeight ω R) 2 P := by
  exact memLp_two_boxWeight_route P hP R

/-- **Confinement:** for `χ ∈ Σ_good^+` there is a finite `R(χ)` (an integer) with `x̃_0^-, x̃_{-N}^- ∈ K_{R(χ) N}` for all `N ≥ 1` (that is, all four coordinates have absolute value at most `R(χ) N`). The argument: `x̃_{-N}^- / N → -|v(χ)| u_J` (`goodSet`), so the sequence `x̃_{-N}^- / N` is bounded, and `x̃_0^-` is a fixed vertex. -/
theorem exists_confinement {D : VarData} {G : ContourField} {Gm Ga Gb : Config → Vertex → Ray}
    {Ω : Set Config} {u : Plane} {ξ : CrossState D} (hξ : ξ ∈ goodSet D G Gm Ga Gb Ω u) :
    ∃ R : ℕ, ∀ N : ℕ, 1 ≤ N →
      (|((xMinus D ξ 0).1 : ℝ)| ≤ R * N ∧ |((xMinus D ξ 0).2 : ℝ)| ≤ R * N) ∧
        (|((xMinus D ξ (-(N : ℤ))).1 : ℝ)| ≤ R * N ∧ |((xMinus D ξ (-(N : ℤ))).2 : ℝ)| ≤ R * N) := by
  exact exists_confinement_route hξ

/-- **The Busemann function `B_a = b_0` of `G_a` is linear to `a`, uniformly on boxes:** almost surely, for every `R` and `ε > 0`, for all large `n` and all `x, y ∈ K_{Rn}`, `|b_0(x, y) - a(y - x)| ≤ ε n`. The argument: `b_0 = B_a` is the Busemann function of `G_a(0)` (the variation path, parametrization lemma), `B_a(0, z) = a(z) + o(|z|)` (canonical family; `ae_retained_uniform` with `g = G_a`), and `B_a(x, y) = B_a(0, y) - B_a(0, x)`. -/
theorem ae_busemann_zero_linear (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          |D.b ω 0 x y - a (toPlane (y - x))| ≤ ε * n := by
  exact ae_busemann_zero_linear_route P hGa hD

/-- **The segment bound extends to the interpolating cocycles.** The segment bound for the rays of `𝒪_J` extends to the interpolating cocycles `b_u` for every `u ∈ K(ω)` (`D.nodes`): almost surely, for every `R` and `ε > 0`, for all large `n`, every `u ∈ K(ω)` and all `x, y ∈ K_{Rn}`, `min(a, b)(y - x) - ε n ≤ b_u(x, y) ≤ max(a, b)(y - x) + ε n`. The argument: each `u ∈ K(ω) = cl V(𝒯)` is a limit of parameters `V(g_k)` of rays `g_k ∈ 𝒯 ∩ 𝒪_J` (the variation path: `0` and `𝔏` are accumulation points of the interior parameters), `b_{V(g_k)} = B_{g_k}` satisfies the segment bound with the threshold in `n` independent of the ray (`ae_gap_segment`), and `t ↦ b_t(x, y)` is Lipschitz. -/
theorem ae_nodes_segment (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u ∈ D.nodes ω, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ D.b ω u x y ∧
            D.b ω u x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n := by
  exact ae_nodes_segment_route P hP hab hGa hGb hD

/-- **The gap direction is a contact point of both endpoints:** for a component `J = (a, b)` of `𝒮 \ D` and `u = u_J` (`IsGapDirection`), `a(u_J) = b(u_J) = μ(u_J) > 0`; in particular `(b - a)(u_J) = 0`. The argument: the corner theorem for gaps (`exists_corner_of_isGap`): `J ⊆ int I_{p_J}`, and the endpoints of `J` lie in `I_{p_J}` (`a(p_J) = b(p_J) = 1 = μ(p_J)`), `u_J = p_J / |p_J|`, `μ` is a norm. -/
theorem gapDirection_apply_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    a u = μ.1 u ∧ b u = μ.1 u ∧ 0 < μ.1 u := by
  exact gapDirection_apply_eq_route P hP hab hμ hu

/-- **The drift sum is sublinear on `Σ_good^+`:** `|S_N^{(-)}(χ)| ≤ |(b - a)(x̃_{-N}^- - x̃_0^-)| + o(N)`, where `S_N^{(-)}(χ) = (b_{t^+} - B_a)(x̃_0^-, x̃_{-N}^-)` (`B_a = b_0`): for `P_+`-almost every `χ` and every `ε > 0`, `|S_N^{(-)}(χ)| ≤ |(b - a)(x̃_{-N}^- - x̃_0^-)| + ε N` for all large `N`. The argument: `x̃_0^-, x̃_{-N}^- ∈ K_{R(χ)N}` (confinement), `t^+(ω) ∈ K(ω)` so `b_{t^+}(x, y)` is within `ε N` of the segment `[a, b](y - x)` (the segment bound for `b_u`), `B_a(x, y)` is within `ε N` of `a(y - x)` (linearity of `B_a`), hence `b_{t^+} - B_a` is within `2 ε N` of the segment `[0, (b - a)(y - x)]`; the almost sure events of the last two facts reach `P_+` through `π_Ω # P_+ ≪ P`. -/
theorem ae_abs_driftSum_le (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      |D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
          D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤
        |(b - a) (toPlane (xMinus D ξ (-(N : ℤ)) - xMinus D ξ 0))| + ε * N := by
  exact ae_abs_driftSum_le_route P hP hab hGa hGb hD hΩ

/-- **Sublinearity:** `N⁻¹ S_N^{(-)}(χ) → 0` for `P_+`-almost every `χ`, where `S_N^{(-)}(χ) = (b_{t^+} - B_a)(x̃_0^-, x̃_{-N}^-)` (`B_a = b_0`). The argument: the previous bound gives `|S_N^{(-)}| ≤ |(b - a)(x̃_{-N}^- - x̃_0^-)| + o(N)`; on `Σ_good^+`, `x̃_{-N}^- / N → -|v(χ)| u_J`, so `N⁻¹ (b - a)(x̃_{-N}^- - x̃_0^-) → -|v(χ)| (b - a)(u_J) = 0` because the gap direction is a contact point of both endpoints. -/
theorem ae_tendsto_driftSum_div (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      (D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))))) atTop (𝓝 0) := by
  exact ae_tendsto_driftSum_div_route P hP hab hGa hGb hD hΩ hμ hu

/-! ### Step 2: the sets `U_M^0`, the induced Atkinson recurrence and the recurrent bound -/

/-- **The sets `U_M^0`:** `U_M^0 = {χ ∈ Σ_good^+ : T_ω(x̃_0^-, x̃_0^+) ≤ M}` (`boundedSet`, `M ∈ ℕ`) are Borel and exhaust `Σ_good^+`: `⋃_M U_M^0 = Σ_good^+`. The argument: `Σ_good^+` is Borel, `χ ↦ T_ω(x̃_0^-, x̃_0^+)` is Borel (`ω ↦ T_ω(x, y)` is measurable and `x̃_0^∓` have countable range), and a finite real number is at most some integer `M`. -/
theorem measurableSet_boundedSet_and_iUnion (P : Measure Config) [IsProbabilityMeasure P]
    (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    (∀ M : ℕ, MeasurableSet (boundedSet D G Gm Ga Gb Ω u M)) ∧
      ⋃ M : ℕ, boundedSet D G Gm Ga Gb Ω u M = goodSet D G Gm Ga Gb Ω u := by
  exact measurableSet_boundedSet_and_iUnion_route P hGm hGa hGb hD hG hΩ hu

/-- **Induced Atkinson recurrence** (`induced_atkinson`) for a measure-preserving map that is inverted by a second measure-preserving map only almost everywhere. Let `T` and `R` preserve the probability measure `μ`, with `R (T x) = x` and `T (R x) = x` for `μ`-almost every `x`, let `f ∈ L¹(μ)` with `E_μ[f | 𝓘_T] = 0` almost surely (`𝓘_T` the σ-algebra of `T`-invariant measurable sets), and let `U` be measurable and `ε > 0`. Then `μ`-almost every `x ∈ U` has `T^n x ∈ U` and `|∑_{j<n} f(T^j x)| < ε` for infinitely many `n`. The argument: restrict to the invariant full-measure subsystem (`exists_invariant_inverse_subsystem`: the points all of whose `T`- and `R`-iterates avoid the null set where the inverse relations fail); this set is invariant under `T` and `R`, where they are mutually inverse bijections, and the invariant σ-algebra of the restriction is computed from that of `T` (a `T`-almost invariant set equals, up to a null set, the strictly invariant set `limsup T^{-n}`); then apply induced Atkinson recurrence for invertible systems to the restricted system. -/
theorem ae_induced_atkinson_of_ae_inverse {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T R : X → X} (hT : MeasurePreserving T μ μ)
    (hR : MeasurePreserving R μ μ) (hRT : ∀ᵐ x ∂μ, R (T x) = x) (hTR : ∀ᵐ x ∂μ, T (R x) = x)
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] 0)
    {U : Set X} (hU : MeasurableSet U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, T^[n] x ∈ U ∧ |∑ j ∈ Finset.range n, f (T^[j] x)| < ε := by
  exact ae_induced_atkinson_of_ae_inverse_route hT hR hRT hTR hf hf0 hU hε

/-- **Application of induced recurrence to `(Σ_cross^+, S⁻¹, P_+)`** with `f` and `U = U_M^0`, `ε = 1`, over all `M`: for `P_+`-almost every `χ` there is an integer `M(χ) ≥ 1` and infinitely many `N` with `T_ω(x̃_0^-, x̃_0^+) ≤ M(χ)`, `T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M(χ)` and `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| < 1` (`B_a = b_0`, `t^+ = sideTime false`). The argument: induced Atkinson recurrence (for `T = S⁻¹`, `R = S`, which preserve `P_+` and invert each other almost surely) with `f ∈ L¹(P_+)` of zero conditional drift and `U = U_M^0` gives, for each `M`, almost every `χ ∈ U_M^0` with `S^{-N}χ ∈ U_M^0` and `|S_N^{(-)}(χ)| < 1` for infinitely many `N`; take a countable union over `M`, using `⋃_M U_M^0 = Σ_good^+`; `S_N^{(-)} = (b_{t^+} - B_a)(x̃_0^-, x̃_{-N}^-)` (the telescoping of the backward Birkhoff sum) and, by the orbit bookkeeping for backward iterates and `T_{θ_z ω}(x - z, y - z) = T_ω(x, y)`, `S^{-N}χ ∈ U_M^0` means `T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M`. -/
theorem ae_frequently_boundedSet_abs_sum_lt (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∃ M : ℕ, 1 ≤ M ∧ ∃ᶠ N : ℕ in atTop,
      (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M ∧
        (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) ≤ M ∧
          |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
              D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| < 1 := by
  exact ae_frequently_boundedSet_abs_sum_lt_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-- **The chord bound between the two nearest parameters:** for a crossing state `χ ∈ Σ_cross` and any two crossings `m`, `n`, `|(b_{t^+} - b_{t^-})(x̃_n^-, x̃_m^-)| ≤ 2 max(T_ω(x̃_m^-, x̃_m^+), T_ω(x̃_n^-, x̃_n^+))` (`t^+ = sideTime false`, `t^- = sideTime true`). If `t ∈ K(ω)` then `t^+ = t^- = t` and the left side is `0`. If `t ∈ (l, r)` is in a gap of `K(ω)` (`t^- = l < r = t^+`), then `0 < (r - l)(a_t(x̃_m^-) - s) < (r - l)(a_t(x̃_m^-) - a_t(x̃_m^+)) = (b_r - b_l)(x̃_m^+, x̃_m^-) ≤ 2 T_ω(x̃_m^-, x̃_m^+)` for every crossing `m`, so the two numbers `(r - l)(a_t(x̃_m^-) - s)` and `(r - l)(a_t(x̃_n^-) - s)` of `(0, 2T_m)` and `(0, 2T_n)` differ by at most `2 max(T_m, T_n)`, and their difference is `(b_r - b_l)(x̃_n^-, x̃_m^-)`. The argument: the parametrization lemma (on a gap of `K`, `a_t(y) - a_t(x) = (b_r - b_l)(x, y)/(r - l)`: `PartB.CornerFlux.profile_eq_chord`, `chord_step`), the crossing condition `a_t(x̃_m^+) < s < a_t(x̃_m^-)` for all `m` in the fixed environment (`profile_xPlus_lt_lt_xMinus`) and domination `|b_t(x, y)| ≤ T(x, y)`. -/
theorem abs_chord_le (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (m n : ℤ) :
    |D.b ξ.ω (sideTime D ξ false) (xMinus D ξ n) (xMinus D ξ m) -
        D.b ξ.ω (sideTime D ξ true) (xMinus D ξ n) (xMinus D ξ m)| ≤
      2 * max (passageTime ξ.ω (xMinus D ξ m) (xPlus D ξ m) : ℝ)
        (passageTime ξ.ω (xMinus D ξ n) (xPlus D ξ n) : ℝ) := by
  exact abs_chord_le_route P hΩ hξ m n

/-- **The algebra of the recurrent bound** for a crossing state `χ ∈ Σ_cross`, a crossing index `N`, and `M ∈ ℝ` with `T_ω(x̃_0^-, x̃_0^+) ≤ M`, `T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ M` and `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ 1` (`B_a = b_0`, `t^+ = sideTime false`): then `|(B_a - b_{t^+})(x̃_0^-, x̃_{-N}^-)| ≤ 4M + 1` and `|(B_a - b_{t^-})(x̃_0^-, x̃_{-N}^+)| ≤ 4M + 1` (`t^- = sideTime true`). The argument: `|(b_{t^+} - b_{t^-})(x̃_0^-, x̃_{-N}^-)| ≤ 2M` (the chord bound), `|(B_a - b_{t^-})(x̃_{-N}^-, x̃_{-N}^+)| ≤ 2 T_ω(x̃_{-N}^-, x̃_{-N}^+) ≤ 2M` (domination of `B_a = b_0` and `b_{t^-}`), and additivity of the cocycles gives `1 + 2M + 2M = 4M + 1`. -/
theorem abs_recurrent_bound_le (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (N : ℕ) {M : ℝ}
    (h0 : (passageTime ξ.ω (xMinus D ξ 0) (xPlus D ξ 0) : ℝ) ≤ M)
    (hN : (passageTime ξ.ω (xMinus D ξ (-(N : ℤ))) (xPlus D ξ (-(N : ℤ))) : ℝ) ≤ M)
    (hdef : |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ 1) :
    |D.b ξ.ω 0 (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ))) -
        D.b ξ.ω (sideTime D ξ false) (xMinus D ξ 0) (xMinus D ξ (-(N : ℤ)))| ≤ 4 * M + 1 ∧
      |D.b ξ.ω 0 (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ))) -
          D.b ξ.ω (sideTime D ξ true) (xMinus D ξ 0) (xPlus D ξ (-(N : ℤ)))| ≤ 4 * M + 1 := by
  exact abs_recurrent_bound_le_route P hΩ hξ N h0 hN hdef

end AhlbergHoffman.A2.PartE
