/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartE.Core.Weight
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.Dir
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import AhlbergHoffman.A2.PartF.Wired

/-!
# Drift, recurrence, pockets and pigeonhole: at most one interior corner functional in `D`

This module contains the planar fact (the orientation criterion), the steps of the proof by contradiction from the
drift to the pigeonhole contradiction, and the theorem itself: for every corner `p`, `D ∩ int(I_p)` has at most one
element. The statements on the crossing system (setup, `M`, `S`, flux, velocity, `P₊`) are in
`AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing`.

**Conventions.** The cell form and the definitions of `AhlbergHoffman.A2.PartF.Core.OneCorner`: states
`(ω, s, q, i)`, `A = level C r₁ r₂`, `M = crossMeasure A P`, `P₊ = plusMeasure A P u`, the rays `g_n^- = leftRay` (`G_{r₂}(x̃_n^-)`)
and `g_n^+ = rightRay` (`G_{r₁}(x̃_n^+)`), the line `Λ_n = pocketLine`, its sides `pocketVertices` (`W_n`) and `outerVertices` (`U_n`).
The planar steps are stated in the lattice form of the planar infrastructure (`Planar.IsLeftOf`, `Planar.IsRightOf`), as in
`AhlbergHoffman.A2.PartE`: polygonal Jordan separation, the disk compactification and the triangulation are not used, and the
cell form needs no threshold `N_*(χ)`. Events `Ω_*` are `∀ᵐ`. Facts valid for any
two canonical slopes are stated for arbitrary `r₁, r₂ ∈ D` (recorded in each docstring), the others under the premises of the
contradiction (two slopes `r₁ ≺ r₂` of `D ∩ int(I_p)`, the extreme points `a ≺ b` of `I_p`, `u = u_p`), which are
contradictory (`subsingleton_slopeSet_inter_supportInterior`); the proofs do not use that theorem or `False`.

**Existence and the final step.** The contradiction is the statement `false_of_two_interior_slopes` (`False` under the
premises), the last step of the proof by contradiction; `subsingleton_slopeSet_inter_supportInterior` follows by ordering two
distinct slopes and choosing the endpoints.

The level curve enters the right pocket and leaves the left domain: this is `ae_mem_pocketClosure_level`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- The drift `f` is integrable. Under the premises of the contradiction,
`f(χ) = (B_{r₂} - B_a)(x̃_0^-, x̃_{-1}^-)` (`drift`) satisfies `|f| ≤ 2 W_{K₂}(ω)` `M`-almost surely and `f ∈ L¹(P₊)`. Uses:
the cocycle properties of the canonical Busemann functions, the density bound for `M`, the structure of `P₊`,
`AhlbergHoffman.A2.slopeSet_supports_and_gaps` (`a ∈ D`), `AhlbergHoffman.A2.PartE.memLp_two_boxWeight`,
`AhlbergHoffman.A2.PartE.passageTime_le_edgeBoxWeight`; model: `AhlbergHoffman.A2.PartE.integrable_driftObservable`,
`abs_driftObservable_le`. Proof: `a` is an extreme point of `I_p`, hence in `D` (`slopeSet_supports_and_gaps`); `x̃_0^- ∈ K₁`, `x̃_{-1}^- ∈ K₂` (they are
corners of the reference cell and of the preceding cell), so by domination `|f| ≤ |B_{r₂}| + |B_a| ≤ 2 T(x̃_0^-, x̃_{-1}^-)`
and `T(x, y) ≤ W_{K₂}` for `x, y ∈ K₂` (the weight of a staircase path of `K₂`); the environment marginal of `M` has density
at most `4 W_{K₁}`, so `∫ |f| dM ≤ 8 E[W_{K₂}²] < ∞` (A2 (ii), `memLp_two_boxWeight`), and `P₊ ≤ M(Σ_cross^+)⁻¹ M`. -/
theorem integrable_drift_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    Integrable (drift C r₁ r₂ a) (plusMeasure (level C r₁ r₂) P u) ∧
      ∀ᵐ ξ ∂(crossMeasure (level C r₁ r₂) P), |drift C r₁ r₂ a ξ| ≤ 2 * PartE.boxWeight ξ.ω 2 := by
  exact Wired.F116 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The backward Birkhoff sum of the drift telescopes. Under the premises
of the contradiction, `P₊`-almost surely, for every `N ∈ ℕ`: `S_N^{(-)}(χ) = ∑_{j<N} f(S^{-j} χ) = (B_{r₂} - B_a)(x̃_0^-, x̃_{-N}^-)`.
Uses: the cocycle properties of the canonical Busemann functions, the covariance of the crossings, the structure of `P₊`;
model: `AhlbergHoffman.A2.PartE.ae_driftObservable_crossBack_iterate`,
`ae_sum_driftObservable`. Proof: `P₊ ≪ M`, so the orbit structure (the covariance of the crossings) holds `P₊`-almost surely: the environment of
`S^{-j} χ` is `θ_{z_{-j}} ω` and `x̃_k^-(S^{-j} χ) = x̃_{k-j}^-(χ) - z_{-j}`; by the covariance
`B_r^{θ_z ω}(x - z, y - z) = B_r^ω(x, y)`, `f(S^{-j} χ) = (B_{r₂} - B_a)(x̃_{-j}^-, x̃_{-(j+1)}^-)`; the sum over `j < N`
telescopes by additivity. -/
theorem ae_sum_drift_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∀ N : ℕ,
      ∑ j ∈ Finset.range N, drift C r₁ r₂ a ((crossBack (level C r₁ r₂))^[j] ξ) =
        C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))) -
          C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))) := by
  exact Wired.F117 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The drift sums are sublinear. Under the premises of the contradiction,
`P₊`-almost surely `N⁻¹ S_N^{(-)}(χ) → 0`, i.e. `N⁻¹ (B_{r₂} - B_a)(x̃_0^-, x̃_{-N}^-) → 0`. Uses: the cocycle properties of the canonical Busemann functions, the crossing velocity
and its direction, the structure of `P₊`, `ae_sum_drift_level`, `hC` (`B_r(0, z) = r(z) + o(|z|)`); model: `AhlbergHoffman.A2.PartE.ae_tendsto_driftSum_div`. Proof:
`B_r(x, y) = B_r(0, y) - B_r(0, x) = r(y - x) + o(|x| + |y|)` for `r ∈ {r₂, a}` (additivity and the asymptotic linearity of
the Busemann function of `G_r`), so `(B_{r₂} - B_a)(x̃_0^-, x̃_{-N}^-) = (r₂ - a)(x̃_{-N}^- - x̃_0^-) + o(N)`; `P₊`-almost
every `χ` lies in `Σ_cross^+` and has the velocity `V(χ) = |V(χ)| u_p` with `|V(χ)| > 0`, so
`N⁻¹ x̃_{-N}^- → -V(χ)`; and `(r₂ - a)(u_p) = r₂(u_p) - a(u_p) = μ(u_p) - μ(u_p) = 0` because `r₂, a ∈ I_p` (`r(p) = 1`,
`μ(p) = 1`, homogeneity). -/
theorem ae_tendsto_driftSum_div_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u),
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        (C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))) -
          C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N : ℤ))))) atTop (𝓝 0) := by
  exact Wired.F118 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- Zero conditional drift. Under the premises of the contradiction,
`E_{P₊}[f | 𝓘_{S⁻¹}] = 0` `P₊`-almost surely, where `𝓘_{S⁻¹}` is the σ-algebra of `S⁻¹`-invariant measurable sets. Uses:
the structure of `P₊`, `integrable_drift_level`, `ae_sum_drift_level`, `ae_tendsto_driftSum_div_level`,
`AhlbergHoffman.A2.PartE.condExp_invariants_ae_eq_zero_of_tendsto`; model:
`AhlbergHoffman.A2.PartE.condExp_driftObservable_eq_zero`. Proof: by `ae_sum_drift_level` the Birkhoff averages
`n⁻¹ ∑_{j<n} f(S^{-j} χ)` of `f ∈ L¹(P₊)` (`integrable_drift_level`) equal `n⁻¹ S_n^{(-)}(χ)`, which tends to `0` `P₊`-almost surely (`ae_tendsto_driftSum_div_level`); by
Birkhoff's theorem they converge almost surely and in `L¹` to `E_{P₊}[f | 𝓘_{S⁻¹}]` (applied after the passage to the
invariant full subsystem on which `S⁻¹` is a measure preserving bijection, `PartE.exists_invariant_inverse_subsystem`;
the σ-algebra of invariant sets is unchanged modulo null sets), so the conditional expectation is `0`
(`condExp_invariants_ae_eq_zero_of_tendsto`). -/
theorem condExp_drift_level_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    (plusMeasure (level C r₁ r₂) P u)[drift C r₁ r₂ a |
        MeasurableSpace.invariants (crossBack (level C r₁ r₂))] =ᵐ[plusMeasure (level C r₁ r₂) P u] 0 := by
  exact Wired.F119 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The application of Atkinson's recurrence theorem (`induced_atkinson`). Under the premises of the
contradiction, for `P₊`-almost every `χ` there are `M(χ) ≥ 1` and `1 ≤ N₁ < N₂ < ⋯` such that `T(x̃_m^-, x̃_m^+) ≤ M(χ)` for
`m ∈ {0, -N_k}` and `|(B_a - B_{r₂})(x̃_0^-, x̃_{-N_k}^-)| < 1` for all `k`. Uses: the cocycle properties of the canonical Busemann functions, the covariance of the crossings, the structure of `P₊`,
`integrable_drift_level`, `ae_sum_drift_level`, `condExp_drift_level_eq_zero`,
`AhlbergHoffman.A2.PartE.induced_atkinson`, `AhlbergHoffman.A2.PartE.exists_invariant_inverse_subsystem`;
model: `AhlbergHoffman.A2.PartE.ae_induced_atkinson_of_ae_inverse`, `ae_frequently_boundedSet_abs_sum_lt`,
`measurableSet_boundedSet_and_iUnion`, `ae_recurrent_bound`. Proof: pass to an invariant full subsystem of `P₊` on which `S⁻¹` is an invertible probability preserving map with inverse `S`
(the structure of `P₊`, `exists_invariant_inverse_subsystem`); `f ∈ L¹` with `E[f | 𝓘_{S⁻¹}] = 0` (`integrable_drift_level`,
`condExp_drift_level_eq_zero`), so `induced_atkinson` with `ε = 1` applies to
each `U_M = boundedSet A u M` (`M ∈ ℕ`; `U_M` is Borel up to a null set, `T` of two adjacent vertices being an almost surely
Borel function): for `P₊`-a.e. `χ ∈ U_M` there are infinitely many `n ≥ 1` with `(S⁻¹)^n χ ∈ U_M` and
`|∑_{j<n} f(S^{-j} χ)| < 1`; by the covariance of the crossings and the translation invariance of `T`, `(S⁻¹)^n χ ∈ U_M` reads `T(x̃_{-n}^-, x̃_{-n}^+) ≤ M`
and by `ae_sum_drift_level` the sum is `(B_{r₂} - B_a)(x̃_0^-, x̃_{-n}^-)`; taking `M(χ)` the least integer `≥ max(1, T(x̃_0^-, x̃_0^+))` (so that
`χ ∈ U_{M(χ)}`) and the union over `M ∈ ℕ` of the exceptional null sets gives the claim. -/
theorem ae_induced_recurrence_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∃ M : ℕ, 1 ≤ M ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ 1 ≤ N 0 ∧
      ∀ k : ℕ,
        (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ 0) : ℝ) ≤ M ∧
        (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ))) :
          ℝ) ≤ M ∧
        |C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) -
          C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))| < 1 := by
  exact Wired.F120 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The two defect bounds. Under the premises of the contradiction,
for `P₊`-almost every `χ` there are `M(χ) ≥ 1` and `1 ≤ N₁ < N₂ < ⋯` with, for all `k ≥ 1`,
`|(B_a - B_{r₂})(x̃_0^-, x̃_{-N_k}^-)| ≤ M₀(χ)` and `|(B_a - B_{r₁})(x̃_0^-, x̃_{-N_k}^+)| ≤ M₀(χ)`, `M₀(χ) = 4 M(χ) + 1`.
Uses: the cocycle properties of the canonical Busemann functions, the covariance of the crossings, the structure of `P₊`,
`ae_induced_recurrence_level`. Proof: take `M(χ)` and `N_k` of `ae_induced_recurrence_level`. For `m ∈ {0, -N_k}`, `P₊`-almost surely the
state `S^{m} χ` is a crossing, so `A(x̃_m^-) > s > A(x̃_m^+)` (shift covariance) and
`0 < A(x̃_m^-) - s < A(x̃_m^-) - A(x̃_m^+) ≤ 2 T(x̃_m^-, x̃_m^+) ≤ 2 M(χ)` (domination of `B_{r_i}`); subtracting the
values at `m = 0` and `m = -N_k` gives `|(B_{r₂} - B_{r₁})(x̃_0^-, x̃_{-N_k}^-)| = |A(x̃_{-N_k}^-) - A(x̃_0^-)| ≤ 2 M(χ)`, and
`|(B_a - B_{r₁})(x̃_{-N_k}^-, x̃_{-N_k}^+)| ≤ 2 T(x̃_{-N_k}^-, x̃_{-N_k}^+) ≤ 2 M(χ)`; with additivity,
`|(B_a - B_{r₁})(x̃_0^-, x̃_{-N_k}^+)| ≤ |(B_a - B_{r₂})(x̃_0^-, x̃_{-N_k}^-)| + |(B_{r₂} - B_{r₁})(x̃_0^-, x̃_{-N_k}^-)| +
|(B_a - B_{r₁})(x̃_{-N_k}^-, x̃_{-N_k}^+)| < 1 + 2 M(χ) + 2 M(χ)`, and the first bound is `< 1 ≤ M₀`. -/
theorem ae_corner_rec_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∃ M : ℕ, 1 ≤ M ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ 1 ≤ N 0 ∧
      ∀ k : ℕ,
        |C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ))) -
          C.B r₂ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xMinus (level C r₁ r₂) ξ (-(N k : ℤ)))| ≤
            4 * (M : ℝ) + 1 ∧
        |C.B a ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ))) -
          C.B r₁ ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ (-(N k : ℤ)))| ≤
            4 * (M : ℝ) + 1 := by
  exact Wired.F121 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The curves `Λ_n` are proper simple curves. Stated for any
`r₁, r₂ ∈ D`. Almost surely, for every crossing state `ξ`: every left ray `g_m^- = G_{r₂}(x̃_m^-)` is vertex-disjoint from every right
ray `g_n^+ = G_{r₁}(x̃_n^+)`, so they never coalesce, and every `Λ_m = (g_m^+)⁻¹ ∪ ẽ_m ∪ g_m^-` (`pocketLine`) is a proper simple
bi-infinite lattice path (`Planar.IsLine`, `‖Λ_m(k)‖ → ∞` as `|k| → ∞`). Uses: the monotonicity of the level along the rays; model:
`AhlbergHoffman.A2.PartE.sideRay_disjoint_pocketLine_isLine_route`, `AhlbergHoffman.A2.PartB.CornerFlux.Separation.adj_corner`.
Proof: the crossing states `crossAt A ξ m` are outgoing crossings of the regular level `s` (`isOutgoing_predData`,
`isOutgoing_succData`), so `A(x̃_m^-) > s > A(x̃_m^+)` for all `m`; by the monotonicity of the level `G_{r₂}(x̃_m^-) ⊂ {A > s}` and
`G_{r₁}(x̃_n^+) ⊂ {A < s}`, which are disjoint; both rays are geodesic rays (`G_r(x) ∈ rays ω x`), simple and tending to
infinity on the metric configuration; `x̃_m^+ = corner q (i + 1)` and `x̃_m^- = corner q i` are adjacent, so the concatenation is
an injective nearest-neighbour path; an injective lattice line is finite-to-one, hence proper. -/
theorem ae_pocketLine_isLine_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {r₁ r₂ : Slope} (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ →
      (∀ m n : ℤ, Disjoint (Set.range (leftRay C r₁ r₂ ξ m)) (Set.range (rightRay C r₁ r₂ ξ n))) ∧
        (∀ m n : ℤ, ¬ Coalesce (leftRay C r₁ r₂ ξ m) (rightRay C r₁ r₂ ξ n)) ∧
        ∀ m : ℤ, Planar.IsLine Planar.squareLattice (pocketLine C r₁ r₂ ξ m) ∧
          Tendsto (fun k : ℤ => ‖toPlane (pocketLine C r₁ r₂ ξ m k)‖) (cocompact ℤ) atTop := by
  exact Wired.F122 P hP hC hr₁ hr₂

/-- The sides of `Λ_m` at the cells of the orbit. Stated for any
`r₁, r₂ ∈ D`. Almost surely, for every crossing state `ξ`, all `m, n ∈ ℤ` and every corner `z = corner q_n k` of the cell `q_n` of
the `n`-th crossing: if `m ≤ n`, `z` is not on the left of `Λ_m`; if `n < m`, `z` is not on its right (cell form of "`Γ` crosses
`Λ_m` once, transversally, from its left to its right"). Uses: the monotonicity of the level along the rays, the injectivity of the crossings, `ae_pocketLine_isLine_level`; model:
`AhlbergHoffman.A2.PartE.orbit_cells_sides_route`, `AhlbergHoffman.A2.PartE.crossedEdge_faces_route`,
`AhlbergHoffman.A2.PartE.pocketLine_eq_lineOfRays_route`,
`AhlbergHoffman.A2.PartB.Late.not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike`. Proof (the cell form of "`Γ`
meets `Λ_m` solely at `p_m`, transversally"): (1) for `k ≠ m` the crossed edge `ẽ_k` is not an edge of `Λ_m`: the edges of `Λ_m` are
`ẽ_m` and the edges of `g_m^±`, whose endpoints lie in one phase (`{A > s}` for `g_m^-`, `{A < s}` for `g_m^+`, by the monotonicity of the level), a crossed
edge has endpoints of different phases, and `ẽ_k ≠ ẽ_m` (injectivity of the crossings); (2) hence the polygonal path through the centres of the cells
`q_m, …, q_n` (resp. `q_n, …, q_{m-1}`), which passes from `q_{k-1}` to `q_k` through the midpoint of `ẽ_k`, avoids the curve of
`Λ_m` (the left face of `x̃_k^+ → x̃_k^-` is `q_{k-1}` and the right face is `q_k`); (3) a corner off `Λ_m` lies in the complementary
component of the centre of its cell (the half-open segment from a corner to the centre lies in the open cell); (4) `q_m` is the
right face and `q_{m-1}` the left face of the edge `x̃_m^+ → x̃_m^-` of `Λ_m`; (5) `Λ_m` is the line of two tree-like rays from
`x̃_m^-` (`ae_pocketLine_isLine_level`, monotonicity of the level), and the face lemma puts the centre of the right (resp. left) face of an edge of `Λ_m` in no complementary
component of a vertex on the left (resp. right) of `Λ_m`. A corner on `Λ_m` is on neither side. -/
theorem ae_orbit_cells_sides_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {r₁ r₂ : Slope} (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ → ∀ (m n : ℤ) (k : Fin 4),
      (m ≤ n → ¬ Planar.IsLeftOf (pocketLine C r₁ r₂ ξ m) (corner (crossAt (level C r₁ r₂) ξ n).q k)) ∧
      (n < m → ¬ Planar.IsRightOf (pocketLine C r₁ r₂ ξ m) (corner (crossAt (level C r₁ r₂) ξ n).q k)) := by
  exact Wired.F123 P hP hC hr₁ hr₂

/-- The level curve enters the
right pocket and leaves the left domain. Stated for any `r₁, r₂ ∈ D`. Almost surely, for every crossing state `ξ` and all `m, n ∈ ℤ`:
if `m < n` both endpoints `x̃_n^∓` of the `n`-th crossed edge lie in the closed pocket `W̄_m` (`pocketClosure`: the vertices of
`W_m` and of `Λ_m`), in particular `x̃_0^- ∈ W̄_{-N}` for every `N ≥ 1`; if `n < m` they lie in `U_m ∪ Λ_m`. In the cell form the
threshold `N_*(χ)` is not needed (the crossed edges are lattice edges, pairwise distinct along the non-periodic
orbit). Uses: `ae_pocketLine_isLine_level`, `ae_orbit_cells_sides_level`; model: `AhlbergHoffman.A2.PartE.ae_mem_closedPocket_of_lt`,
`AhlbergHoffman.A2.PartE.orbit_sides_route`, `AhlbergHoffman.Planar.isLeftOf_or_isRightOf`. Proof: `x̃_n^- = corner q_n i_n`
and `x̃_n^+ = corner q_n (i_n + 1)` are corners of the cell `q_n`; by `ae_orbit_cells_sides_level` none is on the left of `Λ_m` when `n ≥ m` and none is on its right
when `n < m`; by `ae_pocketLine_isLine_level` `Λ_m` is a lattice line, so a vertex off it is on its left or on its right (`isLeftOf_or_isRightOf`); a vertex
on neither side lies on `Λ_m`. -/
theorem ae_mem_pocketClosure_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {r₁ r₂ : Slope} (hr₁ : r₁ ∈ slopeSet P) (hr₂ : r₂ ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ → ∀ m n : ℤ,
      (m < n → xMinus (level C r₁ r₂) ξ n ∈ pocketClosure C r₁ r₂ ξ m ∧
        xPlus (level C r₁ r₂) ξ n ∈ pocketClosure C r₁ r₂ ξ m) ∧
      (n < m → xMinus (level C r₁ r₂) ξ n ∈ outerVertices C r₁ r₂ ξ m ∪ Set.range (pocketLine C r₁ r₂ ξ m) ∧
        xPlus (level C r₁ r₂) ξ n ∈ outerVertices C r₁ r₂ ξ m ∪ Set.range (pocketLine C r₁ r₂ ξ m)) := by
  exact Wired.F124 P hP hC hr₁ hr₂

/-- The planar fact (orientation criterion on `∂Q_R`), in the cell
form. Stated for any `r₁, r₂ ∈ D`. Almost surely, for every crossing state `ξ`, every index `n` and every geodesic ray `c` (from
any root) whose end differs from the ends of `g_n^+` and `g_n^-` (`¬ Coalesce`): the tail of `c` lies on the left of `Λ_n`
(in `U_n`, `outerVertices`) if and only if the ends of `(g_n^+, g_n^-, c)` are in strict counterclockwise cyclic order
(`EndsCCW`), and on the right of `Λ_n` (in `W_n`, `pocketVertices`) if and only if those of `(g_n^+, c, g_n^-)` are. The polygonal form
(proper polygonal curves `Γ`, diagonal 1-simplices of `𝒯_tri`, the square `Q_R`, the arc `β`, disk compactification) is not
used; the claim that `W̄` meets `S¹` solely at `+u`
is not part of this statement and is not needed in the cell form. Uses: `ae_pocketLine_isLine_level`;
`AhlbergHoffman.A2.PartE.endsCCW_iff_eventually_pocketLineOfRays`, `AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce`,
`AhlbergHoffman.A2.PartB.Late.endsCCW_iff_eventually_isRightOf_of_eventually_disjoint`; model:
`AhlbergHoffman.A2.PartE.eventually_isLeftOf_pocketLine_iff_route`, `eventually_notMem_pocketLine_route`. Proof:
by `ae_pocketLine_isLine_level` the rays `g_n^+` from `x̃_n^+` and `g_n^-` from `x̃_n^-` are disjoint simple lattice rays from adjacent vertices, and `Λ_n` is the
line `pocketLineOfRays g_n^+ g_n^-` (up to the shift of the index `k ↦ k + 1`; the sides do not depend on the parametrization);
on the metric event `c` meets each of `g_n^±` in a finite set (`finite_range_inter_of_not_coalesce`) and is injective, so
`c(k) ∉ range g_n^+ ∪ range g_n^-` for large `k`; `endsCCW_iff_eventually_pocketLineOfRays` then gives both equivalences. -/
theorem ae_endsCCW_iff_eventually_mem_outerVertices_level (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {C : Canon} (hC : IsCanon P C) {r₁ r₂ : Slope} (hr₁ : r₁ ∈ slopeSet P)
    (hr₂ : r₂ ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ ξ : State, ξ.ω = ω → IsCrossing (level C r₁ r₂) ξ → ∀ (n : ℤ) (c : Ray),
      c ∈ rays ω (c 0) → ¬ Coalesce c (rightRay C r₁ r₂ ξ n) → ¬ Coalesce c (leftRay C r₁ r₂ ξ n) →
        ((∀ᶠ k : ℕ in atTop, c k ∈ outerVertices C r₁ r₂ ξ n) ↔
            EndsCCW (rightRay C r₁ r₂ ξ n) (leftRay C r₁ r₂ ξ n) c) ∧
          ((∀ᶠ k : ℕ in atTop, c k ∈ pocketVertices C r₁ r₂ ξ n) ↔
            EndsCCW (rightRay C r₁ r₂ ξ n) c (leftRay C r₁ r₂ ξ n)) := by
  exact Wired.F125 P hP hC hr₁ hr₂

/-- The remote tail of `G_a(x̃_0^-)` lies in `U_{-N}`. Under the premises
of the contradiction, `P₊`-almost surely, for every `m ∈ ℤ`: `G_a(x̃_0^-)` meets `Λ_m` in a finite set of vertices and its tail
lies to the left of `Λ_m` (`outerVertices`, `U_m`). Uses: the direction of the canonical rays of interior slopes, the structure of `P₊`, `ae_pocketLine_isLine_level`,
`ae_endsCCW_iff_eventually_mem_outerVertices_level`,
`AhlbergHoffman.A2.canonicalFamily_cyclic_order`, `AhlbergHoffman.A2.PartA.finite_range_inter_of_not_coalesce`; model:
`AhlbergHoffman.A2.PartE.ae_finite_range_Ga_inter_pocketLine`, `ae_eventually_mem_outerVertices_Ga`. Proof: `a ≺ r₁ ≺ r₂` places
`(end G_{r₁}, end G_{r₂}, end G_a)` in strict counterclockwise cyclic order at every root, simultaneously for the countably many
slopes `a, r₁, r₂` (`canonicalFamily_cyclic_order`; the three ends are distinct); the rays `g_m^+`, `g_m^-` coalesce with `G_{r₁}`, `G_{r₂}`,
and `G_a(x̃_0^-)` coalesces with neither (canonical families of different slopes have different Busemann functions, hence
different ends); so by `finite_range_inter_of_not_coalesce` it meets `Λ_m` finitely often, and by `ae_endsCCW_iff_eventually_mem_outerVertices_level` (with `c = G_a(x̃_0^-)`,
`P₊ ≪ M` so that the environment is in the almost sure events of `ae_pocketLine_isLine_level` and
`ae_endsCCW_iff_eventually_mem_outerVertices_level`) its tail lies in `U_m` iff `EndsCCW g_m^+ g_m^- G_a(x̃_0^-)`,
which holds. -/
theorem ae_remoteTail_Ga_mem_outerVertices_level (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C)
    {p u : Plane} (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope}
    (ha : a ∈ (supportSet μ p).extremePoints ℝ) (hb : b ∈ (supportSet μ p).extremePoints ℝ)
    (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p) (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∀ m : ℤ,
      (Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)) ∩ Set.range (pocketLine C r₁ r₂ ξ m)).Finite ∧
        ∀ᶠ k : ℕ in atTop,
          C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0) k ∈ outerVertices C r₁ r₂ ξ m := by
  exact Wired.F127 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The Jordan vertex `w_N`. Under the premises of the contradiction,
`P₊`-almost surely, for every `N ≥ 1` there is a vertex `w_N ∈ V(G_a(x̃_0^-)) ∩ (V(G_{r₂}(x̃_{-N}^-)) ∪ V(G_{r₁}(x̃_{-N}^+)))`
(`meetVertices`). Uses: the structure of `P₊`, `ae_pocketLine_isLine_level`, `ae_mem_pocketClosure_level`, `ae_remoteTail_Ga_mem_outerVertices_level`,
`AhlbergHoffman.Planar.not_isLeftOf_and_isRightOf`,
`AhlbergHoffman.A2.PartB.Late.not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike`; model:
`AhlbergHoffman.A2.PartE.ae_exists_mem_Ga_inter_sideRay`. Proof: by `ae_mem_pocketClosure_level` (`m = -N`, `n = 0`) `x̃_0^- ∈ W̄_{-N} = W_{-N} ∪ V(Λ_{-N})`,
and `V(Λ_{-N}) = V(g_{-N}^-) ∪ V(g_{-N}^+)`; if `x̃_0^- ∈ V(Λ_{-N})` take `w_N = x̃_0^-`; otherwise `x̃_0^-` is on the right of
`Λ_{-N}`, the tail of `G_a(x̃_0^-)` is on its left (`ae_remoteTail_Ga_mem_outerVertices_level`), and the lattice path `G_a(x̃_0^-)` cannot avoid `Λ_{-N}` throughout
(otherwise `Planar.IsRightOf.of_walk` along the ray puts a vertex of its tail on the right too, contradicting that no
vertex is on both sides of the line of two tree-like rays), so it passes through a vertex of `Λ_{-N}`. -/
theorem ae_nonempty_meetVertices_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u), ∀ N : ℕ, 1 ≤ N →
      (meetVertices C r₁ r₂ a ξ N).Nonempty := by
  exact Wired.F128 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The defect bound along a canonical ray. Stated for any two
slopes `a, r ∈ D`. Almost surely, for all vertices `x, y, w` and every `M₀`: if `w` lies on `G_a(x)` and on `G_r(y)` and
`|(B_a - B_r)(x, y)| ≤ M₀`, then `d_{B_r}(x, w) = T(x, w) - B_r(x, w) ≤ M₀`. (With `x = x̃_0^-`, `y = x̃_{-N_k}^-`, `r = r₂`, resp.
`y = x̃_{-N_k}^+`, `r = r₁`, and `w = w_{N_k}`, these are the two defect bounds of the pigeonhole step, with `M₀ = 4M(χ) + 1`.) Uses: the cocycle properties of the
canonical Busemann functions.
Proof: `B_a(x, w) = T(x, w)` since `w` is on the geodesic ray `G_a(x)` (tightness); additivity gives
`T(x, w) - B_r(x, w) = (B_a - B_r)(x, y) + (B_a - B_r)(y, w)`, and `(B_a - B_r)(y, w) = B_a(y, w) - T(y, w) ≤ 0`, since `w` is on `G_r(y)`
(`B_r(y, w) = T(y, w)`) and `B_a ≤ T` (domination); hence `T(x, w) - B_r(x, w) ≤ (B_a - B_r)(x, y) ≤ M₀`. -/
theorem ae_defect_le_of_mem_range_canon (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {a r : Slope} (ha : a ∈ slopeSet P) (hr : r ∈ slopeSet P) :
    ∀ᵐ ω ∂P, ∀ (x y w : Vertex) (M₀ : ℝ), w ∈ Set.range (C.G a ω x) → w ∈ Set.range (C.G r ω y) →
      |C.B a ω x y - C.B r ω x y| ≤ M₀ → (passageTime ω x w : ℝ) - C.B r ω x w ≤ M₀ := by
  exact Wired.F129 P hP hC ha hr

/-- Finiteness of the sublevel sets of the defect along
`G_a(x)`. Stated for any two distinct slopes `a ≠ r` in `D`. Almost surely, for every vertex `x` and every `M₀`, the set of vertices `w` of
`G_a(x)` with `d_{B_r}(x, w) = T(x, w) - B_r(x, w) ≤ M₀` is finite. Uses: the cocycle properties of the canonical Busemann functions, `AhlbergHoffman.A2.PartD.ae_defect_tendsto_atTop`;
model: `AhlbergHoffman.A2.PartE.exists_frequently_mem_sideRay`. Proof: `ae_defect_tendsto_atTop` for the fixed slope `r` (full event,
all roots `v` and all rays `g ≠ G_r(v)`): `d_{B_r}(v, g_j) ↑ +∞`, with the Busemann function of `G_r(0)` equal to `C.B r ω` (the Busemann limit is
unique); `G_a(x) ≠ G_r(x)`, because the canonical families of distinct slopes have distinct Busemann functions (a ray that
is Busemann-linear to both `a` and `r` forces `a = r`); the set of indices `j` with `d_{B_r}(x, g_j) ≤ M₀` is finite, so is its image. -/
theorem ae_finite_defect_sublevel_canon (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {a r : Slope} (ha : a ∈ slopeSet P) (hr : r ∈ slopeSet P) (har : a ≠ r) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (M₀ : ℝ),
      {w : Vertex | w ∈ Set.range (C.G a ω x) ∧ (passageTime ω x w : ℝ) - C.B r ω x w ≤ M₀}.Finite := by
  exact Wired.F130 P hP hC ha hr har

/-- The pigeonhole step. Under the premises of the
contradiction, `P₊`-almost surely there are a vertex `z_*` of `G_a(x̃_0^-)` and a side `i ∈ {1, 2}` with `z_* ∈ V(G_{r₂}(x̃_{-N}^-))` for
infinitely many `N` (`i = 2`) or `z_* ∈ V(G_{r₁}(x̃_{-N}^+))` for infinitely many `N` (`i = 1`). Uses: the cocycle properties of the canonical Busemann functions, the structure of `P₊`, `ae_corner_rec_level`,
`ae_nonempty_meetVertices_level`, `ae_defect_le_of_mem_range_canon`, `ae_finite_defect_sublevel_canon`,
`AhlbergHoffman.A2.slopeSet_supports_and_gaps` (`a ∈ D`); model: `AhlbergHoffman.A2.PartE.exists_frequently_mem_sideRay`.
Proof: by `ae_corner_rec_level` `P₊`-almost every `χ` has `M(χ)` and `N_k` with its two defect bounds for `M₀ = 4M(χ) + 1`; for `N_k` the vertex
`w_{N_k}` of `ae_nonempty_meetVertices_level` lies on `G_{r₂}(x̃_{-N_k}^-)` or on `G_{r₁}(x̃_{-N_k}^+)` and on `G_a(x̃_0^-)`, so by `ae_defect_le_of_mem_range_canon` (`x = x̃_0^-`) its defect
`d_{B_{r₂}}(x̃_0^-, w_{N_k})` or `d_{B_{r₁}}(x̃_0^-, w_{N_k})` is `≤ M₀`; by `ae_finite_defect_sublevel_canon` (`a ≠ r₁, r₂`, `a ∈ D`) the vertices of `G_a(x̃_0^-)` of defect
`≤ M₀` for `r₂` and for `r₁` form a finite set `W`; the vertices `w_{N_k}` take finitely many values in `W` and the sides take two values, so some
pair (side, `z_*`) occurs for infinitely many `k`; the `N_k` are strictly increasing, so infinitely many `N` (`∃ᶠ N in atTop`). -/
theorem ae_pigeonhole_meetVertices_level (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    ∀ᵐ ξ ∂(plusMeasure (level C r₁ r₂) P u),
      (∃ z ∈ Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)),
        ∃ᶠ N : ℕ in atTop, z ∈ Set.range (leftRay C r₁ r₂ ξ (-(N : ℤ)))) ∨
      (∃ z ∈ Set.range (C.G a ξ.ω (xMinus (level C r₁ r₂) ξ 0)),
        ∃ᶠ N : ℕ in atTop, z ∈ Set.range (rightRay C r₁ r₂ ξ (-(N : ℤ)))) := by
  exact Wired.F131 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- The contradiction in the proof of `subsingleton_slopeSet_inter_supportInterior`. Under the
premises of the contradiction (two slopes `r₁ ≺ r₂` of `D ∩ int(I_p)` and the extreme points `a ≺ b` of `I_p` of a corner `p`), `False`.
Uses: the statements on the crossing system (mean displacement, velocity, `Σ_cross^+`, `P₊`), `ae_pigeonhole_meetVertices_level`,
`AhlbergHoffman.A2.PartA.ae_finite_ancestors` (finite ancestor sets of `G_{r₁}`, `G_{r₂}`),
`AhlbergHoffman.A2.PartA.no_bigeodesic_of_coalesce`-free (no bigeodesic is used here). Proof: `P₊` is a probability measure with
`π_Ω # P₊ ≪ P`, so `P₊`-almost every `χ` has `ω` in the almost sure event on which the canonical families `G_{r₁}`, `G_{r₂}` are coalescing
with finite ancestor sets at every vertex (`ae_finite_ancestors`), and satisfies the conclusion of `ae_pigeonhole_meetVertices_level`; there is such a `χ` since
`P₊ ≠ 0`. Say `z_* ∈ V(G_{r_i}(x̃_{-N}^±))` for infinitely many `N`; the roots `x̃_{-N}^±` of these rays belong to
`ancestors (G_{r_i} ω) z_*`, and they are infinitely many distinct vertices because `‖x̃_{-N}^±‖/N → |V(χ)| > 0` (`χ ∈ Σ_cross^+`
has a velocity `V(χ) = |V(χ)| u_p ≠ 0`), a contradiction with the finiteness of `ancestors (G_{r_i} ω) z_*`. The conclusion is `False`; the
statement holds because its premises are contradictory (`subsingleton_slopeSet_inter_supportInterior`), and its proof does not use
that theorem. -/
theorem false_of_two_interior_slopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {C : Canon} (hC : IsCanon P C) {p u : Plane}
    (hu : IsCornerDir μ p u) {a b r₁ r₂ : Slope} (ha : a ∈ (supportSet μ p).extremePoints ℝ)
    (hb : b ∈ (supportSet μ p).extremePoints ℝ) (hr₁ : r₁ ∈ slopeSet P ∩ supportInterior μ p)
    (hr₂ : r₂ ∈ slopeSet P ∩ supportInterior μ p)
    (hord : SlopeCCW a r₁ r₂ ∧ SlopeCCW r₁ r₂ b ∧ SlopeCCW a r₂ b) :
    False := by
  exact Wired.F132 P hP hμ hC hu ha hb hr₁ hr₂ hord

/-- **At most one interior corner functional in `D`.** For every
corner `p ∈ ∂B` (normal arc `I_p = [a, b]`, `a ≠ b`), `|D ∩ int(I_p)| ≤ 1`, i.e. `slopeSet P ∩ supportInterior μ p` has at most one
element (`D = slopeSet P`; under A2, unconditionally). Uses: `false_of_two_interior_slopes`, the existence of canonical data `C` with `IsCanon P C`,
`AhlbergHoffman.A2.slopeSet_supports_and_gaps` (the extreme points of `I_p` lie in `D`; not needed for the
statement itself). Proof: suppose `r ≠ r'` in `D ∩ int(I_p)`; `I_p = supportSet μ p` is a nondegenerate segment of the dual plane (a
face of the dual unit ball), whose extreme points are exactly two functionals `a ≠ b`; label them so that `(a, ·, b)` is counterclockwise
(`SlopeCCW`), and `r, r'` so that `a ≺ r ≺ r' ≺ b` (three points of the open arc of normals, of angle `< π`, are ordered; the interior
points are strictly between `a` and `b`); take `u = p/|p|` and canonical data `C`; `false_of_two_interior_slopes` gives `False`. -/
theorem subsingleton_slopeSet_inter_supportInterior (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {p : Plane} (hp : IsCorner μ p) :
    (slopeSet P ∩ supportInterior μ p).Subsingleton := by
  exact Wired.F133 P hP hμ hp

end AhlbergHoffman.A2.PartF
