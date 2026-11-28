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
import AhlbergHoffman.A2.PartE.Route.CrossFlux
import AhlbergHoffman.A2.PartE.Route.CrossIterCov
import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
import AhlbergHoffman.A2.PartE.Route.CrossMeasure
import AhlbergHoffman.A2.PartE.Route.CrossVelocity
import AhlbergHoffman.A2.PartE.Route.GoodSet
import AhlbergHoffman.A2.PartE.Route.GoodSetMeasurable
import AhlbergHoffman.A2.PartE.Route.NearestParams
import AhlbergHoffman.A2.PartE.Route.PlusMeasure
import AhlbergHoffman.A2.PartE.Route.ShortFacts
import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable
import AhlbergHoffman.A2.PartE.Route.VelocityParallel

/-!
# The crossing system (cell form)

Facts about the crossing system of the contour construction, in the cell form (see `PartE.Core.Cross`): the states are `CrossState D`, `M = crossMeasure`, `S = crossStep`, `S⁻¹ = crossBack`, `Σ_cross^+ = plusSet`, `P_+ = plusMeasure`, `Σ_good^+ = goodSet`. These are the properties of the crossing system that the gap-emptiness theorem and the contour-bigeodesic lemma use.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- **`P_+` is a probability measure.** `P_+ = M(· | Σ_cross^+)` is a probability measure, i.e. `0 < M(Σ_cross^+) < ∞`. The argument: `M(Σ_cross) ≤ 4 ∑ E T(0, e) < ∞` (parametrization lemma), and the flux identity `∫ d dM = |b - a| u_J ≠ 0` with `v = (v · u_J) u_J` forces `M(Σ_cross^+) > 0`. -/
theorem isProbabilityMeasure_plusMeasure (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    IsProbabilityMeasure (plusMeasure P D Ω u) := by
  exact isProbabilityMeasure_plusMeasure_route P hP hab hGa hGb hD hΩ hμ hu

/-- **`S` and `S⁻¹` preserve `P_+`.** The argument: `S` is a Borel bijection preserving `M` (parametrization lemma), and `Σ_cross^+ = {v · u_J > 0}` is `S`-invariant (`v(Sχ) = v(χ)`). -/
theorem measurePreserving_crossStep_plus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    MeasurePreserving (crossStep D) (plusMeasure P D Ω u) (plusMeasure P D Ω u) ∧
      MeasurePreserving (crossBack D) (plusMeasure P D Ω u) (plusMeasure P D Ω u) := by
  exact measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu

/-- **`S⁻¹` inverts `S`** (`P_+`-almost surely on both sides). The argument: the curve-following map is a bijection of `Σ_cross` (the next crossing and the previous crossing of the level curve). -/
theorem ae_crossBack_crossStep_plus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), crossBack D (crossStep D ξ) = ξ ∧ crossStep D (crossBack D ξ) = ξ := by
  exact ae_crossBack_crossStep_plus_route P hP hD hΩ

/-- **`Σ_good^+` is Borel.** The argument: each defining condition is a countable combination of Borel conditions (the interior-graph proposition for the graph rays, the measurability of the end order). -/
theorem measurableSet_goodSet (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    MeasurableSet (goodSet D G Gm Ga Gb Ω u) := by
  exact measurableSet_goodSet_route P hGm hGa hGb hD hG hΩ hu

/-- **Almost every crossing state is good.** `P_+`-almost surely `χ ∈ Σ_good^+`: `ω ∈ Ω_**`, `x̃_n^±/n → ±|v(χ)| u_J` with `|v(χ)| > 0`, all left rays `g_n^- = γ_{t^+}(x̃_n^-)` coalesce, all right rays `g_n^+ = γ_{t^-}(x̃_n^+)` coalesce, both in `𝒪_J`, and `end(G_a) ≺ e^+ ≺ e^- ≺ end(G_b)` in the cut order at `end(G_{-a})`. The argument: two-sided Birkhoff averages (velocity), the classes `∼_∓` with mass transport and the packing contradiction (no finite classes, two-sided unbounded classes), the Jordan trapping by `α`, `α^+` (coalescence), and the pockets `W_m` with the arcs `A_1`, `A_2` (end order). -/
theorem ae_mem_goodSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ goodSet D G Gm Ga Gb Ω u := by
  exact ae_mem_goodSet_route P hP hab hGm hGa hGb hD hG hΩ hμ hu

/-- **Absolute continuity of the environment marginal.** `π_Ω # P_+ ≪ P`. The argument: `M` has `ω`-marginal `≪ P` (`dM = P(dω) dt ds`). -/
theorem map_env_plusMeasure_ac (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (_hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (_hμ : IsShapeNorm P μ) {u : Plane} (_hu : IsGapDirection μ a b u) :
    (plusMeasure P D Ω u).map (fun ξ : CrossState D => ξ.ω) ≪ P := by
  exact map_env_plusMeasure_ac_of_varParam P hD

/-! ### The dynamics of the crossing system

The lemmas below prove the measure half of the crossing-system proposition (`P_+` is a probability measure,
`S` and `S⁻¹` preserve it and invert each other, `Σ_good^+` is Borel and almost every state is good, absolute
continuity) and supply the measurability and covariance facts used by the coalescence lemmas of `Coalescence.lean`. -/

/-- For `ω ∈ Ω_**` and a good time `t ∈ 𝒟(ω)` the
nearest parameters `t^∓(ω)` of `K(ω)` are points of `K(ω) ∩ (0, 𝔏(ω))`, so that the graphs `𝒢_{t^∓}(ω)` of
the interior-graph proposition are defined, and `t^-(ω) ≤ t ≤ t^+(ω)`. The argument: `t^∓ ∈ K` by compactness
(`VarData.tLower_mem`, `VarData.tUpper_mem`); `0` and `𝔏(ω)` are accumulation points of the parameters `τ ω n ∈
(0, 𝔏(ω))` of the rays of `𝒯(ω) ∩ 𝒪_J` (`VariationPath.lower_param_mem`, `upper_param_mem`,
`selected_interior`), so `K(ω) ∩ [0, t]` contains a point `> 0` and `K(ω) ∩ [t, 𝔏(ω)]` a point `< 𝔏(ω)`. -/
theorem tLower_tUpper_mem_nodes {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω)
    {t : ℝ} (ht : t ∈ D.goodTimes ω) :
    (D.tLower ω t (Ioo_subset_Icc_self ht.1) ∈ D.nodes ω ∩ Ioo 0 (D.L ω) ∧
        D.tLower ω t (Ioo_subset_Icc_self ht.1) ≤ t) ∧
      (D.tUpper ω t (Ioo_subset_Icc_self ht.1) ∈ D.nodes ω ∩ Ioo 0 (D.L ω) ∧
        t ≤ D.tUpper ω t (Ioo_subset_Icc_self ht.1)) := by
  exact tLower_tUpper_mem_nodes_route hΩ hω ht

/-- `r_z(t^±(ω)) = (r_z(t))^±(θ_z ω)` for
`ω ∈ Ω_**`, `t ∈ 𝒟(ω)` and `z ∈ ℤ²` (the proof argument `ht'` of `tLower`/`tUpper` at `θ_z ω` is the domain
`r_z(t) ∈ [0, 𝔏(θ_z ω)]`, which holds by the covariance part of the parametrization lemma). The argument: `r_z` is an increasing bijection
`K(ω) → K(θ_z ω)` and `[0, 𝔏(ω)] → [0, 𝔏(θ_z ω)]` (`IsContourEvent.param_monotone`, `param_zero`,
`param_length`, covariance of the cocycles and of the ray family `IsVarParam.covariant_rays`), so it carries
`max (K(ω) ∩ [0, t])` to `max (K(θ_z ω) ∩ [0, r_z t])` and `min (K(ω) ∩ [t, 𝔏(ω)])` to `min (K(θ_z ω) ∩ [r_z t,
𝔏(θ_z ω)])`. The covariance of the parameter set is the field `IsContourEvent.nodes_covariant`. -/
theorem tLower_tUpper_covariant {P : Measure Config} [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (_hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω) {t : ℝ}
    (ht : t ∈ D.goodTimes ω) (z : Vertex)
    (ht' : rParam D.L D.b ω z t ∈ Icc 0 (D.L (latticeShift z ω))) :
    rParam D.L D.b ω z (D.tLower ω t (Ioo_subset_Icc_self ht.1)) =
        D.tLower (latticeShift z ω) (rParam D.L D.b ω z t) ht' ∧
      rParam D.L D.b ω z (D.tUpper ω t (Ioo_subset_Icc_self ht.1)) =
        D.tUpper (latticeShift z ω) (rParam D.L D.b ω z t) ht' := by
  exact tLower_tUpper_covariant_route hΩ hω ht z ht'

/-- The measure `M = crossMeasure P D Ω` on `Σ_cross` is
finite, `S = crossStep D` and `S⁻¹ = crossBack D` preserve `M`, and `S⁻¹ ∘ S = S ∘ S⁻¹ = id` `M`-almost surely
(the maps are Borel; they fall back to the identity off the full-measure event `TransAt`). The argument:
`M(Σ_cross) ≤ 4 ∑ E T(0, e) < ∞` (parametrization lemma); `S` is the curve-following bijection, written piecewise as the
marked shifts `Φ_z`, which preserve `dΛ = P(dω) 1_{0 < t < 𝔏} dt ds`. In the cell form this is
the closed corner-flux development: `levelMeasure_outSet_lt_top` (finiteness of `currentMeasure`),
`measurePreserving_translatedSuccessor`/`measurePreserving_translatedPredecessor`, `OrbitSet` (inverse
bijections), and the restriction to `Σ_cross`, which is invariant modulo `M` since `Ω_**` is shift invariant
(`IsContourEvent.invariant`) and `r_z` maps `𝒟(ω)` onto `𝒟(θ_z ω)` (`IsContourEvent.goodTimes_covariant`). -/
theorem crossMeasure_finite_measurePreserving (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D)
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    IsFiniteMeasure (crossMeasure P D Ω) ∧
      MeasurePreserving (crossStep D) (crossMeasure P D Ω) (crossMeasure P D Ω) ∧
      MeasurePreserving (crossBack D) (crossMeasure P D Ω) (crossMeasure P D Ω) ∧
      ∀ᵐ ξ ∂(crossMeasure P D Ω), crossBack D (crossStep D ξ) = ξ ∧ crossStep D (crossBack D ξ) = ξ := by
  exact crossMeasure_finite_measurePreserving_route P hP hD hΩ

/-- **The flux identity** `∫ d dM = |b - a| u_J`,
for the displacement `d = z_1 = zPos D · 1` of the cell of the crossing orbit per step (`z_n / n` and `x̃_n^- / n` have the same limit). The
argument: `∫ d dM = -Rot (b - a)` by the parametrization lemma (`∫ (a_t(y) - a_t(x)) dt = (B_b - B_a)(x, y)`), the per-cell
chord flux, and `E (B_b - B_a)(0, z) = (b - a)(z)` (the canonical-family theorem); then
`-Rot (b - a) = |b - a| u_J` from `(b - a)(u_J) = 0` and the counterclockwise order of `a`, `b`
(`IsGapDirection`). In the cell form this is `integral_displacement_eq`/`exists_finite_invariantCurrent`
(`∫ crossingDisplacement d currentMeasure = rotSlope (b - a)`), `z_1 = -(crossingDisplacement of the
predecessor)` (`toPlane_predecessor_q`), invariance of the current under `translatedPredecessor`, and the
identification of `rotSlope (b - a)` with `-|b - a| u` (`Direction.lean`: `inner_planeRot_rotSlope`). -/
theorem integral_zPos_crossMeasure (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    Integrable (fun ξ : CrossState D => toPlane (zPos D ξ 1)) (crossMeasure P D Ω) ∧
      ∫ ξ, toPlane (zPos D ξ 1) ∂(crossMeasure P D Ω) = ‖b - a‖ • u := by
  exact integral_zPos_crossMeasure_route P hP hab hGa hGb hD hΩ hμ hu

/-- **The orbit notation and covariance of the crossing sequence and of the rays:** `M`-almost surely, for every
`j ∈ ℤ` (`S^j = crossIter D j`) and `n ∈ ℤ`, the environment of `S^j χ` is `θ_{z_j(χ)} ω`, and
`z_n(S^j χ) = z_{n+j}(χ) - z_j(χ)`, `x̃_n^∓(S^j χ) = x̃_{n+j}^∓(χ) - z_j(χ)` and `g_n^σ(S^j χ) = g_{n+j}^σ(χ) -
z_j(χ)` (the whole rays, both signs). The pathwise cocycle identity `z_{n+m}(χ) = z_n(χ) + z_m(S^n χ)` is this
statement for `j = n` (together with `crossAt_add`). The argument: `S` shifts the crossing sequence by
`z_1`, with `ω ↦ θ_{z_1} ω`, `t ↦ r_{z_1}(t)`, `s ↦ (s - a_t(z_1))/m_{z_1}(t)`: the profile law `TransAt`
(parametrization lemma) holds `M`-almost surely for all `z` (`ae_levelMeasure_transAt`, `currentMeasure_map_ac`), whence
`crossingPredecessor_cov`; the rays are the trajectories of one arrow field, which is `(θ_z, r_z)`-covariant
(`IsContourGraph.covariant`, `IsContourEvent.graph_covariant`) with `r_z(t^±(ω)) = (r_z t)^±(θ_z ω)`
(`tLower_tUpper_covariant`); the iterates follow by induction using the invariance of `M`. -/
theorem ae_crossIter_covariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ j : ℤ,
      (crossIter D j ξ).ω = latticeShift (zPos D ξ j) ξ.ω ∧
        ∀ n : ℤ, zPos D (crossIter D j ξ) n = zPos D ξ (n + j) - zPos D ξ j ∧
          xMinus D (crossIter D j ξ) n = xMinus D ξ (n + j) - zPos D ξ j ∧
          xPlus D (crossIter D j ξ) n = xPlus D ξ (n + j) - zPos D ξ j ∧
          ∀ (σ : Bool) (k : ℕ),
            sideRay D G (crossIter D j ξ) σ n k = sideRay D G ξ σ (n + j) k - zPos D ξ j := by
  exact ae_crossIter_covariant_route P hP hD hΩ

/-- **Two-sided Birkhoff velocity.** There is a
Borel, integrable, `S`-invariant (`M`-almost surely) function `V : Σ_cross → ℝ²` (the velocity `v(χ)`) with
`x̃_n^-(χ)/n → V(χ)` as `n → +∞` and `x̃_{-n}^-(χ)/n → -V(χ)` `M`-almost surely (`HasCrossVelocity`), and
`∫ V dM = ∫ z_1 dM` (the mean of the displacement `z_1 = zPos D · 1`; by the flux identity this is `|b - a| u_J`). The
argument: `S` is an invertible measure-preserving map of the finite measure `M`, `z_n` is the Birkhoff sum
of the bounded step `z_1` along the orbit (orbit covariance), `x̃_n^- - z_n` is bounded, and the two-sided Birkhoff theorem
applies: `Infra/Ergodic/TwoSided` `ae_tendsto_sum_zpow_div_condExp`, `PartB.exists_orbitVelocity`. -/
theorem exists_crossVelocity (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    ∃ V : CrossState D → Plane, Measurable V ∧ Integrable V (crossMeasure P D Ω) ∧
      (∀ᵐ ξ ∂(crossMeasure P D Ω), HasCrossVelocity D ξ (V ξ)) ∧
      (∀ᵐ ξ ∂(crossMeasure P D Ω), V (crossStep D ξ) = V ξ) ∧
      ∫ ξ, V ξ ∂(crossMeasure P D Ω) = ∫ ξ, toPlane (zPos D ξ 1) ∂(crossMeasure P D Ω) := by
  exact exists_crossVelocity_route P hP hD hΩ

/-- **The velocity is parallel to `u_J`:** `M`-almost surely every velocity `v` of the crossing sequence satisfies
`v = (v · u_J) u_J`. The argument: the two rays `γ_{t^+}(x̃_0^-) ⊂ {a_t > s}` and `γ_{t^-}(x̃_0^+) ⊂
{a_t < s}` (`sideRay_phase_route`) have direction set `{+u_J}` (`PartB.ae_gap_dir_eq_corner`, an almost sure fact for `P`
that reaches `M` through the absolute continuity of the environment marginal of `M`,
`CornerFlux.currentMeasure_env_ac`), cross no edge of the orbit, and start at the two ends of its crossed edge; if the
velocity `v ≠ 0`, `CornerFlux.orbitSeparation` places their far directions in the two opposite closed semicircles
of `v`, so `u_J = ±v/|v|`. This is the cell form of the statement that the level curve `Γ` accumulates at `+u_J`: the orbit is the level curve, and its far directions are those of the velocity. -/
theorem ae_crossVelocity_parallel (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ v : Plane, HasCrossVelocity D ξ v → v = inner ℝ v u • u := by
  exact ae_crossVelocity_parallel_route P hP hab hGa hGb hD hΩ hμ hu

/-- **`M(Σ_cross^+) > 0` and invariance of `Σ_cross^+`.** `M(Σ_cross^+) > 0`, and `Σ_cross^+ = {v · u_J > 0}` is `S`-invariant and `S⁻¹`-invariant
(`M`-almost surely). The argument: `∫ (v · u_J) dM = |b - a| > 0` (the velocity formula and the flux identity, with
`v = (v · u_J) u_J`; `a ≠ b` by `IsGap`) gives a set of positive measure on which `v · u_J > 0`; the
velocity is `S`-invariant (by the two-sided Birkhoff velocity, or by orbit covariance for `j = ±1`: `x̃_n^-(S χ)/n` and `x̃_{n+1}^-(χ)/n` have the same limit). -/
theorem plusSet_measure_pos_invariant (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (_hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    0 < crossMeasure P D Ω (plusSet D Ω u) ∧
      ∀ᵐ ξ ∂(crossMeasure P D Ω),
        (crossStep D ξ ∈ plusSet D Ω u ↔ ξ ∈ plusSet D Ω u) ∧
          (crossBack D ξ ∈ plusSet D Ω u ↔ ξ ∈ plusSet D Ω u) := by
  exact plusSet_measure_pos_invariant_route P hP hab hGa hGb hD hΩ hμ hu

/-- **Measurability of the crossing system:**
`Σ_cross` and `Σ_cross^+` are Borel, and `z_n`, `x̃_n^∓` are Borel functions of `χ` (for every `n ∈ ℤ`). The
argument: `(ω, t) ↦ 1{t ∈ 𝒟(ω)}` is Borel (parametrization lemma), `Ω_**` is Borel, `a_t(x)` is Borel
(`MeasurablePathFamily.deriv_measurable`), so the crossing sequence is a composition of the Borel maps
`measurable_crossingPredecessor`/`measurable_crossingSuccessor`; `Σ_cross^+` is the set where the Borel sequences
`n⁻¹ x̃_{±n}^-` converge to `±v` with `v · u_J > 0`. -/
theorem measurableSet_crossSet_plusSet {P : Measure Config} [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) :
    MeasurableSet (crossSet D Ω) ∧ MeasurableSet (plusSet D Ω u) ∧
      ∀ n : ℤ, Measurable (fun ξ : CrossState D => zPos D ξ n) ∧
        Measurable (fun ξ : CrossState D => xMinus D ξ n) ∧
        Measurable (fun ξ : CrossState D => xPlus D ξ n) := by
  exact measurableSet_crossSet_plusSet_route hD hΩ u

/-- **Measurability of the rays:** for `σ ∈ {-, +}` (`false`, `true`) the parameter `u_σ(ω)` (`sideTime`) and every
vertex `g_n^σ(χ)(k)` of the rays are Borel in `χ`, hence the relation `m ∼_σ n :⟺ end(g_m^σ) = end(g_n^σ)`
(coalescence of the rays) is a Borel relation. The argument: `t^±` is Borel (parametrization lemma), the arrow
field is Borel in `(ω, u)` at every vertex (`IsContourGraph.measurable`), `x̃_n^∓` is Borel (measurability of the crossing system), the
trajectory is a countable iteration, and `{∃ i j, ∀ k, g(i + k) = h(j + k)}` is a countable combination of Borel
events (`PartB.Transfer.measurableSet_coalesce`). The `S`-covariance `m ∼_σ n` at `S χ` iff `m + 1 ∼_σ n + 1` at
`χ` follows from orbit covariance (translation preserves coalescence). -/
theorem measurable_sideRay {P : Measure Config} [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) :
    Measurable (fun ξ : CrossState D => sideTime D ξ σ) ∧
      (∀ (n : ℤ) (k : ℕ), Measurable (fun ξ : CrossState D => sideRay D G ξ σ n k)) ∧
      ∀ m n : ℤ, MeasurableSet {ξ : CrossState D | Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)} := by
  exact measurable_sideRay_route hD hG σ

end AhlbergHoffman.A2.PartE
