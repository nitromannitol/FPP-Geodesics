/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.LatticeShift
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AhlbergHoffman.A2.PartF.Wired

/-!
# Global coalescence of `G_{ρ±}` and positive vertical flux

Part (i), global coalescence:
the non-coalescence event `E_nc(x₁, x₂, w₀, P₂)` with the observables `Φ`, `Ψ`, the lowering of one eligible edge, Cases B and A,
the shift inequality for `Ψ`, the drop of `Φ`, the three regimes closed by `measure_eq_zero_of_resampling_count`, and the assembly
of the full event `Ω₄`. Part (ii): `𝒥_int^+(ω)` is almost surely nonempty and carries positive vertical flux.

Conventions. `E_nc(x₁, x₂, w₀, P₂)` is the predicate `Encl ω ρ` (defining equation; `ρ = ρ*(w₀, P₂; ω)` is determined by
`IsRhoStar`, almost surely uniquely; `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))` is `cutLT C J ω x₂ (G_{ρ+}(x₂)) (G_{ρ+}(x₁))`, the convention of
`AhlbergHoffman.A2.PartF.Obligations.NonCoalescence`). `g₁ = G_{ρ+}(x₁; ω)`, `g₂ = G_{ρ+}(x₂; ω)`; the Busemann function `B_{g₂}` is a function `B₂` with
`IsBusemann ω g₂ B₂` (unique, and existing almost surely), `Φ = sup_{z ∈ V(g₁)} d_{B_{g₂}}(x₁, z)` and `Ψ = B_{g₂}(x₁, x₂)`. The
lowering of an edge and the full events `Ω₂`, `Ω_m` are as in `AhlbergHoffman.A2.PartF.Stmt.Selector` and
`AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw`. `𝒥_int^+(ω)` is `jumpSetIntPlus P μ J O Ms Xint ω` with the Palm data
(`H₀ ∈ ℕ`, `H₀ ≥ 1`, `P(A_{H₀}(0)) > 0`, `Xint = 𝒳_int^+ = palmIntPlusRec … X R`, `Y` the sites of `S_int`). The restricted set `Xint` is only
`𝐐₀`-null-measurable (`measure_palmIntPlus_diff_palmIntPlusRec`): it is not a Borel set for every datum `R` of the specification, because `IsPalmInverse` constrains `R`
almost surely only. The Borel statements of `𝒥_int^+` therefore go through a Borel subset `Xb ⊆ Xint` with `𝐐₀(Xint ∖ Xb) = 0`
(`exists_isJumpSubfamily_jumpSetIntPlus`), and the statements about `Xint` itself are about `𝐐₀`-almost every point or about `P`-almost every `ω`
(`ae_jumpSetIntPlus_nonempty`, `lintegral_jump_observable_pos`, `jumpSetIntPlus_nonempty_and_flux_pos`).

Remarks. (1) Every left-anchored `ρ` is `ρ*(w₀, P₂; ω)` for a tuple, from a countable family, satisfying
the `E_nc` conditions: `globallyCoalescent_Gp_of_anchored` shows this with prefixes that avoid the cut rays. (2) `𝒥_int^+` is
`ℤ²`-covariant and Borel only after a restriction: the covariance of `O` and of the anchoring and coalescence clauses holds only on a shift-invariant Borel full event, and
the clause "`ρ ∈ 𝒥_int^+(ω)`" must be restricted to that event to be `ℤ²`-covariant and Borel for every `ω`; moreover the
clause `(θ_z ω, ρ) ∈ 𝒳_int^+` is Borel only for a Borel version of the restricted Palm set: `exists_isJumpSubfamily_jumpSetIntPlus` states both,
which `flux_lower_bound` needs, and shows that the Borel version changes `𝒥_int^+(ω)` only on a `P`-null set of `ω` (a `𝐐₀`-null set of Palm points
has `P`-null saturation, by the definition of `𝐐₀`, `IsPalmMeasure`). (3) The measurability of `{𝒥_int^+(ω) ≠ ∅}` (a projection of a Borel set: analytic, universally measurable) is used with
the zero-one law for null-measurable, almost surely shift-invariant events (`ae_jumpSetIntPlus_nonempty`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- The event `E_nc` and the observables `Φ`, `Ψ` are Borel,
and `Φ ∈ [0, 2 T(x₁, x₂)]` on `E_nc`. For `x₁, x₂, w₀` and a path `P₂` there is a Borel full event `Ω_m` such that
`Ω_m ∩ E_nc` is Borel, for every Borel `T ⊆ [-∞, ∞]` and Borel `T' ⊆ ℝ` the sets `Ω_m ∩ {ω ∈ E_nc : Φ(ω) ∈ T}` and
`Ω_m ∩ {ω ∈ E_nc : Ψ(ω) ∈ T'}` are Borel, and for `ω ∈ Ω_m` and `ρ`, `B₂` with `Encl ω ρ` and `IsBusemann ω g₂ B₂`: `0
≤ Φ ≤ 2 T(x₁, x₂) < ∞`. Uses: the Borel measurability of `ρ*`, `measurable_oneSided_joint`,
`AhlbergHoffman.A2.PartD.measurableSet_endsLE` (the end order is Borel in `(ω, g, g')`),
`AhlbergHoffman.R418.exists_isBusemann` (the Busemann function of `g₂` exists, and is the pointwise limit of
measurable functions), `defect_le_busemann_diff` (`d_{B_{g₂}}(x₁, z) ≤ 2 T(x₁, x₂)` when `end(G_{ρ+}(x₂)) ≺
end(G_{ρ+}(x₁))`), `IsCanon` (measurable canonical rays). Proof: on a Borel full event `Ω_m`, `ω ↦ ρ*(ω)` is
Borel on its domain and the compositions `ω ↦ G_{ρ*+}(x_i; ω)_k`, `B_{ρ*±}(w₀, x₁; ω)` are Borel (`measurable_oneSided_joint`); the prefix,
jump and order clauses (`cutLT` is a Borel relation, `measurableSet_endsLE`) define Borel sets, so `E_nc` is Borel. The Busemann
function of `g₂` is `B₂(x₁, z) = lim_k (T(x₁, (g₂)_k) - T(z, (g₂)_k))`, a limit of Borel functions of `ω` along the
Borel rays `g₂(ω)`, and exists on `Ω_m` (`exists_isBusemann`), so `Φ = sup_m d_{B₂}(x₁, (g₁)_m)` and `Ψ = B₂(x₁, x₂)`
are Borel on `E_nc ∩ Ω_m`. The bounds `0 ≤ Φ ≤ 2 T(x₁, x₂)` are `defect_le_busemann_diff` and `|B₂| ≤ T`. -/
theorem E_nc_borel_and_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex) (Encl : Config → Slope → Prop)
    (hEncl : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))) :
    ∃ Ωm : Set Config, MeasurableSet Ωm ∧ P Ωm = 1 ∧ MeasurableSet (Ωm ∩ {ω | ∃ ρ, Encl ω ρ}) ∧
      (∀ T : Set EReal, MeasurableSet T →
        MeasurableSet (Ωm ∩ {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧
          IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈ T})) ∧
      (∀ T' : Set ℝ, MeasurableSet T' →
        MeasurableSet (Ωm ∩ {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧
          IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧ B₂ x₁ x₂ ∈ T'})) ∧
      ∀ ω ∈ Ωm, ∀ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ → IsBusemann ω (O.Gp ρ ω x₂) B₂ →
        0 ≤ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∧ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ≤ (((2 * (passageTime ω x₁ x₂ : ℝ)) : ℝ) : EReal) := by
  exact Wired.F644 P hP hμ hQ hC hJ hO hc A₀ Ms hMs x₁ x₂ w₀ P₂ Encl hEncl

/-- Case B. There is a Borel full event `Ω₂` such that for `ω' ∈
Ω₂`, `ρ ∈ D_acc^+` (so `G_{ρ+}` is the prefix limit along `Q ∩ J`, `r(s) ↓ r(ρ)`), vertices `x₁, x₂` and an edge `e`
of `g₁' = G_{ρ+}(x₁; ω')`: if there is `s₀ ∈ Q ∩ J` with `r(s₀) > r(ρ)` such that `e ∈ E(G_s(x₂; ω'))` for all `s ∈ Q
∩ J` with `r(ρ) < r(s) < r(s₀)`, then `G_{ρ+}(x₂; ω')` coalesces with `G_{ρ+}(x₁; ω')`; in particular `end(G_{ρ+}(x₂;
ω')) ≺ end(G_{ρ+}(x₁; ω'))` fails, i.e. `ω' ∉ E_nc`. Uses: `oneSided_isCalibratedGraph` (compatibility and geodesic property of the
out-degree-1 graph `G_{ρ+}(·; ω')`), `ae_tendsto_canonicalRays_oneSided` (`G_{ρ+}(x₂; ω') = lim_{s ↓ ρ} G_s(x₂; ω')` in prefix), A2 (iv) (unique
geodesics `G_{ω'}(x₂, p)`, `G_{ω'}(x₂, q)`), `PartD.EndsLT` irreflexivity on coalescent rays (`EndsCCW` is congruent
under `Coalesce`). Proof: each `G_s(x₂; ω')` is a geodesic ray (A2, positive weights: simple) using `e = {p, q}`; its
first visit to `{p, q}` is an endpoint `u`, reached along the unique geodesic `G_{ω'}(x₂, u)`, and after `u` it steps
along `e` (the ray is simple, so the next vertex is the other endpoint). So every such ray starts with one of the two
fixed finite paths `G_{ω'}(x₂, p) ∪ {e}` or `G_{ω'}(x₂, q) ∪ {e}`; the prefix limit as `r(s) ↓ r(ρ)` therefore starts
with one of them too, so `e ∈ E(g₂')`, `g₂' = G_{ρ+}(x₂; ω')`. Both `g₁'` and `g₂'` traverse `e` in the same direction
(opposite directions would give the arrows `p → q → p` of the out-degree-1 graph, i.e. a cycle, impossible for
geodesic rays), so by compatibility of `G_{ρ+}(·; ω')` (`G_{ρ+}(p) = g₁'[p, ∞) = g₂'[p, ∞)`) they share their tails. A
coalescent pair is not strictly ordered (`EndsLT` is irreflexive on coalescence classes). -/
theorem coalesce_of_shared_edge_rationals (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω' ∈ Ω₂, ∀ (ρ : Slope) (x₁ x₂ : Vertex) (e : Edge),
      ρ ∈ accRight μ (slopeSet P) Q J → PartD.RayUsesEdge (O.Gp ρ ω' x₁) e →
      (∃ s₀ ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r s₀ ∧ ∀ s ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r s →
        Chart.r s < Chart.r s₀ → PartD.RayUsesEdge (C.G s ω' x₂) e) →
        Coalesce (O.Gp ρ ω' x₂) (O.Gp ρ ω' x₁) ∧
          ¬ cutLT C J ω' x₂ (O.Gp ρ ω' x₂) (O.Gp ρ ω' x₁) := by
  exact Wired.F645 P hP hμ hQ hC hJ hO

/-- Case A, the ray `g₂` is unchanged (step (a) of `caseA_lowered_ray_stable`). Under the premises of `caseA_lowered_ray_stable` (with `Ω₂` of full measure): `G_{ρ+}(x₂; ω') = G_{ρ+}(x₂; ω) = g₂`, `V(g₁) ∩ V(g₂) = ∅` and `T_{ω'}(x₂, (g₂)_k) = T_ω(x₂, (g₂)_k)` for all `k`. Uses: the lowering lemmas
(the lowering keeps `g₁` and `ρ*`, at the base point `x₁`), the coalescence of canonical rays after a lowering (canonical rays share tails), `disjoint_rays_of_cutLT` (`V(g₁) ∩ V(g₂) = ∅` for strictly ordered ends), `AhlbergHoffman.A2.fixed_slope_uniqueness`, `ae_tendsto_canonicalRays_oneSided` (`G_{ρ+}(x₂; ω') = lim_j G_{s_j}(x₂; ω')` in prefix), the properties of anchored slopes (`ρ ∈ D_acc^+`), A2 (iv). Proof: `G_{s_j}(x₂; ω')` avoids `e` and `ω' ≤ ω` agrees with `ω` off `e`, so it is an `ω`-geodesic ray of slope `s_j`,
hence `G_{s_j}(x₂; ω)` by `fixed_slope_uniqueness`; prefix limits give `g₂' = lim G_{s_j}(x₂; ω') = lim G_{s_j}(x₂; ω) = g₂`. Disjointness is `disjoint_rays_of_cutLT`. `g₂` is an `ω'`-geodesic ray (it is `g₂'`) avoiding `e ∈ E(g₁)` (disjointness), so its `ω'`- and `ω`-costs agree on every segment and `T_{ω'}(x₂, (g₂)_k) = T_ω(x₂, (g₂)_k)`. -/
theorem caseA_lowered_ray_eq_disjoint (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) :
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            O.Gp ρ ω' x₂ = O.Gp ρ ω x₂ ∧
            Disjoint (Set.range (O.Gp ρ ω x₁)) (Set.range (O.Gp ρ ω x₂)) ∧
            ∀ k : ℕ, passageTime ω' x₂ (O.Gp ρ ω x₂ k) = passageTime ω x₂ (O.Gp ρ ω x₂ k) := by
  exact Wired.F665 P hP hμ hQ hC hJ hO hc A₀ Ms hMs

/-- Case A, the Busemann function of `g₂` at far vertices of `g₁` (step (b) of `caseA_lowered_ray_stable`). Under the premises of `caseA_lowered_ray_stable` (with `Ω₂` of full measure): for the Busemann functions `B₂`, `B₂'` of `g₂ = G_{ρ+}(x₂; ω)` in `ω`, `ω'`, every real `c` with `Φ(ω) ≤ c` and every `m` with `T_ω(x₁, z) > T_ω(x₁, q) + T_ω(x₁, x₂) + c/2 + 1`
for `z = (g₁)_m` (`q` the head of `e` on `g₁`): `B₂'(x₂, z) = B₂(x₂, z)`. Uses: `caseA_lowered_ray_eq_disjoint` (`g₂` is a ray of `ω'` avoiding `e`, with equal costs), the lower bound for paths through `e` in the excess argument (the excess of a path through `e` is `> -B + 2`), the invariance of the Busemann values of cylinder rays under the lowering in that argument, A2 (iv). Proof: for `z = (g₁)_m` as stated, any path from `z` to `(g₂)_k` through `e = {u₁, u₂}` costs at least
`T_ω(x₁, z) - 2 T_ω(x₁, q) - T_ω(x₁, x₂) + [terms ≥ 0]`, which exceeds `-B₂^ω(x₂, z) + 2` (the displayed chain: `T(x₁, z) - B_{g₂}(x₁, z) ≤ Φ ≤ c` and `B₂(x₁, z) = B₂(x₁, x₂) + B₂(x₂, z)`), so the `ω'`-geodesic from `z` to `(g₂)_k` avoids `e` for large `k`, `T_{ω'}(z, (g₂)_k) = T_ω(z, (g₂)_k)`, and with `T_{ω'}(x₂, (g₂)_k) = T_ω(x₂, (g₂)_k)` (`caseA_lowered_ray_eq_disjoint`) the Busemann limits `B₂'(x₂, z) = B₂(x₂, z)` agree. -/
theorem caseA_busemann_eq_far (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) :
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ (c : ℝ) (j m : ℕ), (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ≤ (c : EReal) →
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                (passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) + passageTime ω x₁ x₂ + c / 2 + 1 <
                  passageTime ω x₁ (O.Gp ρ ω x₁ m) →
                B₂' x₂ (O.Gp ρ ω x₁ m) = B₂ x₂ (O.Gp ρ ω x₁ m) := by
  exact Wired.F666 P hP hμ hQ hC hJ hO hc A₀ Ms hMs

/-- Case A (with the
lowering step, which keeps `ρ*` and `g₁` at the base point `x₁`). There is a Borel full event `Ω₂` such that
for `ω, ω' ∈ Ω₂`, `ω' = ω` with an edge `e` of `g₁ = G_{ρ+}(x₁; ω)` outside `E(K_n)` lowered to `s ≤ ω_e` (`d = ω_e -
s ≤ M_*`; premises of the lowering lemma), a vertex `x₂` with `end(G_{ρ+}(x₂; ω)) ≺ end(G_{ρ+}(x₁; ω))`, and a sequence `s_j ∈ Q ∩
J` with `r(s_j) ↓ r(ρ)` and `e ∉ E(G_{s_j}(x₂; ω'))` for all `j`: `G_{ρ+}(x₂; ω') = G_{ρ+}(x₂; ω) = g₂`; `V(g₁) ∩
V(g₂) = ∅`; `T_{ω'}(x₂, (g₂)_k) = T_ω(x₂, (g₂)_k)` for all `k`; and for the Busemann functions `B₂`, `B₂'` of `g₂` in
`ω`, `ω'`, every real `c` with `Φ(ω) ≤ c` and every `m` with `T_ω(x₁, z) > T_ω(x₁, q) + T_ω(x₁, x₂) + c/2 + 1` for `z
= (g₁)_m` (`q` the head of `e` on `g₁`) has `B₂'(x₂, z) = B₂(x₂, z)`. Uses: `caseA_lowered_ray_eq_disjoint` (`g₂' = g₂`, disjointness, equal passage times), `caseA_busemann_eq_far` (the Busemann equality at far vertices of `g₁`). Proof: the conclusion is the conjunction of the conclusions of these two lemmas under the same premises; the Borel full event `Ω₂` is the intersection of their events. -/
theorem caseA_lowered_ray_stable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) :
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            O.Gp ρ ω' x₂ = O.Gp ρ ω x₂ ∧
            Disjoint (Set.range (O.Gp ρ ω x₁)) (Set.range (O.Gp ρ ω x₂)) ∧
            (∀ k : ℕ, passageTime ω' x₂ (O.Gp ρ ω x₂ k) = passageTime ω x₂ (O.Gp ρ ω x₂ k)) ∧
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ (c : ℝ) (j m : ℕ), (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ≤ (c : EReal) →
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                (passageTime ω x₁ (O.Gp ρ ω x₁ (j + 1)) : ℝ) + passageTime ω x₁ x₂ + c / 2 + 1 <
                  passageTime ω x₁ (O.Gp ρ ω x₁ m) →
                B₂' x₂ (O.Gp ρ ω x₁ m) = B₂ x₂ (O.Gp ρ ω x₁ m) := by
  exact Wired.F646 P hP hμ hQ hC hJ hO hc A₀ Ms hMs

/-- The shift inequality for `Ψ`. Under the hypotheses of `caseA_lowered_ray_stable` (Case
A), for the Busemann functions `B₂`, `B₂'` of `g₂` in `ω`, `ω'`, and `q` the head of `e` on `g₁`, with `d = ω_e - s`:
`B₂(x₁, x₂) + min(0, d_{B₂}(x₁, q) - d) ≤ B₂'(x₁, x₂) ≤ B₂(x₁, x₂) + d_{B₂}(x₁, q) - d`, where `d_{B₂}(x₁, q) =
T_ω(x₁, q) - B₂(x₁, q)`. Uses: `caseA_lowered_ray_stable` (`g₂` is the same ray in `ω`, `ω'`, avoiding `e`, with equal costs),
the stability of `g₁` under the lowering, the properties of Busemann functions of rays (`B₂`, `B₂'` additive and dominated), A2 (iv), the lowering lemma. Proof: write `e =
(p, q)` forward along `g₁`, so `T_ω(x₁, q) = T_ω(x₁, p) + ω_e`. Upper bound: route `x₁ →(g₁) p →(e) q →(ω-geodesic)
(g₂)_k` in `ω'`: `T_{ω'}(x₁, (g₂)_k) ≤ T_ω(x₁, q) - d + T_ω(q, (g₂)_k)` (the geodesic from `q` to `(g₂)_k` costs the
same in `ω'` as in `ω` or less); subtract `T_{ω'}(x₂, (g₂)_k) = T_ω(x₂, (g₂)_k)` and let `k → ∞`: `B₂'(x₁, x₂) ≤
T_ω(x₁, q) - d + B₂(q, x₂)`, and `T_ω(x₁, q) + B₂(q, x₂) = d_{B₂}(x₁, q) + B₂(x₁, q) + B₂(q, x₂) = d_{B₂}(x₁, q) +
B₂(x₁, x₂)` by additivity. Lower bound: decompose a simple path from `x₁` to `(g₂)_k` in `ω'` into the cases avoiding
`e` (cost `≥ T_ω(x₁, (g₂)_k)`), traversing `p → q` (cost `≥ T_ω(x₁, q) - d + T_ω(q, (g₂)_k)`) or `q → p` (cost `≥
T_ω(x₁, q) + ω_e - d + T_ω(p, (g₂)_k) ≥ T_ω(x₁, q) - d + T_ω(q, (g₂)_k)`); subtracting `T_ω(x₂, (g₂)_k)` and passing
to the limit gives `B₂'(x₁, x₂) ≥ B₂(x₁, x₂) + min(0, d_{B₂}(x₁, q) - d)`. -/
theorem psi_shift_of_lowering (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) :
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ j : ℕ,
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                B₂ x₁ x₂ + min 0 (bDefect ω B₂ x₁ (O.Gp ρ ω x₁ (j + 1)) - ((ω e : ℝ) - (s : ℝ))) ≤
                    B₂' x₁ x₂ ∧
                  B₂' x₁ x₂ ≤ B₂ x₁ x₂ +
                    (bDefect ω B₂ x₁ (O.Gp ρ ω x₁ (j + 1)) - ((ω e : ℝ) - (s : ℝ))) := by
  exact Wired.F647 P hP hμ hQ hC hJ hO hc A₀ Ms hMs

/-- The drop of `Φ` in Case A. Under the hypotheses of `caseA_lowered_ray_stable`
(Case A), for the Busemann functions `B₂`, `B₂'` of `g₂` in `ω`, `ω'`, with `d = ω_e - s`, `q` the head of `e` on `g₁`
and `Φ(ω) = sup_{z ∈ V(g₁)} d_{B₂}(x₁, z)` (finite, `≤ 2 T(x₁, x₂)` by `defect_le_busemann_diff`): `Φ(ω') ≤ Φ(ω) - min(d, d_{B₂}(x₁, q))`,
where `Φ(ω') = sup_{z ∈ V(g₁)} d_{B₂'}^{ω'}(x₁, z)`. Uses: `psi_shift_of_lowering` (its left inequality), `caseA_lowered_ray_stable`
(`B₂'(x₂, z) = B₂(x₂, z)` for remote `z`, `T_{ω'}(x₁, z) = T_ω(x₁, z) - d`), `defect_le_busemann_diff` (`Φ(ω) < ∞`). Proof: for remote `z =
(g₁)_m` (as in `caseA_lowered_ray_stable` with `c = 2 T(x₁, x₂)`), `B₂'(x₁, z) = B₂'(x₁, x₂) + B₂'(x₂, z) = B₂'(x₁, x₂) + B₂(x₂, z)`
(additivity and `caseA_lowered_ray_stable`), and `T_{ω'}(x₁, z) = T_ω(x₁, z) - d` (the lowering lemma on `g₁`). Subtracting and using the
left inequality of `psi_shift_of_lowering`, `d_{B₂'}^{ω'}(x₁, z) = T_ω(x₁, z) - d - B₂'(x₁, x₂) - B₂(x₂, z) ≤ d_{B₂}^ω(x₁, z) - d -
min(0, d_{B₂}(x₁, q) - d) = d_{B₂}^ω(x₁, z) - min(d, d_{B₂}(x₁, q))`. The remote `z` are cofinal in `V(g₁)` and `m ↦
d_{B₂'}^{ω'}(x₁, (g₁)_m)` is nondecreasing, so letting `z → g₁` gives the inequality for the suprema. -/
theorem phi_drop_of_lowering (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) :
    ∃ Ω₂ : Set Config, MeasurableSet Ω₂ ∧ P Ω₂ = 1 ∧ ∀ ω ∈ Ω₂, ∀ ω' ∈ Ω₂,
      ∀ (x₁ w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) (n : ℕ) (e : Edge) (s : ℝ≥0),
        ρ ∈ slopeSet P ∩ J.int μ → 1 ≤ P₂.length →
          PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ →
          P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length →
          P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length →
          2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ →
        max |x₁.1| |x₁.2| + max |w₀.1| |w₀.2| + (P₂.length : ℤ) < (n : ℤ) →
          ω' = PartD.lowerEdge ω e s → PartD.RayUsesEdge (O.Gp ρ ω x₁) e → ¬ PartB.IsBoxEdge n e →
          s ≤ ω e → (ω e : ℝ) - (s : ℝ) ≤ Ms →
          ∀ x₂ : Vertex, cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
            (∃ sj : ℕ → Slope, (∀ i, sj i ∈ Q ∩ J.arc μ) ∧ (∀ i, Chart.r ρ < Chart.r (sj i)) ∧
              Tendsto (fun i => Chart.r (sj i)) atTop (𝓝 (Chart.r ρ)) ∧
              ∀ i, ¬ PartD.RayUsesEdge (C.G (sj i) ω' x₂) e) →
            ∀ (B₂ B₂' : Vertex → Vertex → ℝ), IsBusemann ω (O.Gp ρ ω x₂) B₂ →
              IsBusemann ω' (O.Gp ρ ω x₂) B₂' → ∀ j : ℕ,
                s(O.Gp ρ ω x₁ j, O.Gp ρ ω x₁ (j + 1)) = (e : Sym2 Vertex) →
                (⨆ z ∈ Set.range (O.Gp ρ ω' x₁), (((passageTime ω' x₁ z : ℝ) - B₂' x₁ z : ℝ) : EReal)) + ((min ((ω e : ℝ) - (s : ℝ))
                  (bDefect ω B₂ x₁ (O.Gp ρ ω x₁ (j + 1))) : ℝ) : EReal) ≤ (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) := by
  exact Wired.F648 P hP hμ hQ hC hJ hO hc A₀ Ms hMs

/-- The regime `Φ ∈ [r₀, r₀ + δ₀/8)`, `r₀ = j δ₀/8 ≥ δ₀/4`
(`j ≥ 2`). For `x₁, x₂, w₀`, a path `P₂` and `Encl` as in `E_nc_borel_and_bound`: `P(E_nc ∩ {Φ ∈ [r₀, r₀ + δ₀/8)}) = 0`. Uses:
`E_nc_borel_and_bound` (Borel up to a null set), `coalesce_of_shared_edge_rationals` (Case B), `caseA_lowered_ray_stable`, `phi_drop_of_lowering` (Case A and the drop), the lowering lemmas (the same
`ρ`, `g₁`), the good events `C_n^0` and the eligible edges, the measurability of `S_out` (base point `x₁`), `redraw_condExp_landing_gt`,
`AhlbergHoffman.A2.PartB.measure_eq_zero_of_resampling_count`. Proof: apply `measure_eq_zero_of_resampling_count`
(base point `x₁`, ray `g₁`) with `A = Ω_m ∩ E_nc ∩ {Φ ∈ [r₀, r₀ + δ₀/8)}` and `C n =
C_n^0 ∩ {d_{B₂}(x₁, u) > r₀ - δ₀/16 for all u ∈ g₁ ∖ K_n on A}` (probability `→ 1`: `d_{B₂}(x₁, ·)` increases to `Φ ≥
r₀` along `g₁`). For `ω ∈ A ∩ C n`, an eligible edge `e` and `ω'` with `d > δ₀`, either there is `s₀ ∈ Q ∩ J` with `e
∈ E(G_s(x₂; ω'))` for all `s` between `ρ` and `s₀` (Case B, `coalesce_of_shared_edge_rationals`: `ω' ∉ E_nc`), or there is a sequence `s_j ↓ ρ`
avoiding `e` (Case A): then `d_{B₂}^ω(x₁, q) > r₀ - δ₀/16 ≥ 3 δ₀/16` and `d > δ₀`, so `phi_drop_of_lowering` gives `Φ(ω') < (r₀ + δ₀/8)
- 3 δ₀/16 < r₀`. In both cases `ω' ∉ A`.
`measure_eq_zero_of_resampling_count` is applied with the threshold events `C' n := if N₀ < n then C n else ∅` and
`b = 2 L + 1`. -/
theorem measure_Enc_window_large_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex)
    (j : ℕ) (hj : 2 ≤ j) (Encl : Config → Slope → Prop)
    (hEncl : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))) :
    P {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
      (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈ Set.Ico (((j : ℝ) * δ₀ / 8 : ℝ) : EReal)
        (((j : ℝ) * δ₀ / 8 + δ₀ / 8 : ℝ) : EReal)} = 0 := by
  exact Wired.F649 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ x₁ x₂ w₀ P₂ j hj Encl hEncl

/-- The dyadic regimes `Φ ∈ [2^{-k-1}, 2^{-k})`, `k ∈ ℤ`,
`2^{-k} ≤ δ₀`. For `x₁, x₂, w₀`, a path `P₂` and `Encl` as in `E_nc_borel_and_bound`: `P(E_nc ∩ {Φ ∈ [2^{-k-1}, 2^{-k})}) = 0`. Uses:
the same results as `measure_Enc_window_large_eq_zero`. Proof: as `measure_Enc_window_large_eq_zero` with `A_k = Ω_m ∩ E_nc ∩ {Φ ∈ [2^{-k-1}, 2^{-k})}` and `C n = C_n^0 ∩ {d_{B₂}(x₁, u) >
(3/4) Φ for all u ∈ g₁ ∖ K_n on A_k}`. Since `Φ < 2^{-k} ≤ δ₀ < d`, `d_{B₂}^ω(x₁, q) ≤ Φ < d`, and `min(d,
d_{B₂}^ω(x₁, q)) = d_{B₂}^ω(x₁, q) > (3/4) Φ`; Case A gives `Φ(ω') < (1/4) Φ(ω) < 2^{-k-2} < 2^{-k-1}` (`phi_drop_of_lowering`), Case B
gives `ω' ∉ E_nc` (`coalesce_of_shared_edge_rationals`).
`measure_eq_zero_of_resampling_count` is applied with the threshold events `C' n := if N₀ < n then C n else ∅` and
`b = 2 L + 1`. -/
theorem measure_Enc_window_dyadic_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex)
    (k : ℤ) (hk : (2 : ℝ) ^ (-k) ≤ δ₀) (Encl : Config → Slope → Prop)
    (hEncl : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))) :
    P {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
      (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈ Set.Ico (((2 : ℝ) ^ (-k - 1) : ℝ) : EReal) (((2 : ℝ) ^ (-k) : ℝ) : EReal)} = 0 := by
  exact Wired.F650 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ x₁ x₂ w₀ P₂ k hk Encl hEncl

/-- The regime `Φ = 0` and `Ψ ∈ [j δ₀/2, (j+1) δ₀/2)`, `j ∈ ℤ`.
For `x₁, x₂, w₀`, a path `P₂` and `Encl` as in `E_nc_borel_and_bound`: `P(E_nc ∩ {Φ = 0, Ψ ∈ [j δ₀/2, (j+1) δ₀/2)}) = 0` for every
integer `j`. Uses: `E_nc_borel_and_bound`, `coalesce_of_shared_edge_rationals` (Case B), `caseA_lowered_ray_stable`, `psi_shift_of_lowering` (its right inequality), the lowering lemmas,
the good events `C_n^0`, the eligible edges, the measurability of `S_out`, `redraw_condExp_landing_gt`, `AhlbergHoffman.A2.PartB.measure_eq_zero_of_resampling_count`. Proof: apply
`measure_eq_zero_of_resampling_count` as in `measure_Enc_window_large_eq_zero` with `A_j = Ω_m ∩ E_nc ∩ {Φ = 0} ∩ {Ψ ∈ [j δ₀/2, (j+1) δ₀/2)}` and `C n = C_n^0`. On `Φ = 0`, `d_{B₂}^ω(x₁, q) =
0` (`q ∈ g₁`), so the right inequality of `psi_shift_of_lowering` gives `Ψ(ω') = B₂'(x₁, x₂) ≤ Ψ(ω) + 0 - d < (j+1) δ₀/2 - δ₀ < j δ₀/2`
in Case A (`d > δ₀`), and Case B gives `ω' ∉ E_nc` (`coalesce_of_shared_edge_rationals`); so `ω' ∉ A_j`. The windows in `j ∈ ℤ` cover all real values
of `Ψ`.
`measure_eq_zero_of_resampling_count` is applied with the threshold events `C' n := if N₀ < n then C n else ∅` and
`b = 2 L + 1`. -/
theorem measure_Enc_window_psi_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) (x₁ x₂ w₀ : Vertex) (P₂ : List Vertex)
    (j : ℤ) (Encl : Config → Slope → Prop)
    (hEncl : ∀ ω ρ, Encl ω ρ ↔ (IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
      P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
      P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
      2 * Ms < O.Bp ρ ω w₀ x₁ - O.Bm ρ ω w₀ x₁ ∧
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁))) :
    P {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
      (⨆ z ∈ Set.range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) = (0 : EReal) ∧
      B₂ x₁ x₂ ∈ Set.Ico ((j : ℝ) * δ₀ / 2) (((j : ℝ) + 1) * δ₀ / 2)} = 0 := by
  exact Wired.F651 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ x₁ x₂ w₀ P₂ j Encl hEncl

/-- Global coalescence under left anchoring
(the full event `Ω₄`). Almost surely, simultaneously for every `ρ ∈ D ∩ int(J)` that is anchored
on the left at every `x ∈ ℤ²`, the compatible geodesic graph `G_{ρ+}(·; ω)` is globally coalescent: any two rays
`G_{ρ+}(x₁)`, `G_{ρ+}(x₂)` coalesce. Uses: `measure_Enc_window_large_eq_zero`, `measure_Enc_window_dyadic_eq_zero`, `measure_Enc_window_psi_eq_zero` (the three regimes of `E_nc` are null),
`E_nc_borel_and_bound`, the characterization of `ρ*` by prefixes avoiding the cut rays (`ρ = ρ*(w₀, P₂; ω)` for `P₂ = G_{ρ-}(w₀)[0, m₂]`, `m₂` large),
the properties of anchored slopes (`ρ ∈ D_sm ∩ int(J)`),
`AhlbergHoffman.A2.PartD.endsLE_or_endsLT` (totality of the cut order), `oneSided_isCalibratedGraph` (`G_{ρ+}(x)` geodesic rays). Proof: take
the countable family of tuples `(x₁, x₂, w₀, P₂)` and remove the null events `E_nc(x₁, x₂, w₀, P₂)`: regimes `Φ ∈ [j
δ₀/8, (j+1) δ₀/8)` (`j ≥ 2`), dyadic `[2^{-k-1}, 2^{-k})` with `2^{-k} ≤ δ₀`, and `{Φ = 0}` with `Ψ ∈ [j δ₀/2, (j+1)
δ₀/2)`, `j ∈ ℤ`, cover `Φ ∈ [0, 2 T(x₁, x₂)] ⊂ [0, ∞)` (`E_nc_borel_and_bound`). If `ρ` is left-anchored at every `x` and `G_{ρ+}(x₂)`,
`G_{ρ+}(x₁)` did not coalesce, then (by totality) one of `end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, `end(G_{ρ+}(x₁)) ≺
end(G_{ρ+}(x₂))` holds, say the first (the other is the same with `x₁, x₂` exchanged); anchoring at `x₁` gives `w₀`
with `G_{ρ+}(w₀) ≠ G_{ρ-}(w₀)` and jump `> 2 M_*` at `(w₀, x₁)`, a prefix avoiding the cut rays gives `m₂` and `ρ*(w₀, P₂; ω) = ρ` for
`P₂ = G_{ρ-}(w₀)[0, m₂]`, and `ω ∈ E_nc(x₁, x₂, w₀, P₂)`, a removed event. Contradiction. -/
theorem globallyCoalescent_Gp_of_anchored (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, ρ ∈ slopeSet P → ρ ∈ J.int μ →
      (∀ x : Vertex, IsAnchoredLeft P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gp ρ ω) := by
  exact Wired.F652 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- Global coalescence under
right anchoring. Almost surely, simultaneously for every `ρ ∈ D ∩ int(J)` that is anchored on the right at every
`x ∈ ℤ²`, `G_{ρ-}(·; ω)` is globally coalescent. Uses: `globallyCoalescent_Gp_of_anchored` for the reflected one-sided data (right
anchoring is left anchoring of the reflection), `hP.symmetric`. Proof: `globallyCoalescent_Gp_of_anchored` holds for every chart data `(J, C, O)` with
`IsChart`, `IsCanon`, `IsOneSided`, in particular for the reflected data `(J', C', O')`. If `ρ` is anchored on
the right at every `x` in `ω`, then `Hρ` is anchored on the left at every `Hx` in `Hω`, so `G'_{Hρ+}(·; Hω) = H
G_{ρ-}(H ·; ω)` is globally coalescent, and `H` carries coalescence of rays to coalescence of rays. The almost sure
event is transported by `Hc` (`P`-invariant). The reduction is not a plain symmetry: the
reflected chart has a different cut ray, and `globallyCoalescent_Gp_of_anchored` does not depend on the cut ray of
the chart beyond (C1), (C2). -/
theorem globallyCoalescent_Gm_of_anchored (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, ρ ∈ slopeSet P → ρ ∈ J.int μ →
      (∀ x : Vertex, IsAnchoredRight P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gm ρ ω) := by
  exact Wired.F653 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- Global coalescence of `G_{ρ±}` under anchoring. Almost surely, simultaneously for every
`ρ ∈ D ∩ int(J)`: if `ρ` is anchored on the left at every `x ∈ ℤ²` then `G_{ρ+}(·; ω)` is globally coalescent, and if
`ρ` is anchored on the right at every `x ∈ ℤ²` then `G_{ρ-}(·; ω)` is globally coalescent. Uses: `globallyCoalescent_Gp_of_anchored`,
`globallyCoalescent_Gm_of_anchored`. Proof: intersect the two almost sure events. -/
theorem globallyCoalescent_of_anchored (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, ρ ∈ slopeSet P → ρ ∈ J.int μ →
      ((∀ x : Vertex, IsAnchoredLeft P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gp ρ ω)) ∧
      ((∀ x : Vertex, IsAnchoredRight P μ J O Ms ω x ρ) → GloballyCoalescent (O.Gm ρ ω)) := by
  exact Wired.F654 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- `𝐐₀`-almost every point of `𝒳_int^+` has its slope in
`𝒥_int^+`. For Palm data `(X, R, Q₀, Xint, Y)` satisfying their specifications: for `Q₀`-a.e. `z = (ω, ρ)`, if `z ∈
Xint` then `ρ ∈ 𝒥_int^+(ω)` (`jumpSetIntPlus`: `ρ ∈ 𝒥(ω)`, `(θ_z ω, ρ) ∈ 𝒳_int^+` for some `z`, `ρ` two-sided anchored
at every `x`, and `G_{ρ±}(·; ω)` globally coalescent). Uses: the two-sided anchoring at every `x` of `Q₀`-almost every point of `Xint`, `globallyCoalescent_of_anchored`
(global coalescence of `G_{ρ+}` and `G_{ρ-}`), anchored slopes lie in `𝒥(ω)`, `π_Ω # Q₀ ≪ P` (so `ω` is `Q₀`-almost surely
in their almost sure events), `latticeShift 0 ω = ω`. Proof: for `Q₀`-a.e. `z ∈ Xint`, `ω` lies in these full
events (`π_Ω # Q₀ ≪ P`) and `ρ` is two-sided anchored at every `x` (with `ρ ∈ D ∩ int(J)`), so
`globallyCoalescent_of_anchored` (left and right anchoring at every `x`) gives global coalescence of `G_{ρ+}` and `G_{ρ-}`, and the anchoring gives `ρ ∈
𝒥(ω)` (anchored, so `B_{ρ+} ≠ B_{ρ-}`); the witness for `(θ_z ω, ρ) ∈ 𝒳_int^+` is `z = 0` since `(ω, ρ) ∈ Xint`. -/
theorem ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (hXint : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y) :
    ∀ᵐ z ∂Q₀, z ∈ Xint → z.2 ∈ jumpSetIntPlus P μ J O Ms Xint z.1 := by
  exact Wired.F655 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY

/-- `𝒥_int^+` is a
`ℤ²`-covariant Borel family, up to a Borel version of `𝒳_int^+`. For Palm data `(X, R, Q₀, Xint, Y)` there
are a Borel set `Xb ⊆ Xint` with `𝐐₀(Xint ∖ Xb) = 0` and a shift-invariant Borel full event `Ω'` (`θ_z ω ∈ Ω' ↔ ω ∈
Ω'` for all `z`) such that the family equal to `𝒥_int^+(ω)` computed with `Xb` on `Ω'` and `∅` off it satisfies
`IsJumpSubfamily` (contained in `𝒥(ω)`, covariant for every `ω`, with Borel graph `{(ω, ρ) : ρ ∈ 𝒥'(ω)}`), and
`𝒥_int^+(ω)` computed with `Xb` equals `𝒥_int^+(ω)` computed with `Xint` for `P`-a.e. `ω`. Uses: `measure_palmIntPlus_diff_palmIntPlusRec`
(`Xint` is `𝐐₀`-null-measurable, so it has a Borel subset `Xb` of full `𝐐₀|_{Xint}`-measure), the Borel measurability of `𝒳_int^+` on
a full event, `π_Ω # Q₀ ≪ P`, the covariance of `O`, `jumpSetIntPlus_subset_jumpSet` (`𝒥_int^+(ω) ⊆ 𝒥(ω)`), `globallyCoalescent_of_anchored`, `measurable_oneSided_joint`
(joint Borel measurability of `G_{ρ±}`, `B_{ρ±}`), `measurableSet_accLeft_accRight` (`D_acc^±` Borel), `oneSided_isCalibratedGraph` (compatible graphs),
`AhlbergHoffman.A2.PartD.exists_invariant_measurableSet_of_ae` (an almost sure property holds on an invariant Borel
full event), the defining identity of `IsPalmMeasure`. Proof: `Xb` exists since `Xint` is `𝐐₀`-null-measurable
(`NullMeasurableSet.exists_measurable_subset_ae_eq`). Let `Ω'` be an invariant Borel full event on which `O` is
covariant (in every translate), `measurable_oneSided_joint` holds in every translate and the clauses used below hold. Then `ρ ∈
𝒥_int^+(ω)` iff `ρ ∈ 𝒥_int^+(θ_z ω)`: the clause "`∃ z', (θ_{z'} ω, ρ) ∈ Xb`" is shift invariant (replace `z'` by `z'
+ z`), anchoring at every `x` is invariant (`B_{ρ±}^ω(w₀, x)` is the cocycle at translated points), and so are `ρ ∈
𝒥(ω)` and global coalescence (a property of tails). Borel: the clauses are countable unions and intersections over
`z', x, w₀ ∈ ℤ²` of Borel conditions: `(θ_{z'} ω, ρ) ∈ Xb` (Borel), `O.Gp ρ ω w₀ ≠ O.Gm ρ ω w₀` and `2 M_* <` jump
(`measurable_oneSided_joint`), `ρ ∈ 𝒥(ω)` (`B_{ρ+} ≠ B_{ρ-}`: a countable union over pairs of vertices), and `Coalesce (G_{ρ±}(x))
(G_{ρ±}(y))` (a countable union over tails of Borel coordinate events). Containment in `𝒥(ω)` is
`jumpSetIntPlus_subset_jumpSet`. The two families agree almost surely: let `N ⊇ Xint ∖ Xb` be a Borel `𝐐₀`-null set;
by `hQ₀`, `0 = 𝐐₀(N) = 𝔼[∑_{ρ ∈ Sbi^heavy(0; ω)} 1_N(ω, ρ) 1_{A_{H₀}(0)}(ω)]`, so for `P`-a.e. `ω` no `ρ` has `(ω, ρ)
∈ N`; applying this to the countably many translates `θ_{z'} ω` (`P` is shift invariant) gives, for `P`-a.e. `ω`,
`(θ_{z'} ω, ρ) ∈ Xint ⟺ (θ_{z'} ω, ρ) ∈ Xb` for all `z', ρ`, hence equal families (the other clauses of
`jumpSetIntPlus` do not involve `Xint`). -/
theorem exists_isJumpSubfamily_jumpSetIntPlus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (hXint : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y) :
    ∃ (Xb : Set (Config × Slope)) (Ω' : Set Config), MeasurableSet Xb ∧ Xb ⊆ Xint ∧ Q₀ (Xint \ Xb) = 0 ∧
      MeasurableSet Ω' ∧ P Ω' = 1 ∧ (∀ (z : Vertex) (ω : Config), latticeShift z ω ∈ Ω' ↔ ω ∈ Ω') ∧
      IsJumpSubfamily P μ J O
        (fun ω => {ρ | ω ∈ Ω' ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}) ∧
      ∀ᵐ ω ∂P, jumpSetIntPlus P μ J O Ms Xb ω = jumpSetIntPlus P μ J O Ms Xint ω := by
  exact Wired.F656 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY

/-- `P(𝒥_int^+(ω) ≠ ∅) = 1`. For Palm data `(X, R, Q₀,
Xint, Y)` as in `ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec` and `Q₀(𝒳_int^+) > 0` (here `0 < Q₀ (palmIntPlus …)`, as stated in
`exists_data_palmIntPlus_pos_of_palmIntMinus_pos`), almost surely `𝒥_int^+(ω)` is nonempty. Uses: `ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec` (`Q₀`-a.e. `(ω, ρ) ∈ 𝒳_int^+` has `ρ ∈
𝒥_int^+(ω)`), `exists_isJumpSubfamily_jumpSetIntPlus` (a Borel version `Xb`; `𝒥_int^+` is covariant with Borel graph, so `{𝒥_int^+ ≠ ∅}` is the
projection of a Borel set and shift invariant up to a null set), `measure_palmIntPlus_diff_palmIntPlusRec` (`Q₀(palmIntPlus ∖ Xint) = 0`, `Xint`
null-measurable), `π_Ω # Q₀ ≪ P`, `AhlbergHoffman.nullMeasurableSet_image_fst` (projections of Borel sets are
universally measurable), `AhlbergHoffman.A2.PartD.measure_eq_zero_or_one_of_nullMeasurableSet` (full-group
ergodicity). Proof: take `Xb`, `Ω'` of `exists_isJumpSubfamily_jumpSetIntPlus` and `N = {ω : 𝒥_int^+(ω; Xb) ≠ ∅}`. `N ∩ Ω'` is the projection of the Borel
graph `{(ω, ρ) : ω ∈ Ω', ρ ∈ 𝒥_int^+(ω; Xb)}`, so `N` is null measurable (`nullMeasurableSet_image_fst`, `Ω'ᶜ` null)
and `latticeShift z ⁻¹' N = N` up to a null set (invariance of `Ω'` and covariance), so `P N ∈ {0, 1}`
(`measure_eq_zero_or_one_of_nullMeasurableSet`). If `P N = 0` then `Q₀(π_Ω⁻¹ N') = 0` for a Borel null `N' ⊇ N` (`π_Ω
# Q₀ ≪ P`), but by `ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec` (with `Xb`, `Q₀(Xint ∖ Xb) = 0`) `Q₀`-almost every point of `Xb` lies in `π_Ω⁻¹ N`, so
`Q₀(Xb) = 0`, whereas `Q₀(Xb) = Q₀(Xint) ≥ Q₀(palmIntPlus) > 0` (`measure_palmIntPlus_diff_palmIntPlusRec`: `Q₀(palmIntPlus ∖ Xint) = 0`), a contradiction.
Hence `P N = 1`, and `𝒥_int^+(ω; Xb) ⊆ 𝒥_int^+(ω; Xint)` (monotone in the Palm set) gives the statement for `Xint`. -/
theorem ae_jumpSetIntPlus_nonempty (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (hXint : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y)
    (hpos : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)) :
    ∀ᵐ ω ∂P, (jumpSetIntPlus P μ J O Ms Xint ω).Nonempty := by
  exact Wired.F657 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY hpos

/-- Positivity of the observable on the saturation
`𝒳̂_int^+`. For Palm data as in `ae_jumpSetIntPlus_nonempty` (`0 < Q₀ (palmIntPlus …)`), with `𝒳̂_int^+ = {(ω, ρ) ∈ 𝒳 : ρ ∈ 𝒥_int^+(ω)}` and
`x₁(ω, ρ) = X ω ρ 1`: `0 < ∫⁻_{𝒳̂_int^+} (B_{ρ+}(0, x₁(ω, ρ)) - B_{ρ-}(0, x₁(ω, ρ)))⁺ d𝐐₀`, that is, the nonnegative
observable does not vanish `𝐐₀`-almost everywhere on `𝒳̂_int^+` (the integral over a possibly non-measurable set is
the one of `Q₀.restrict`). Uses: `ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec` (`Xint ⊆ 𝒳̂_int^+` up to a `𝐐₀`-null set, so `𝐐₀(𝒳̂_int^+) > 0`),
`exists_isJumpSubfamily_jumpSetIntPlus` (a Borel version of `𝒳̂_int^+` is `T`-invariant), `ae_tendsto_jumps_atTop` (`B_{ρ+}(0, y_m) - B_{ρ-}(0,
y_m) → +∞`), the invariance of `𝐐₀` under `T`, `measure_palmIntPlus_diff_palmIntPlusRec`, `oneSided_isCalibratedGraph` (additivity), `ae_jumpLowerDefect` (nonnegativity of the
observable). Proof: let `φ₁ = B_{ρ+}(0, x₁) - B_{ρ-}(0, x₁) ≥ 0` (`ae_jumpLowerDefect`). Suppose `∫⁻_{𝒳̂} φ₁ = 0`, i.e. `φ₁ = 0`
`𝐐₀`-a.e. on `𝒳̂_int^+`. By `T`-invariance of `𝒳̂_int^+` (covariance, `exists_isJumpSubfamily_jumpSetIntPlus`) and of `𝐐₀`, `φ₁ ∘ T^j = 0`
`𝐐₀`-a.e. on `𝒳̂_int^+` for all `j ≥ 0`, so for `𝐐₀`-a.e. `(ω, ρ) ∈ Xint ∩ 𝒳̂_int^+` (`𝐐₀(Xint ∖ 𝒳̂_int^+) = 0`,
`ae_mem_jumpSetIntPlus_of_mem_palmIntPlusRec`), `B_{ρ+}(0, y_m) - B_{ρ-}(0, y_m) = ∑_{j < k_m} φ₁ ∘ T^j = 0` for all `m` (`y_m = x_{k_m}`, additivity of the
cocycles along the sites `x_k ∈ S(ρ; ω)`), contradicting the divergence to `+∞` in `ae_tendsto_jumps_atTop`, since `𝐐₀(Xint) ≥
𝐐₀(palmIntPlus) > 0` (`measure_palmIntPlus_diff_palmIntPlusRec`). -/
theorem lintegral_jump_observable_pos (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (hXint : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y)
    (hpos : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)) :
    0 < ∫⁻ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧
        z.2 ∈ jumpSetIntPlus P μ J O Ms Xint z.1},
      ENNReal.ofReal (O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)) ∂Q₀ := by
  exact Wired.F658 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY hpos

/-- Nonemptiness and positive flux of `𝒥_int^+`. For Palm data `(X, R, Q₀, Xint, Y)` as
in `ae_jumpSetIntPlus_nonempty` (`0 < Q₀(𝒳_int^+)`): almost surely `𝒥_int^+(ω) ≠ ∅`, and `ω ↦ ∑_{ρ ∈ 𝒥_int^+(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0,
e₁))` is `P`-integrable with `𝔼[∑_{ρ ∈ 𝒥_int^+(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁))] > 0`.
Uses: `ae_jumpSetIntPlus_nonempty` (nonemptiness), `lintegral_jump_observable_pos` (`∫⁻_{𝒳̂} φ₁ d𝐐₀ > 0`), `exists_isJumpSubfamily_jumpSetIntPlus` (`𝒥' = 𝒥_int^+(·; Xb)` on `Ω'` is a
`ℤ²`-covariant Borel subfamily of `𝒥`, equal to `𝒥_int^+(·; Xint)` almost surely), `flux_lower_bound`
(for every `𝒥'` with `IsJumpSubfamily P μ J O 𝒥'`, `φ₁` is `Q₀`-integrable on `{(ω, ρ) ∈ 𝒳 : ρ ∈ 𝒥'(ω)}`, with
`ℓ⁻¹ ∫ φ₁ d𝐐₀ ≤ 𝔼[∑_{ρ ∈ 𝒥'(ω)} (B_{ρ+}(0, e₁) - B_{ρ-}(0, e₁))]`, `ℓ = ell H₀`),
`AhlbergHoffman.A2.PartF.summable_jumps_integrable_flux` (the sum is integrable). Proof: apply `flux_lower_bound` and
`summable_jumps_integrable_flux` to the family `𝒥'` of `exists_isJumpSubfamily_jumpSetIntPlus`; it agrees with `𝒥_int^+(ω; Xint)` for `P`-a.e. `ω`
(`exists_isJumpSubfamily_jumpSetIntPlus`), so the two sums are almost surely equal, and `ξ(ω) = ∑_{ρ ∈ 𝒥_int^+(ω; Xint)} (B_{ρ+} - B_{ρ-})(0, e₁)` is
integrable with `𝔼[ξ] ≥ ℓ⁻¹ ∫_{𝒳̂} φ₁ d𝐐₀` where the integral is over `{(ω, ρ) ∈ 𝒳 : ρ ∈ 𝒥'(ω)}`, which agrees
`𝐐₀`-almost everywhere with `𝒳̂_int^+` (`exists_isJumpSubfamily_jumpSetIntPlus` and `π_Ω # Q₀ ≪ P`); this integral is positive by `lintegral_jump_observable_pos` (`ℓ ≥ 1`,
and `φ₁ ≥ 0`: a positive lintegral of a nonnegative integrable function is a positive integral). Nonemptiness is `ae_jumpSetIntPlus_nonempty`.
-/
theorem jumpSetIntPlus_nonempty_and_flux_pos (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Xint : Set (Config × Slope)) (hXint : Xint = palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R)
    {Y : Config → Slope → ℤ → Vertex} (hY : IsIntSiteData μ C J t₀ (H₀ : ℝ) Xint Y)
    (hpos : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)) :
    (∀ᵐ ω ∂P, (jumpSetIntPlus P μ J O Ms Xint ω).Nonempty) ∧
      Integrable (fun ω => ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xint ω),
        (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0))) P ∧
      0 < ∫ ω, ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xint ω),
        (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0)) ∂P := by
  exact Wired.F659 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY hpos

end AhlbergHoffman.A2.PartF
