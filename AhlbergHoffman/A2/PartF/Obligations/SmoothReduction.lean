/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.IsBigeodesic
import AhlbergHoffman.A2.PartF.Wired

/-!
# The exceptional slopes and the smooth-slope reduction

**Conventions.** `D = slopeSet P`, `Q` is a slope net (`IsSlopeNet`), `D_flat`, `D_corner`,
`D_bad`, `D_sm` are `flatSlopes`, `cornerSlopes`, `badSlopes`, `smoothSlopes` of `PartF/Core/Slopes.lean`, `D_sm = D \ D_bad`. The
slope `ρ(g)` of a ray is the relation `BusemannLinearTo ω g ρ` (unique by `AhlbergHoffman.A2.all_rays_busemann_linear`); the forward and backward arms of a bigeodesic `q`
(simple, `Function.Injective q`, `IsBigeodesic ω q`) are `q⁺ = fun n : ℕ => q n` and `q⁻ = fun n : ℕ => q (-n)`; `Dir(g) = dir g`;
`u_ρ` is the unique point of `contactArc μ ρ = S_ρ` for `ρ ∈ D_sm` (`IsSmoothDir`). The event `Ω₁` does not appear: the statements
read `∀ᵐ ω ∂P`. The countability statement `countable_badSlopes` uses `subsingleton_slopeSet_inter_supportInterior` (in `OneCornerPocket.lean`) as an input.

The construction of `Ω₁` by countably many almost sure events is the quantifier `∀ᵐ ω ∂P` of
`ae_slope_mem_smoothSlopes_of_bigeodesic`, `ae_opposite_slope_of_bigeodesic` and `ae_bigeodesic_smooth_reduction`. One clause of
`Ω₁` is not needed: it would be used with `r = -ρ_ℓ ∈ Q`, where `ae_busemann_neg_lt_passageTime` uses (C1) instead. The reversal
symmetry is part of `ae_slope_mem_smoothSlopes_of_bigeodesic`, which treats both arms.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux OneCorner

/-- **The exceptional slope sets are countable.** Under A2, with a slope net `Q`:
for every corner `p`, `D ∩ I_p` is finite with at most three elements (the endpoints `a, b` of `I_p` and at most one interior
slope); `D_flat`, `D_corner` and hence `D_bad = D_flat ∪ D_corner ∪ Q` are countable. Uses: `subsingleton_slopeSet_inter_supportInterior`
(`|D ∩ int(I_p)| ≤ 1`), `AhlbergHoffman.Convex.countable_setOf_nontrivial_contactArc` (`∂B` has countably many flat faces),
`AhlbergHoffman.A2.slopeSet_supports_and_gaps` (`D` contains both endpoints of `I_p`), `AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric`
(`D ⊆ 𝒮`), `hQ` (`Q` countable). Proof: `D_flat = {ρ ∈ D : |S_ρ| > 1}` lies in the set of supporting functionals with a
nondegenerate contact arc, which is countable (`countable_setOf_nontrivial_contactArc`, planar convex geometry); `∂B` has at most
countably many corners, since the relative interiors of the normal arcs `I_p` of distinct corners are pairwise disjoint and
nondegenerate (an interior functional of `I_p` has the single contact direction `u_p`, so determines `p`); `D ∩ I_p ⊆ {a, b} ∪ (D ∩ int I_p)`
has at most three elements (the extreme points of `I_p` are its two endpoints, `a, b ∈ D` by `slopeSet_supports_and_gaps`, and
`subsingleton_slopeSet_inter_supportInterior`), so `D_corner` is a countable
union of finite sets; `Q` is countable by `IsSlopeNet`. -/
theorem countable_badSlopes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q) :
    (∀ p : Plane, IsCorner μ p →
        (slopeSet P ∩ supportSet μ p).Finite ∧ (slopeSet P ∩ supportSet μ p).ncard ≤ 3) ∧
      (flatSlopes μ (slopeSet P)).Countable ∧ (cornerSlopes μ (slopeSet P)).Countable ∧
        (badSlopes μ (slopeSet P) Q).Countable := by
  exact Wired.F134 P hP hμ hQ

/-- **Smooth slopes.** Under A2, for every `ρ ∈ D_sm = D \ D_bad` the contact set
`S_ρ = {u_ρ}` is a singleton, and `p_ρ := u_ρ/μ(u_ρ) ∈ ∂B` is a differentiability point of `∂B` with `I_{p_ρ} = {ρ}`. Uses:
`AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric` (`D ⊆ 𝒮`: `ρ` is supporting), `AhlbergHoffman.A2.PartC.Barrier.mem_contactArc_iff_mem_supportSet`,
the definitions of `D_flat` and `D_corner`. Proof: `ρ ∈ D ⊆ 𝒮` is supporting at some `p'` with `μ(p') = 1`, `ρ(p') = 1`, so
`p'/|p'| ∈ S_ρ` and `S_ρ ≠ ∅`; `ρ ∉ D_flat` means `S_ρ` is not nontrivial, so `S_ρ = {u_ρ}`; `p_ρ = u_ρ/μ(u_ρ)` has `μ(p_ρ) = 1` and
`ρ(p_ρ) = ρ(u_ρ)/μ(u_ρ) = 1` (`u_ρ ∈ S_ρ`), so `ρ ∈ I_{p_ρ}`; if `I_{p_ρ}` had a second element, `I_{p_ρ}` would be nontrivial, `p_ρ` a corner, and
`ρ ∈ D ∩ I_{p_ρ} ⊆ D_corner`, contradicting `ρ ∉ D_corner`; hence `I_{p_ρ} = {ρ}`, which is the differentiability of `∂B` at `p_ρ`
(`IsDiffPoint`). -/
theorem exists_diffPoint_of_mem_smoothSlopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} {ρ : Slope}
    (hρ : ρ ∈ smoothSlopes μ (slopeSet P) Q) :
    ∃ u : Plane, IsSmoothDir μ ρ u ∧ IsDiffPoint μ ((μ.1 u)⁻¹ • u) ∧
      supportSet μ ((μ.1 u)⁻¹ • u) = {ρ} := by
  exact Wired.F135 P hP hμ hρ

/-- **The slopes of the two arms of a bigeodesic are smooth.** Under A2, with a slope net `Q`:
almost surely, for every injective bigeodesic `q` and every slope `ρ` to which the forward arm `q⁺` is Busemann-linear,
`ρ = ρ(q⁺) ∈ D_sm`; and the same for the backward arm `q⁻` (reversal `q ↦ (q_{-j})`). Uses: `countable_badSlopes`, `exists_diffPoint_of_mem_smoothSlopes`,
`AhlbergHoffman.A2.all_rays_busemann_linear` (`ρ(g) ∈ D` for every ray, and the slope is unique),
`AhlbergHoffman.A2.fixed_slope_uniqueness` (a ray linear to a fixed `r ∈ S` of a countable `S` equals `G_r(x)`),
`AhlbergHoffman.A2.PartA.ae_finite_ancestors`, `AhlbergHoffman.A2.PartA.no_bigeodesic_of_coalesce`,
`AhlbergHoffman.R418.Sector.isBigeodesic_neg`, `AhlbergHoffman.Bigeo.lowerArm_mem_rays`. Proof: the forward arm `q⁺` of a bigeodesic
and the reversed arm are geodesic rays (the reversed bigeodesic is a bigeodesic, `isBigeodesic_neg`), so by `all_rays_busemann_linear` the slope `ρ` of the
arm lies in `D`. If `ρ ∈ D_bad` (a countable subset of `D` by `countable_badSlopes`, `Q ⊆ D` by `IsSlopeNet`), choose canonical families `G_r` for `r ∈ D_bad`
(definition of `slopeSet`); on the countable intersection of the events of `fixed_slope_uniqueness` and `ae_finite_ancestors` (the finite
ancestor sets of `G_r`, `r ∈ D_bad`) the arm equals `G_ρ(q_0)`, which coalesces with `G_ρ(q_0)`, and `no_bigeodesic_of_coalesce` (a
bigeodesic whose forward arm coalesces with a coalescing family with finite ancestor sets does not exist) gives a contradiction; the reversed
arm is treated by applying this to the reversed bigeodesic. Hence `ρ ∈ D \ D_bad = D_sm`. -/
theorem ae_slope_mem_smoothSlopes_of_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) :
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      (∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρ → ρ ∈ smoothSlopes μ (slopeSet P) Q) ∧
        ∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρ →
          ρ ∈ smoothSlopes μ (slopeSet P) Q := by
  exact Wired.F136 P hP hμ hQ

/-- **Opposite slopes and directions.** Under A2: almost surely, for every
injective bigeodesic `q` and slopes `ρ₊ = ρ(q⁺)`, `ρ₋ = ρ(q⁻)` of its two arms with `ρ₊, ρ₋ ∈ D_sm`: `ρ₋ = -ρ₊` and
`Dir(q^±) = {±u_{ρ₊}}`, that is `dir q⁺ = {u}` and `dir q⁻ = {-u}` for the point `u` with `S_{ρ₊} = {u}`. Uses: `exists_diffPoint_of_mem_smoothSlopes`,
`AhlbergHoffman.A2.all_rays_busemann_linear` (`Dir(q^±) ⊆ S_{ρ±}` and the uniform linearity),
`hμ` (`T(x, x + z) = μ(z) + o(|z|)` for all `x` simultaneously, by translation invariance of `P`),
`AhlbergHoffman.A2.ae_isMetricConfig`, `AhlbergHoffman.R418.Sector.dir_nonempty`;
alternative route (shorter, deterministic, A1-free): `AhlbergHoffman.Bigeo.Part1.label_neg_and_basepoint` (`ρ₋ = -ρ₊` for the two arms of
any bigeodesic). Proof: for `r, s ≥ 0`, `T(q_{-r}, q_s) = T(q_{-r}, x) + T(x, q_s)` with `x = q_0` (a segment of a bigeodesic is a
geodesic), so `B_{q⁺}(q_{-r}, x) = T(q_{-r}, x)`; by the uniform linearity of `B_{q⁺}` and `hμ`,
`-ρ₊(q_{-r} - x) + o(|q_{-r} - x|) = μ(q_{-r} - x) + o(|q_{-r} - x|)`; dividing by `|q_{-r} - x|` along a sequence with
`(q_{-r} - x)/|q_{-r} - x| → v ∈ Dir(q⁻) = S_{ρ₋}` (nonempty: `q⁻` is injective, `dir_nonempty`; and `Dir(q⁻) ⊆ S_{ρ₋} = {u_{ρ₋}}` since
`ρ₋ ∈ D_sm`, `exists_diffPoint_of_mem_smoothSlopes`) gives `(-ρ₊)(v) = μ(v)`, so `-ρ₊` is supporting (`μ` is `D₄`-symmetric, `(-ρ₊)(x) = ρ₊(-x) ≤ μ(x)`) at `v/μ(v) = p_{ρ₋}`, i.e.
`-ρ₊ ∈ I_{p_{ρ₋}} = {ρ₋}` (`exists_diffPoint_of_mem_smoothSlopes` for `ρ₋`), forcing `ρ₋ = -ρ₊`. Then `Dir(q⁻) = {u_{ρ₋}}` and `S_{-ρ₊} = -S_{ρ₊}` (symmetry of `μ`) give
`Dir(q⁻) = {-u}` with `u = u_{ρ₊}`, while `Dir(q⁺) ⊆ S_{ρ₊} = {u}` is nonempty. -/
theorem ae_opposite_slope_of_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} :
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      ∀ ρp ρm : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρp →
        BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρm →
        ρp ∈ smoothSlopes μ (slopeSet P) Q → ρm ∈ smoothSlopes μ (slopeSet P) Q →
          ρm = -ρp ∧ ∃ u : Plane, IsSmoothDir μ ρp u ∧ dir (fun n : ℕ => q n) = {u} ∧
            dir (fun n : ℕ => q (-(n : ℤ))) = {-u} := by
  exact Wired.F137 P hP hμ

/-- **The smooth-slope opposite-end reduction.** Under A2, with a
slope net `Q`: almost surely, for every injective bigeodesic `q` and every slope `ρ` to which the forward arm `q⁺` is Busemann-linear (the
slope `ρ(q⁺)`): `ρ ∈ D_sm`, the backward arm is Busemann-linear to `-ρ` and to no other slope (so `ρ(q⁻) = -ρ(q⁺)`) and `-ρ ∈ D_sm`, and
`Dir(q^±) = {±u_ρ}`, i.e. `dir q⁺ = {u}` and `dir q⁻ = {-u}` where `S_ρ = {u}` and `S_{-ρ} = {-u}` (`IsSmoothDir`). This is the form used later
(the existence of the slope `ρ(q^±)` is `all_rays_busemann_linear`). Uses: `ae_slope_mem_smoothSlopes_of_bigeodesic`, `ae_opposite_slope_of_bigeodesic`,
`AhlbergHoffman.A2.all_rays_busemann_linear`
(both arms have slopes), `AhlbergHoffman.R418.Sector.isBigeodesic_neg`, `AhlbergHoffman.Bigeo.lowerArm_mem_rays`. Proof: on the intersection of
the events of `ae_slope_mem_smoothSlopes_of_bigeodesic`, `ae_opposite_slope_of_bigeodesic` and `all_rays_busemann_linear`, fix an injective bigeodesic `q` and `ρ` with `q⁺` linear to `ρ`; by `all_rays_busemann_linear` the reversed arm `q⁻`
has a slope `ρ₋ ∈ D`; `ae_slope_mem_smoothSlopes_of_bigeodesic` gives `ρ, ρ₋ ∈ D_sm`, and `ae_opposite_slope_of_bigeodesic` gives `ρ₋ = -ρ`, `dir q⁺ = {u}`, `dir q⁻ = {-u}` with `S_ρ = {u}`; the linearity of `q⁻`
to `-ρ` is that to `ρ₋`, any slope `ρ'` of `q⁻` is `ρ₋` by uniqueness of the slope (a Busemann function linear to `ρ₋` and `ρ'` forces `ρ₋ = ρ'`), and
`S_{-ρ} = -S_ρ = {-u}` by the symmetry of `μ` (`IsShapeNorm P μ` determines `μ` as the time constant, which is `D₄`-symmetric). -/
theorem ae_bigeodesic_smooth_reduction (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) :
    ∀ᵐ ω ∂P, ∀ q : ℤ → Vertex, Function.Injective q → IsBigeodesic ω q →
      ∀ ρ : Slope, BusemannLinearTo ω (fun n : ℕ => q n) ρ →
        ρ ∈ smoothSlopes μ (slopeSet P) Q ∧
          (BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) (-ρ) ∧
            ∀ ρ' : Slope, BusemannLinearTo ω (fun n : ℕ => q (-(n : ℤ))) ρ' → ρ' = -ρ) ∧
          -ρ ∈ smoothSlopes μ (slopeSet P) Q ∧
          ∃ u : Plane, IsSmoothDir μ ρ u ∧ IsSmoothDir μ (-ρ) (-u) ∧ dir (fun n : ℕ => q n) = {u} ∧
            dir (fun n : ℕ => q (-(n : ℤ))) = {-u} := by
  exact Wired.F138 P hP hμ hQ

end AhlbergHoffman.A2.PartF
