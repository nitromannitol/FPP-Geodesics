/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.Statements.AssumptionA2
import AhlbergHoffman.A2.PartF.Wired

/-!
# Borel measurability and the graphs `𝒢_{ρ,u}`

This module proves the joint Borel measurability of `t^±`, `b_{ρ,u}(0, z)`, `D_±` and their
covariance, constructs the Borel `(θ_z, r_{ρ,z})`-covariant compatible out-degree-1 geodesic graphs `𝒢_{ρ,u}` with `b_{ρ,u}`-tight rays in `𝓘_ρ`, and proves the joint Borel measurability of all objects of the variation parametrization (`VarParam.lean`).

Conventions: those of `VarParam.lean`. **Measurability statements.** The specifications `IsCanon`, `IsOneSided`, `IsMarkedVarParam`, `IsMarkedGraph` constrain their data only almost surely (and `IsMarkedVarParam`, `IsMarkedGraph`
only for `ρ ∈ 𝒥_int^+(ω)`), so joint measurability on all of `Config × Slope × ℝ` can fail for junk data on a null set. Every measurability statement therefore reads: there is a Borel set `E ⊆ Config` of full measure (`MeasurableSet E`, `P Eᶜ = 0`)
such that the map is measurable on the subtype of `E × (slopes of 𝒥_int^+) × (times)` (for functions with values in a measurable space the subtype carries the induced σ-algebra, as in `measurable_oneSided_joint`), the domain itself being measurable. The domain
`𝒰_E = {(ω, ρ) : ω ∈ E, ρ ∈ 𝒥_int^+(ω)}` (the set `{p | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1}`) is the Borel domain `𝒰`; its measurability depends on the Palm set: the statements take
`hXm : MeasurableSet Xint`, exactly the premise under which `𝒰_E` is a countable union and intersection of Borel conditions (`∃ z, (θ_z ω, ρ) ∈ Xint`, anchoring, `B_{ρ+} ≠ B_{ρ-}`, coalescence). For `Xint = palmIntPlusRec …`
(which need not be Borel) one applies these statements to the Borel version `Xb ⊆ Xint` (`exists_isJumpSubfamily_jumpSetIntPlus`: `Q₀(Xint ∖ Xb) = 0` and `𝒥_int^+` computed with `Xb` equals `𝒥_int^+` computed with `Xint` almost surely); the specifications `IsMarkedVarParam`, `IsMarkedGraph` for `Xint` and `Xb` agree
almost surely. The marked objects are the data `D : MarkedVarData` with `hD : IsMarkedVarParam P μ C J O Ms Xint D` and `G : MarkedArrows` with `hG : IsMarkedGraph P μ C J O Ms Xint D G` (`Variation.lean`); the existence of `D` is `exists_isMarkedVarParam` (`VarParam.lean`) and of `G` is `exists_isMarkedGraph`.
`t^-` and `t^+` are written `sSup (K_ρ ∩ [0, t])` and `sInf (K_ρ ∩ [t, 𝔏_ρ])` (the bodies of `tMinus`, `tPlus`, without the domain proof; `𝔏_ρ = (varLength C J O ω ρ).toReal`, equal to `D.L ω ρ` by `marked_length_eq_toReal_varLength`).

Remarks. (1) The measurability proofs use that `𝒰` is Borel, that is, that `𝒥_int^+` is Borel; `exists_borel_domain_jumpSetIntPlus` proves it (with the Borel premise on `𝒳_int^+`, see above: without it
it is false for an arbitrary set `Xint`). (2) The Borel property of `A_{y,P}` follows from the compact-section theorem of Arsenin–Kunugui (Kechris, Theorem 28.8); the repository has no such theorem, so the proofs use the level-by-level compact selection
(`AhlbergHoffman.A2.PartD.exists_measurable_selection_of_closed`). (3) The compatibility of `𝒢_{ρ,u}` follows from out-degree `1` (`markedRay_add`), and the consistency at `u = 0, 𝔏_ρ` with the first-neighbour rule is not
needed (the specification `IsMarkedGraph` fixes `𝒢_{ρ,0}`, `𝒢_{ρ,𝔏_ρ}` by `left_end`, `right_end`); `marked_graph_covariant_tight` states that the trajectories are `b_{ρ,u}`-tight geodesic rays in `𝓘_ρ(x)` for all `u ∈ K_ρ`, including the endpoints.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The domain `𝒰` is Borel**. Assume `Xint` is a Borel set. Then there is a Borel set `E ⊆ Config` of full measure such that
`{(ω, ρ) : ω ∈ E, ρ ∈ 𝒥_int^+(ω)}` is a Borel subset of `Config × Slope`. Uses: `measurable_oneSided_joint` (`(ω, ρ) ↦ G_{ρ±}(x; ω)`, `B_{ρ±}^ω(x, y)` jointly measurable on `E₁ × (D ∩ int J)`), `measurableSet_accLeft_accRight` (`D_acc^±` Borel), `AhlbergHoffman.A2.PartA.isCompact_slopeSet`
(`D` closed), the Borel measurability of `int(J)`, `hXm`. Proof: take for `E` a Borel full set on which `measurable_oneSided_joint` holds. On `E`, `ρ ∈ 𝒥_int^+(ω)` is the conjunction of: `ρ ∈ D ∩ int(J)` (Borel in `ρ`); `B_{ρ+} ≠ B_{ρ-}` (a countable union over pairs of vertices `(x, y)` of the measurable events
`B_{ρ+}(x, y) ≠ B_{ρ-}(x, y)`); `∃ z, (θ_z ω, ρ) ∈ Xint` (a countable union over `z ∈ ℤ²` of preimages of the Borel set `Xint` under the measurable maps `(ω, ρ) ↦ (θ_z ω, ρ)`); two-sided anchoring at every `x` (a countable intersection over `x` of countable unions over `w₀` of events
`G_{ρ+}(w₀) ≠ G_{ρ-}(w₀) ∧ 2 M_* < (B_{ρ+} - B_{ρ-})(w₀, x)` and the mirror ones, measurable by `measurable_oneSided_joint`); and `Coalesce (G_{ρ±}(x)) (G_{ρ±}(y))` for all `x, y` (a countable union over pairs of indices of countable intersections of coordinate events `G_{ρ±}(x)_{i+k} = G_{ρ±}(y)_{j+k}`,
measurable by `measurable_oneSided_joint`). -/
theorem exists_borel_domain_jumpSetIntPlus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} := by
  exact Wired.F735 P hP hμ hQ hC hJ hO Ms Xint hXm

/-- **The sets `A_{y,P}` are Borel** (step (A) of `exists_borel_enumeration_varFamily`). Assume `Xint` is a Borel set. Then there is a Borel set `E` of full measure with `𝒰_E` Borel such that for every vertex `y` and every finite path `P₁` (the list of its vertices after the root) the set
`A_{y,P₁} = {(ω, ρ) ∈ 𝒰_E : P₁ ≠ G_{r⋆}(y; ω)[0, |P₁|], Cyl_y(P₁; ω) ∩ [G_{ρ+}(y; ω), G_{ρ-}(y; ω)] ≠ ∅}` is a Borel subset of `Config × Slope`. Uses: `exists_borel_domain_jumpSetIntPlus` (`𝒰_E` Borel), `measurable_oneSided_joint` (`(ω, ρ) ↦ G_{ρ±}(y; ω)` jointly measurable), the Borel nonemptiness of cylinders, the compact sections and the Borel graph of `Qbi`; the cylinders by `PartD.measurableSet_cyl_nonempty` and `PartD.isClosed_rootedInterval`,
`r⋆ ∈ Q ⊆ D` (so `G_{r⋆}(y; ω)` is measurable), `AhlbergHoffman.A2.PartD.measurableSet_cyl_nonempty`, `AhlbergHoffman.A2.PartD.measurableSet_endsLE`, `AhlbergHoffman.A2.PartD.isClosed_rootedInterval`, `AhlbergHoffman.A2.PartD.exists_measurable_selection_of_closed` (compact-section selection, replacing Arsenin–Kunugui). Proof: take for `E` a Borel full set on which `exists_borel_domain_jumpSetIntPlus` and `measurable_oneSided_joint` hold and `G_{r⋆}` is measurable.
The set `{(ω, ρ, g) : (ω, ρ) ∈ 𝒰_E, g ∈ Cyl_y(P₁; ω), end(G_{ρ+}(y; ω)) ⪯ end(g) ⪯ end(G_{ρ-}(y; ω))}` is Borel in `𝒰_E × Σ₄^ℕ` (the order conditions are Borel by `measurableSet_endsLE` composed with the measurable `G_{ρ±}(y)`) and its sections are compact (the cylinder is compact, `isClosed_rootedInterval`), so its projection `{Cyl ∩ [G_{ρ+}, G_{ρ-}] ≠ ∅}` to `𝒰_E` is Borel (compact-section projection, via a measurable selection of
closed sections); intersecting with the Borel set `{P₁ ≠ G_{r⋆}(y; ω)[0, |P₁|]}` gives `A_{y,P₁}`. -/
theorem measurableSet_cylEndInterval_nonempty (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      ∀ (y : Vertex) (P₁ : List Vertex),
        MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1 ∧
          P₁ ≠ PartD.pathPrefix (C.G J.rStar p.1 y) P₁.length ∧
          (PartD.cyl p.1 y P₁ ∩ endInterval C J O p.1 y p.2).Nonempty} := by
  exact Wired.F753 P hP hμ hQ hC hJ hO Ms Xint hXm

/-- **Measurable `min_⪯` and `max_⪯` of the cylinders** (step (B) of `exists_borel_enumeration_varFamily`). Assume `Xint` is a Borel set. Then there is a Borel set `E` of full measure with `𝒰_E` Borel such that for every vertex `y` and finite path `P₁` there are maps `gmin, gmax : Config → Slope → Ray` with every coordinate
`(ω, ρ) ↦ gmin(ω, ρ)_n`, `gmax(ω, ρ)_n` measurable on `𝒰_E`, and for `ω ∈ E`, `ρ ∈ 𝒥_int^+(ω)` with `P₁ ≠ G_{r⋆}(y; ω)[0, |P₁|]` and `Cyl_y(P₁; ω) ∩ 𝓘_ρ(y; ω) ≠ ∅`, `gmin(ω, ρ) = min_⪯` and `gmax(ω, ρ) = max_⪯` of `Cyl_y(P₁; ω) ∩ 𝓘_ρ(y; ω)` (`IsCutMin`, `IsCutMax`). Uses: `measurableSet_cylEndInterval_nonempty` (the sets `A_{y,P}` are Borel),
`exists_borel_domain_jumpSetIntPlus`, `measurable_oneSided_joint`, `AhlbergHoffman.A2.PartD.exists_max_min_cyl` (the extrema exist; the intrinsic rooted-tree order determines them step by step), `ae_eq_of_isCutMin_isCutMax` (an extremal ray is unique). Proof: take `E` as in `measurableSet_cylEndInterval_nonempty` (for all `(y, P)` at once, a countable intersection). On `A_{y,P₁}`, since `P₁ ≠ G_{r⋆}(y; ω)[0, |P₁|]`, the intrinsic rooted-tree order determines `min_⪯ C_{y,P₁}(ω, ρ)` (resp. `max_⪯`) step by step for `k ≥ m = |P₁|`:
its `(k+1)`-step prefix is the first (resp. last) simple `(k+1)`-step extension `P'` of the `k`-step prefix, in the order right turn, straight, left turn (the end order is counterclockwise), with `(ω, ρ) ∈ A_{y,P'}`. Each step is a finite case distinction on the Borel sets `A_{y,P'}` (`measurableSet_cylEndInterval_nonempty`), so the coordinates `gmin(ω, ρ)_k` are Borel on `𝒰_E`; off `A_{y,P₁}` put `G_{ρ+}(y; ω)` (resp. `G_{ρ-}(y; ω)`), measurable by `measurable_oneSided_joint`.
That the limit ray is the `⪯`-minimum of `C_{y,P₁}` is the order structure of the cylinder: the minimum exists (`exists_max_min_cyl`), and its prefixes are exactly the first extensions with nonempty `C_{y,P'}`. -/
theorem exists_measurable_isCutMin_isCutMax_cyl (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      ∀ (y : Vertex) (P₁ : List Vertex), ∃ gmin gmax : Config → Slope → Ray,
        (∀ n, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => gmin p.1.1 p.1.2 n)) ∧
        (∀ n, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => gmax p.1.1 p.1.2 n)) ∧
        ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
          P₁ ≠ PartD.pathPrefix (C.G J.rStar ω y) P₁.length →
          (PartD.cyl ω y P₁ ∩ endInterval C J O ω y ρ).Nonempty →
            IsCutMin C J ω y (PartD.cyl ω y P₁ ∩ endInterval C J O ω y ρ) (gmin ω ρ) ∧
            IsCutMax C J ω y (PartD.cyl ω y P₁ ∩ endInterval C J O ω y ρ) (gmax ω ρ) := by
  exact Wired.F754 P hP hμ hQ hC hJ hO Ms Xint hXm

/-- **An extremal ray is unique** (step (C) of `exists_borel_enumeration_varFamily`, used also in `countable_covariant_varFamily`). Almost surely, for every vertex `x`, every set `S` of rays and rays `γ, γ'` of `ω` from `x`: if `γ` and `γ'` are both `min_⪯ S` (`IsCutMin`) then `γ = γ'`, and if both are `max_⪯ S` (`IsCutMax`) then `γ = γ'`. Uses: `r⋆ ∈ Q ⊆ D` (so `G_{r⋆}(x)` is a ray), `hP.noTies` (A2 (iv), unique finite geodesics),
`PartD.endsLE_congr`, `AhlbergHoffman.R418.isBusemann_eq_of_coalesce`. Proof: `γ' ∈ S` and `γ ∈ S`, so `γ ⪯ γ'` and `γ' ⪯ γ` (`cutLE` both ways); the end order `⪯` at `x` (cut at `end(G_{r⋆}(x))`) is antisymmetric on ends, so `end(γ) = end(γ')`, i.e. `γ` and `γ'` coalesce. Two geodesic rays from one root that coalesce coincide: the finite segments from `x` to a common vertex of their tails are geodesics between the same endpoints, equal by uniqueness of finite geodesics (A2 (iv)),
so the vertex sequences agree. The `max` case is symmetric. -/
theorem ae_eq_of_isCutMin_isCutMax (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (S : Set Ray) (γ γ' : Ray), γ ∈ rays ω x → γ' ∈ rays ω x →
      (IsCutMin C J ω x S γ → IsCutMin C J ω x S γ' → γ = γ') ∧
      (IsCutMax C J ω x S γ → IsCutMax C J ω x S γ' → γ = γ') := by
  exact Wired.F755 P hP hμ hQ hC hJ hO

/-- **A Borel enumeration of `𝒯_ρ(ω)` on `𝒰`**. Assume `Xint` is a Borel set. Then there is a Borel set `E` of full measure with `𝒰_E` Borel, a sequence of vertices `y_k` and maps `g_k : Config → Slope → Ray` with
deterministic roots (`g_k ω ρ 0 = y_k`), such that each coordinate `(ω, ρ) ↦ g_k(ω, ρ)_n` is measurable on `𝒰_E` and, for `ω ∈ E` and `ρ ∈ 𝒥_int^+(ω)`, `𝒯_ρ(ω) = {g_k(ω, ρ) : k ∈ ℕ}` (`varFamily C J O ω ρ = range`). Uses: `exists_borel_domain_jumpSetIntPlus` (`E`, `𝒰_E` Borel), `measurableSet_cylEndInterval_nonempty` (the sets `A_{y,P}` are Borel), `exists_measurable_isCutMin_isCutMax_cyl` (measurable `min_⪯`, `max_⪯` of the cylinders), `ae_eq_of_isCutMin_isCutMax` (an extremal ray is unique), `measurable_oneSided_joint` (measurability of `G_{ρ±}(y; ω)` on `𝒰_E`), `Gp_mem_varFamily`, `Gm_mem_varFamily` (with `oneSided_isCalibratedGraph`). Proof: take for `E` the intersection of the Borel full sets of `exists_borel_domain_jumpSetIntPlus`, `measurableSet_cylEndInterval_nonempty`, `exists_measurable_isCutMin_isCutMax_cyl` and of the event of `ae_eq_of_isCutMin_isCutMax`
(`𝒰_{E}` is Borel as the intersection of a Borel set with `E × Slope`). Index `𝒯_ρ(ω)` by the countable set of triples `(y, P, ext)` (`y ∈ ℤ²`, `P` a finite path from `y`, `ext ∈ {min, max}`; `Encodable`) and enumerate it by `k ∈ ℕ`, with `y_k` the root of the `k`-th triple. For `P = []` put `g_k(ω, ρ) := G_{ρ+}(y_k; ω)` (`min`) or `G_{ρ-}(y_k; ω)` (`max`), measurable by `measurable_oneSided_joint`. For `P ≠ []` put `g_k(ω, ρ) := gmin(ω, ρ)` (resp. `gmax`) of `exists_measurable_isCutMin_isCutMax_cyl` on `A_{y,P}`
(a Borel set, `measurableSet_cylEndInterval_nonempty`) and `G_{ρ+}(y_k; ω)` off it; the coordinates are measurable on `𝒰_E` as a piecewise definition on a Borel partition. The roots are enforced for all `(ω, ρ)` by redefining the `0`-th coordinate to be `y_k` (this does not change `g_k` on `E × 𝒥_int^+`, where `g_k(ω, ρ) ∈ rays ω y_k`). For `ω ∈ E`, `ρ ∈ 𝒥_int^+(ω)`: each `g_k(ω, ρ)` is `G_{ρ±}(y_k)` (in `𝒯_ρ(ω)` by `Gp_mem_varFamily`, `Gm_mem_varFamily`) or the `min_⪯`/`max_⪯` of the nonempty compact set `Cyl_y(P; ω) ∩ 𝓘_ρ(y; ω)` with `P ≠ G_{r⋆}(y; ω)[0, |P|]`, i.e. an element of the second kind of `varFamily`;
conversely every element of `𝒯_ρ(ω)` is `G_{ρ±}(y)` or such an extremal ray for some `(y, P)`, and equals the selected `gmin`/`gmax` by `ae_eq_of_isCutMin_isCutMax` (both are `⪯`-extrema of the same set), so `varFamily C J O ω ρ = range (fun k => g k ω ρ)`. -/
theorem exists_borel_enumeration_varFamily (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      ∃ (g : ℕ → Config → Slope → Ray) (y : ℕ → Vertex),
        (∀ k ω ρ, g k ω ρ 0 = y k) ∧
        (∀ k n, Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧
          p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} => g k p.1.1 p.1.2 n)) ∧
        ∀ ω ∈ E, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, varFamily C J O ω ρ = range (fun k => g k ω ρ) := by
  exact Wired.F736 P hP hμ hQ hC hJ hO Ms Xint hXm

/-- **`V_ρ(g_k)` and `𝔏_ρ` are jointly Borel**. Assume `Xint` is a Borel set. Then there is a Borel set `E` of full measure with `𝒰_E` Borel such that
`(ω, ρ) ↦ 𝔏_ρ(ω)` (`varLength C J O ω ρ`, with values in `[0, ∞]`) is measurable on `𝒰_E`. Uses: `exists_borel_enumeration_varFamily` (the Borel enumeration `(g_k)`), `exists_borel_domain_jumpSetIntPlus`, `measurable_oneSided_joint`, `AhlbergHoffman.A2.PartD.measurableSet_endsLE` (the Borel end order),
`AhlbergHoffman.Shape.measurable_passageTime_real` (`B_{g_k}(e) = lim_m (T(x, (g_k)_m) - T(x', (g_k)_m))` is a limit of measurable functions), `countable_covariant_varFamily`, `varValue_oneSided_eq`. Proof: on `𝒰_E`, for each `k` and positively oriented edge `e = (x, x')`, `B_{g_k(ω,ρ)}(e) = lim_m [T_ω(x, (g_k)_m) - T_ω(x', (g_k)_m)]`
is measurable (a limit of measurable functions of `(ω, ρ)`, the coordinates of `g_k` being measurable). The variation over the family `𝒯_ρ ∩ [G_{ρ+}, g_k]` is `Var_k(e) = sup_{N ≥ 2} sup_{j_1, …, j_N ≥ 1} 1_{end(G_{ρ+}(0)) ⪯ end(g_{j_1}) ⪯ ⋯ ⪯ end(g_{j_N}) ⪯ end(g_k)} ∑_{i=1}^{N-1} |B_{g_{j_{i+1}}}(e) - B_{g_{j_i}}(e)|`
(the chains of `varFamily = range (g_k)`; the indicator is measurable by the Borel end order), a countable supremum of measurable functions, hence measurable; `V_ρ(g_k) = ∑_e c_e Var_k(e)` is a countable sum of nonnegative measurable functions, and `𝔏_ρ(ω) = V_ρ(G_{ρ-}(0; ω))` is the value at the measurable ray `G_{ρ-}(0; ω)` (equal to some
`V_ρ(g_k)` with `end(g_k) = end(G_{ρ-}(0))`, `varValue_oneSided_eq`). -/
theorem measurable_varLength (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      Measurable (fun p : {p : Config × Slope // p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} =>
        varLength C J O p.1.1 p.1.2) := by
  exact Wired.F737 P hP hμ hQ hC hJ hO Ms Xint hXm

/-- **`K_ρ` and `t^±` are jointly Borel**. Assume `Xint` is a Borel set. Then there is a Borel set `E` of full measure with `𝒰_E` Borel such that: `{(ω, ρ, u) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), u ∈ K_ρ(ω)}` is a Borel subset of `Config × Slope × ℝ`, and on the Borel domain
`{(ω, ρ, t) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), 0 ≤ t ≤ 𝔏_ρ(ω)}` the maps `(ω, ρ, t) ↦ sSup (K_ρ(ω) ∩ [0, t])` (`t^-`) and `(ω, ρ, t) ↦ sInf (K_ρ(ω) ∩ [t, 𝔏_ρ(ω)])` (`t^+`) are measurable, with `𝔏_ρ = (varLength C J O ω ρ).toReal`. Uses: `measurable_varLength`, `exists_borel_enumeration_varFamily`, `exists_borel_domain_jumpSetIntPlus`, `varNodes_endpoints_mem`, `marked_length_eq_toReal_varLength` (`K_ρ ⊆ [0, 𝔏_ρ]`,
`0, 𝔏_ρ ∈ K_ρ`, so `K_ρ ∩ [0, t]` and `K_ρ ∩ [t, 𝔏_ρ]` are nonempty and the supremum and infimum are the maximum and minimum), `isCompact_varNodes_inter_Icc`, `tMinus_mem`, `tPlus_mem`. Proof: `K_ρ(ω) = cl {V_ρ(g_k(ω, ρ)) : k ≥ 1}` (`exists_borel_enumeration_varFamily`), a closed set, so for `a ≤ t` compactness of `[a, t]` gives
`t^-(ω, ρ, t) ≥ a ⟺ K_ρ(ω) ∩ [a, t] ≠ ∅ ⟺ ∀ n ∈ ℕ, ∃ k, V_ρ(g_k(ω, ρ)) ∈ (a - 1/n, t + 1/n)`, and symmetrically `t^+(ω, ρ, t) ≤ b ⟺ ∀ n, ∃ k, V_ρ(g_k) ∈ (t - 1/n, b + 1/n)` for `b ≥ t`; these are countable intersections of countable unions of measurable events (`measurable_varLength`), so `t^±` are measurable, and
`{(ω, ρ, u) : u ∈ K_ρ(ω)} = {0 ≤ u ≤ 𝔏_ρ, u^-(ω, ρ, u) = u}` is Borel. -/
theorem measurable_tMinus_tPlus_varNodes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {p : Config × Slope | p.1 ∈ E ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xint p.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ varNodes C J O q.1 q.2.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} ∧
      Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
          q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
        sSup (varNodes C J O q.1.1 q.1.2.1 ∩ Icc 0 q.1.2.2)) ∧
      Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
          q.2.2 ∈ Icc 0 (varLength C J O q.1 q.2.1).toReal} =>
        sInf (varNodes C J O q.1.1 q.1.2.1 ∩ Icc q.1.2.2 (varLength C J O q.1.1 q.1.2.1).toReal)) := by
  exact Wired.F738 P hP hμ hQ hC hJ hO Ms Xint hXm

/-- **`b_{ρ,u}(x, y)` is jointly Borel**. Assume `Xint` is a Borel set and let `D` be data with `IsMarkedVarParam`. Then there is a Borel set `E` of full measure such that `{(ω, ρ, u) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), 0 ≤ u ≤ D.L ω ρ}` is a Borel subset
of `Config × Slope × ℝ` and, for all vertices `x, y`, `(ω, ρ, u) ↦ D.b ω ρ u x y` is measurable on it. Uses: `measurable_tMinus_tPlus_varNodes`, `measurable_varLength`, `exists_borel_enumeration_varFamily`, `marked_additive_dominated_lipschitz` (additivity, so the pairs `(x, y)` reduce to `(0, z)`; `c_e⁻¹`-Lipschitz continuity in `u`), `marked_length_eq_toReal_varLength` (`D.L = 𝔏_ρ`), the specification `hD` (`at_family`,
`continuous_on_nodes`, `affine_on_gaps`). Proof: for `u ∈ K_ρ(ω)` and `z ∈ ℤ²`, let `k_n(ω, ρ, u) = min{k : |V_ρ(g_k(ω, ρ)) - u| < 1/n}` (measurable in `(ω, ρ, u)`, `measurable_varLength`, `measurable_tMinus_tPlus_varNodes`); then `b_{ρ,u}(0, z) = lim_n B_{g_{k_n(ω,ρ,u)}}(0, z)` (continuity of `u ↦ b_{ρ,u}(0, z)` on `K_ρ` and `b_{ρ,V_ρ(g)} = B_g`),
a limit of measurable functions on `{u ∈ K_ρ}`. On the set `{u^- < u < u^+}` (the gaps) `b_{ρ,u}(0, z)` is the affine interpolation between `b_{ρ,u^-}(0, z)` and `b_{ρ,u^+}(0, z)` with the measurable weights `(u^+ - u)/(u^+ - u^-)`, `(u - u^-)/(u^+ - u^-)` (`measurable_tMinus_tPlus_varNodes`). So `(ω, ρ, u) ↦ b_{ρ,u}(0, z)` is measurable on `{0 ≤ u ≤ 𝔏_ρ}`; additivity
gives `b_{ρ,u}(x, y) = b_{ρ,u}(0, y) - b_{ρ,u}(0, x)`. The domain is Borel by `exists_borel_domain_jumpSetIntPlus` and the measurability of `𝔏_ρ` (`measurable_varLength`, `D.L = (varLength).toReal` almost surely, `marked_length_eq_toReal_varLength`). -/
theorem measurable_marked_cocycle (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} ∧
      ∀ x y : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} =>
        D.b q.1.1 q.1.2.1 q.1.2.2 x y) := by
  exact Wired.F739 P hP hμ hQ hC hJ hO Ms Xint hXm D hD

/-- **`{(ω, ρ, u) : u ∈ D_±(ω, ρ)}` is Borel**. Assume `Xint` is a Borel set and let `D` be data with `IsMarkedVarParam`. Then there is a Borel set `E` of full measure such that `{(ω, ρ, u) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), u ∈ D_+(ω, ρ)}` and the same with `D_-`
are Borel subsets of `Config × Slope × ℝ`. Uses: `measurable_marked_cocycle`, `measurable_tMinus_tPlus_varNodes`, `exists_borel_domain_jumpSetIntPlus`, `measurable_oneSided_joint` (the coordinates `G_{ρ±}(0; ω)_m` and `B_{ρ±}^ω(0, z)` are measurable), `marked_additive_dominated_lipschitz` (monotonicity in `m` of the defect along `G_{ρ±}(0)`: `m ↦ (B_{ρ±} - b_{ρ,u})(0, G_{ρ±}(0)_m)` is nondecreasing, `b_{ρ,u}` being dominated and `G_{ρ±}(0)` being `B_{ρ±}`-tight, `oneSided_isCalibratedGraph`).
Proof: since `m ↦ (B_{ρ±} - b_{ρ,u})(0, G_{ρ±}(0)_m) = d_{b_{ρ,u}}(0, G_{ρ±}(0)_m)` is nondecreasing (`d(0, z') - d(0, z) = T(z, z') - b(z, z') ≥ 0` along a geodesic), `u ∈ D_±(ω, ρ) ⟺ u ∈ K_ρ(ω) ∧ ∀ M ∈ ℕ, ∃ m ≥ 0, (B_{ρ±} - b_{ρ,u})(0, G_{ρ±}(0)_m) ≥ M`, a countable intersection of countable unions of measurable events
(the evaluation at the variable vertex `G_{ρ±}(0; ω)_m` is measurable because the vertex takes countably many values and `(ω, ρ, u) ↦ b_{ρ,u}(0, z)`, `B_{ρ±}(0, z)` are measurable for each `z`, `measurable_marked_cocycle`, `measurable_oneSided_joint`), intersected with the Borel set `{u ∈ K_ρ}` (`measurable_tMinus_tPlus_varNodes`). -/
theorem measurableSet_divPlus_divMinus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ D.divPlus C J O q.1 q.2.1} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ D.divMinus C J O q.1 q.2.1} := by
  exact Wired.F740 P hP hμ hQ hC hJ hO Ms Xint hXm D hD

/-- **Covariance of `t^±` and `D_±` under `(θ_z, r_{ρ,z})`**. For data `D` with `IsMarkedVarParam` and `z ∈ ℤ²`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and `t ∈ [0, 𝔏_ρ(ω)]`:
`(r_{ρ,z}(t))^-(θ_z ω, ρ) = r_{ρ,z}(t^-(ω, ρ, t))` and `(r_{ρ,z}(t))^+(θ_z ω, ρ) = r_{ρ,z}(t^+(ω, ρ, t))` (as `sSup (K_ρ(θ_z ω) ∩ [0, r_{ρ,z}(t)])` and `sInf (K_ρ(θ_z ω) ∩ [r_{ρ,z}(t), 𝔏_ρ(θ_z ω)])`), and `r_{ρ,z}(D_+(ω, ρ)) = D_+(θ_z ω, ρ)`, `r_{ρ,z}(D_-(ω, ρ)) = D_-(θ_z ω, ρ)`.
Uses: `marked_rParam_bilipschitz` (increasing bijection `[0, 𝔏_ρ(ω)] → [0, 𝔏_ρ(θ_z ω)]`), `marked_rParam_image_varNodes` (`r_{ρ,z}(K_ρ(ω)) = K_ρ(θ_z ω)`), `marked_b_covariant` (`b^{θ_z ω}_{ρ,r_{ρ,z}(u)}(x, y) = b^ω_{ρ,u}(x + z, y + z)`), `marked_mem_div_iff_forall_root` (root independence of `D_±`), the covariance of `G_{ρ±}`, `B_{ρ±}`, the coalescence of `G_{ρ±}`.
Proof: an increasing bijection `r_{ρ,z}` carrying `K_ρ(ω)` onto `K_ρ(θ_z ω)` commutes with `max (K ∩ [0, t])` and `min (K ∩ [t, 𝔏])` (it maps `K_ρ(ω) ∩ [0, t]` onto `K_ρ(θ_z ω) ∩ [0, r_{ρ,z}(t)]` and preserves the order). For `u ∈ K_ρ(ω)`, `(B_{ρ±}^{θ_z ω} - b^{θ_z ω}_{ρ,r_{ρ,z}(u)})(0, G_{ρ±}(0; θ_z ω)_m) = (B_{ρ±}^ω - b^ω_{ρ,u})(z, G_{ρ±}(z; ω)_m)`
(`marked_b_covariant` and the covariance of `G_{ρ±}`, `B_{ρ±}`), which diverges as `m → ∞` iff `u ∈ D_±(ω, ρ)`, by `marked_mem_div_iff_forall_root` (divergence at the root `z`, equivalent to divergence at the root `0`); hence `u ∈ D_±(ω, ρ) ⟺ r_{ρ,z}(u) ∈ D_±(θ_z ω, ρ)` and, as `r_{ρ,z}` maps `K_ρ(ω)` onto `K_ρ(θ_z ω)`, `r_{ρ,z}(D_±(ω, ρ)) = D_±(θ_z ω, ρ)`. -/
theorem marked_covariant_tMinus_tPlus_div (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ t ∈ Icc 0 (D.L ω ρ),
      sSup (varNodes C J O (latticeShift z ω) ρ ∩ Icc 0 (rParam (D.lAt ρ) (D.bAt ρ) ω z t)) =
          rParam (D.lAt ρ) (D.bAt ρ) ω z (sSup (varNodes C J O ω ρ ∩ Icc 0 t)) ∧
      sInf (varNodes C J O (latticeShift z ω) ρ ∩
          Icc (rParam (D.lAt ρ) (D.bAt ρ) ω z t) (D.L (latticeShift z ω) ρ)) =
          rParam (D.lAt ρ) (D.bAt ρ) ω z (sInf (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ))) ∧
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.divPlus C J O ω ρ = D.divPlus C J O (latticeShift z ω) ρ ∧
      rParam (D.lAt ρ) (D.bAt ρ) ω z '' D.divMinus C J O ω ρ = D.divMinus C J O (latticeShift z ω) ρ := by
  exact Wired.F741 P hP hμ hQ hC hJ hO Ms Xint D hD z

/-- **`∂_t b_{ρ,t}(e)`, `a_{ρ,t}(x)`, `m_{ρ,z}(t)` are jointly Borel**. Assume `Xint` is a Borel set and let `D` be data with `IsMarkedVarParam`. Then there is a Borel set `E` of full measure such that `𝒱° = {(ω, ρ, t) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), 0 < t < D.L ω ρ}` is a Borel subset of `Config × Slope × ℝ` and, on `𝒱°`, the maps
`(ω, ρ, t) ↦ ∂_t b_{ρ,t}(e)` (`deriv (r ↦ edgeValue (D.b ω ρ r) e) t`), `(ω, ρ, t) ↦ a_{ρ,t}(x) = Profile (D.bAt ρ) ω t x` and `(ω, ρ, t) ↦ m_{ρ,z}(t) = mShift (D.bAt ρ) ω z t` are measurable (for every edge `e`, vertex `x` and shift `z`). Uses: `measurable_marked_cocycle` (joint measurability of `b_{ρ,t}(e)`, which is continuous, indeed `c_e⁻¹`-Lipschitz, in `t`),
`marked_additive_dominated_lipschitz`, `marked_variation_identity`, `marked_goodTimes_full_measure`, `exists_borel_domain_jumpSetIntPlus`, `AhlbergHoffman.A2.PartB.CornerFlux.differentiableAt_iff_rat_cauchy` (`Variation/MeasDeriv.lean`), Tonelli (`Measurable.ennreal_tsum`). Proof: on `𝒱°`, for each positively oriented edge `e` the upper and lower rational difference-quotient limits `limsup/liminf_{q ∈ ℚ∖{0}, q → 0} (b_{ρ,t+q}(e) - b_{ρ,t}(e))/q`
(over `0 < t + q < 𝔏_ρ`) are measurable (`measurable_marked_cocycle`, countably many rational increments; by continuity in `t` rational increments suffice, `differentiableAt_iff_rat_cauchy`), and they coincide iff `b_{ρ,·}(e)` is differentiable at `t`; the derivative is their common value there (the Lipschitz bound makes them finite) and `0` otherwise, hence measurable (`deriv` of a function measurable in the pair, `measurable_deriv`-type).
`a_{ρ,t}(x) = ∂_t b_{ρ,t}(0, x)` is a finite signed sum of edge derivatives along a lattice path `0 → x` (additivity), and `m_{ρ,z}(t) = ∑_e c_{e-z} |∂_t b_{ρ,t}(e)|` is a countable sum of nonnegative measurable functions (Tonelli); altering the integrand on a Lebesgue-null set for each `(ω, ρ)` does not change `r_{ρ,z}`. -/
theorem measurable_marked_derivative_objects (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} ∧
      (∀ e : EdgeIndex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} =>
        deriv (fun r => edgeValue (D.b q.1.1 q.1.2.1 r) e) q.1.2.2)) ∧
      (∀ x : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} =>
        Profile (D.bAt q.1.2.1) q.1.1 q.1.2.2 x)) ∧
      (∀ z : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ 0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} =>
        mShift (D.bAt q.1.2.1) q.1.1 z q.1.2.2)) := by
  exact Wired.F742 P hP hμ hQ hC hJ hO Ms Xint hXm D hD

/-- **`r_{ρ,z}(t)` and `{t ∈ 𝒟_ρ}` are jointly Borel**. Assume `Xint` is a Borel set and let `D` be data with `IsMarkedVarParam`. Then there is a Borel set `E` of full measure such that, with `𝒱 = {(ω, ρ, t) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), 0 ≤ t ≤ D.L ω ρ}` and
`𝒱° = {(ω, ρ, t) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), 0 < t < D.L ω ρ}` (both Borel): `(ω, ρ, t) ↦ r_{ρ,z}(t) = rParam (D.lAt ρ) (D.bAt ρ) ω z t` is measurable on `𝒱` for every shift `z`, and `{(ω, ρ, t) ∈ 𝒱° : t ∈ 𝒟_ρ(ω)}` is a Borel subset of `Config × Slope × ℝ`. Uses: `measurable_marked_derivative_objects`, `measurable_marked_cocycle`, `marked_goodTimes_full_measure`
(the good times and `r' = m`), `marked_rParam_bilipschitz` (`r_{ρ,z}` is `2^{‖z‖₁}`-Lipschitz, `m_{ρ,z} ∈ [2^{-‖z‖₁}, 2^{‖z‖₁}]` a.e.), `AhlbergHoffman.A2.PartB.CornerFlux.Marked.measurable_rParam` (Tonelli for the integral of a jointly measurable integrand, `Marked/Measurable.lean`), `Variation/MeasDeriv.lean`. Proof: by `measurable_marked_derivative_objects` `m_{ρ,z}` is
jointly measurable on `𝒱°`, so `r_{ρ,z}(t) = ∫_0^t m_{ρ,z}(v) dv` is jointly measurable by Tonelli, and continuous (indeed `2^{‖z‖₁}`-Lipschitz) in `t`. For each `z` and positively oriented edge `e` the conditions "`b_{ρ,·}(e)` is differentiable at `t`", "`∑_e c_e |∂_t b_{ρ,t}(e)| = 1`" and "`r'_{ρ,z}(t) = m_{ρ,z}(t)`" are measurable on `𝒱°`
(rational difference quotients, `measurable_marked_derivative_objects`, continuity in `t` of `b_{ρ,·}(e)` and `r_{ρ,z}`; testing `r'_{ρ,z}(t) = m_{ρ,z}(t)` with rational increments, and using `m_{ρ,0} = 1` at good times), and the set `𝒟_ρ` is the intersection over `e, z` of these countably many measurable sets. -/
theorem measurable_marked_rParam_goodTimes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1} ∧
      (∀ z : Vertex, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ Icc 0 (D.L q.1 q.2.1)} =>
        rParam (D.lAt q.1.2.1) (D.bAt q.1.2.1) q.1.1 z q.1.2.2)) ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1 ∧ q.2.2 ∈ D.goodTimes q.1 q.2.1} := by
  exact Wired.F743 P hP hμ hQ hC hJ hO Ms Xint hXm D hD

/-- **Linearity of `b_{ρ,u}` and the location of its tight rays**. For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every `u ∈ [0, 𝔏_ρ(ω)]` and every vertex `x`: (i) `b_{ρ,u}(x, x + z) = ρ(z) + o(|z|)` as `|z| → ∞`
(for every `ε > 0` there is `N` with `|b_{ρ,u}(x, x + z) - ρ(z)| ≤ ε |z|` whenever `|z| ≥ N`, `z ∈ ℤ²`, `|z| = ‖toPlane z‖`); (ii) every `b_{ρ,u}`-tight geodesic ray `γ` from `x` (`γ ∈ tightRaysFrom ω (D.b ω ρ u) x`) has slope `ρ` (`BusemannLinearTo ω γ ρ`, so `γ ∈ labelRays ω x ρ`) and lies in `𝓘_ρ(x; ω) = [G_{ρ+}(x), G_{ρ-}(x)]`
(`γ ∈ endInterval C J O ω x ρ`). Uses: `AhlbergHoffman.A2.all_rays_busemann_linear` (uniform linearity `sup_g |B_g(x, x + z) - ρ(g)(z)| / |z| → 0`), `hμ` (`T(x, y) = μ(y - x) + o(|y - x|)` uniformly on boxes), the smoothness of the slopes in `𝒥` (`ρ ∈ D_sm` for `ρ ∈ 𝒥(ω)`, `jumpSet_subset_smooth_acc`:
`S_ρ = {u_ρ}` and `I_{p_ρ} = {ρ}`), `labelRays_eq_endInterval`, `marked_additive_dominated_lipschitz`, `marked_length_eq_toReal_varLength`. Proof: (i) For `g ∈ 𝒯_ρ(ω)` the label is `ρ(g) = ρ` (`g ∈ 𝓘_ρ(y)`, `labelRays_eq_endInterval`), so `all_rays_busemann_linear` gives `|B_g(x, x + z) - ρ(z)| ≤ ε |z|` for `|z| ≥ N(ε)` uniformly in `g ∈ 𝒯_ρ`; this passes to the pointwise limits `b_{ρ,u}(x, x + z) = lim B_{g_n}(x, x + z)` (`V_ρ(g_n) → u`, `u ∈ K_ρ`) and to convex combinations on the gaps; at `u = 0, 𝔏_ρ` the same holds for `B_{ρ±}`.
(ii) Let `γ` be a `b_{ρ,u}`-tight ray from `x`: `T_ω(x, γ_k) = ∑_{j<k} T_ω(γ_j, γ_{j+1}) = b_{ρ,u}(x, γ_k) = ρ(γ_k - x) + o(|γ_k - x|)`, while `T_ω(x, γ_k) = μ(γ_k - x) + o(|γ_k - x|)` (`hμ`; the ray is geodesic, `|γ_k - x| → ∞`). As `ρ ≤ μ` (`ρ` supports the unit ball), `ρ(γ_k - x) = μ(γ_k - x) + o(|γ_k - x|)`, so every limit direction of `γ` lies in `S_ρ = {u_ρ}`
(`ρ ∈ D_sm`) and the slope `ρ(γ) ∈ D` of `γ` (`all_rays_busemann_linear`, `Dir(γ) ⊆ S_{ρ(γ)}`) satisfies `u_ρ ∈ S_{ρ(γ)}`; as `ρ(γ), ρ ∈ I_{p_ρ} ∩ D = {ρ}` (smoothness of `ρ`), `ρ(γ) = ρ`, i.e. `γ ∈ labelRays ω x ρ`, which is `endInterval` by `labelRays_eq_endInterval`. -/
theorem marked_linear_and_tight_rays_in_endInterval (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ Icc 0 (D.L ω ρ), ∀ x : Vertex,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ z : Vertex, N ≤ ‖toPlane z‖ →
        |D.b ω ρ u x (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖) ∧
      ∀ γ ∈ tightRaysFrom ω (D.b ω ρ u) x, γ ∈ labelRays ω x ρ ∧ γ ∈ endInterval C J O ω x ρ := by
  exact Wired.F744 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **The set of `b_{ρ,u}`-tight rays from `x` is nonempty**. For data `D` with `IsMarkedVarParam`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every `u ∈ K_ρ(ω)` and every vertex `x`: `tightRaysFrom ω (D.b ω ρ u) x` is nonempty. Uses: `marked_additive_dominated_lipschitz` (`b_{ρ,V_ρ(h_m)} = B_{h_m}`, continuity
in `u`, domination and additivity), `marked_length_eq_toReal_varLength` (`K_ρ = cl V_ρ(𝒯_ρ)`), `oneSided_isCalibratedGraph` (rays `G_{ρ±}(x)` are tight for `B_{ρ±}`: the endpoints `u = 0, 𝔏_ρ`), `marked_endpoint_cocycles`, `hμ` (unique finite geodesics `G_ω(x, y)` on the metric event), compactness of prefixes of rays from `x` (balls are finite). Proof: for `u = 0` (resp. `𝔏_ρ`) the ray `G_{ρ+}(x)` (resp. `G_{ρ-}(x)`) is tight for `b_{ρ,0} = B_{ρ+}` (resp.
`b_{ρ,𝔏_ρ} = B_{ρ-}`), `marked_endpoint_cocycles`, `oneSided_isCalibratedGraph`. For `u ∈ K_ρ ∩ (0, 𝔏_ρ)` take `h_m ∈ 𝒯_ρ` with `V_ρ(h_m) → u` and let `B_m = B_{h_m} = b_{ρ,V_ρ(h_m)}`; the finite geodesics `𝒢_ω(x, (h_m)_k)` are `B_m`-tight (for the Busemann function of `h_m` the geodesic from `x` to a vertex far along a ray
`h_m` of the end is calibrated up to the passage of the prefix, so its edges satisfy `B_m(e) = T(e)` along the part through which a geodesic ray `r_m` from `x` of the end of `h_m` passes; concretely, any subsequential prefix limit `w_m` of the geodesics `𝒢_ω(x, (h_m)_k)`, `k → ∞`, is a `B_m`-tight geodesic ray from `x`). By compactness (finitely many neighbours at each step) a subsequence of `(w_m)` has a prefix limit `w`, a ray
from `x`; each of its edges is an edge of `w_m` for infinitely many `m`, where `B_m(e) = T(e)`, and `B_m(e) = b_{ρ,V_ρ(h_m)}(e) → b_{ρ,u}(e)` (continuity, `marked_additive_dominated_lipschitz`), so `b_{ρ,u}(e) = T(e)`: `w` is `b_{ρ,u}`-tight. -/
theorem exists_tightRay_of_mem_varNodes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ, ∀ x : Vertex,
      (tightRaysFrom ω (D.b ω ρ u) x).Nonempty := by
  exact Wired.F745 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **Existence of the graphs `𝒢_{ρ,u}`**. For data `D` with `IsMarkedVarParam` there is an arrow field `G : MarkedArrows` with `IsMarkedGraph P μ C J O Ms Xint D G`: almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every `x`, the arrow of `𝒢_{ρ,0}` at `x` is the first step of `G_{ρ+}(x)`,
the arrow of `𝒢_{ρ,𝔏_ρ}` at `x` is the first step of `G_{ρ-}(x)`, and for `u ∈ K_ρ(ω) ∩ (0, 𝔏_ρ(ω))` the arrow at `x` is the first neighbour of `x` in `Σ₄ = (e₁, e₂, -e₁, -e₂)` that starts some `b_{ρ,u}`-tight ray from `x` (`IsFirstNeighbour`). Uses: `exists_tightRay_of_mem_varNodes` (the set of tight rays is nonempty, so the first neighbour exists),
`oneSided_isCalibratedGraph` (`G_{ρ±}(x)` is a ray: its first step `G_{ρ±}(x)_1 - x` is a unit step, so it is an element of `Σ₄`), `marked_length_eq_toReal_varLength` (`D.L ω ρ = 𝔏_ρ`), `marked_endpoint_cocycles` (`b_{ρ,0} = B_{ρ+}`, `b_{ρ,𝔏_ρ} = B_{ρ-}`, so `0 < D.L ω ρ` as `B_{ρ+} ≠ B_{ρ-}`), `PartE.unitStep` (the bijection `Fin 4 → Σ₄`), `Classical.choice` for the junk values. Proof: define `G ω ρ u x` as the `i : Fin 4` with `IsFirstNeighbour (tightRaysFrom ω (D.b ω ρ u) x) x i` when `u ∈ (0, D.L ω ρ)`
and such an `i` exists (it is the least `i` with a tight ray starting `x + unitStep i`, which exists by `exists_tightRay_of_mem_varNodes`), as the index of the first step of `G_{ρ+}(x)` (resp. `G_{ρ-}(x)`) when `u = 0` (resp. `u = D.L ω ρ`), and arbitrarily elsewhere; the three clauses of `IsMarkedGraph` then hold on the almost sure event of `exists_tightRay_of_mem_varNodes` and `oneSided_isCalibratedGraph`. The clauses at `u = 0` and `u = D.L ω ρ` do not clash because `0 < D.L ω ρ`: otherwise `B_{ρ+} = b_{ρ,0} = b_{ρ,𝔏_ρ} = B_{ρ-}` (`marked_endpoint_cocycles`), contradicting `ρ ∈ 𝒥(ω)`. -/
theorem exists_isMarkedGraph (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) :
    ∃ G : MarkedArrows, IsMarkedGraph P μ C J O Ms Xint D G := by
  exact Wired.F746 P hP hμ hQ hC hJ hO Ms Xint D hD

/-- **`(θ_z, r_{ρ,z})`-covariance and tight trajectories of `𝒢_{ρ,u}`**. For data `D` with `IsMarkedVarParam`, an arrow field `G` with `IsMarkedGraph` and `z ∈ ℤ²`, almost surely, for every `ρ ∈ 𝒥_int^+(ω)`, every `u ∈ K_ρ(ω)` and every vertex `x`:
(i) the arrow of `𝒢_{ρ, r_{ρ,z}(u)}(θ_z ω)` at `x` is the arrow of `𝒢_{ρ,u}(ω)` at `x + z`: `G (θ_z ω) ρ (r_{ρ,z}(u)) x = G ω ρ u (x + z)`; (ii) the trajectory `γ_{ρ,u}(x; ω) = markedRay G ω ρ u x` is a `b_{ρ,u}`-tight geodesic ray from `x` (`∈ tightRaysFrom ω (D.b ω ρ u) x`) and lies in `𝓘_ρ(x; ω)` (`∈ endInterval C J O ω x ρ`); the trajectories are compatible by `markedRay_add`
(out-degree `1`). Uses: `marked_rParam_image_varNodes` (`r_{ρ,z}(K_ρ(ω)) = K_ρ(θ_z ω)`, so `r_{ρ,z}(u)` is a point of `K_ρ(θ_z ω)`), `marked_b_covariant` (`b^{θ_z ω}_{ρ,r_{ρ,z}(u)}(x, y) = b^ω_{ρ,u}(x + z, y + z)`), `marked_rParam_bilipschitz` (`r_{ρ,z}` strictly increasing, bijective: `0 ↦ 0`, `𝔏_ρ(ω) ↦ 𝔏_ρ(θ_z ω)`), `marked_linear_and_tight_rays_in_endInterval`, `exists_tightRay_of_mem_varNodes`, `marked_endpoint_cocycles`, `oneSided_isCalibratedGraph` (`G_{ρ±}` compatible), the covariance of `G_{ρ±}`, `hG`. Proof: (i) `r_{ρ,z}(u) ∈ K_ρ(θ_z ω)`; if `u = 0` (resp. `𝔏_ρ(ω)`) then `r_{ρ,z}(u) = 0`
(resp. `𝔏_ρ(θ_z ω)`) and both arrows are the first step of `G_{ρ+}` (resp. `G_{ρ-}`) at `x` in `θ_z ω`, resp. at `x + z` in `ω`, which agree by the covariance of `G_{ρ±}`; for `u ∈ K_ρ ∩ (0, 𝔏_ρ)` the point `r_{ρ,z}(u)` lies in `(0, 𝔏_ρ(θ_z ω))` and, by `marked_b_covariant`, a ray from `x` is `b^{θ_z ω}_{ρ,r_{ρ,z}(u)}`-tight in `θ_z ω` iff its translate by `z` is `b^ω_{ρ,u}`-tight in `ω`, so the first neighbours of `x` in `θ_z ω` and of `x + z` in `ω` agree.
(ii) At `u = 0, 𝔏_ρ` the arrows follow `G_{ρ±}(x)` and by compatibility of `G_{ρ±}` (`oneSided_isCalibratedGraph`) the iterates are the rays `G_{ρ±}(x)`, tight for `B_{ρ±} = b_{ρ,0}, b_{ρ,𝔏_ρ}` (`marked_endpoint_cocycles`). For `u ∈ K_ρ ∩ (0, 𝔏_ρ)`, at each vertex `γ_k` of the trajectory the arrow starts a `b_{ρ,u}`-tight ray from `γ_k` (`exists_tightRay_of_mem_varNodes`, the definition of the first neighbour), so each edge `(γ_k, γ_{k+1})` is `b_{ρ,u}`-tight; as `b_{ρ,u}` is additive and dominated (`marked_additive_dominated_lipschitz`),
`T(x, γ_n) ≥ b_{ρ,u}(x, γ_n) = ∑_{k<n} T(γ_k, γ_{k+1}) ≥ T(x, γ_n)`, so the trajectory is a geodesic ray, hence `b_{ρ,u}`-tight; by `marked_linear_and_tight_rays_in_endInterval` it lies in `𝓘_ρ(x)`. -/
theorem marked_graph_covariant_tight (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope))
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (G : MarkedArrows)
    (hG : IsMarkedGraph P μ C J O Ms Xint D G) (z : Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ, ∀ x : Vertex,
      G (latticeShift z ω) ρ (rParam (D.lAt ρ) (D.bAt ρ) ω z u) x = G ω ρ u (x + z) ∧
      markedRay G ω ρ u x ∈ tightRaysFrom ω (D.b ω ρ u) x ∧ markedRay G ω ρ u x ∈ endInterval C J O ω x ρ := by
  exact Wired.F747 P hP hμ hQ hC hJ hO Ms Xint D hD G hG z

/-- **The graphs `𝒢_{ρ,u}` and their trajectories are jointly Borel**. Assume `Xint` is a Borel set, let `D` be data with `IsMarkedVarParam` and `G` an arrow field with `IsMarkedGraph`. Then there is a Borel set `E` of full measure such that
`{(ω, ρ, u) : ω ∈ E, ρ ∈ 𝒥_int^+(ω), u ∈ K_ρ(ω)}` is a Borel subset of `Config × Slope × ℝ` and, for every vertex `x`, `(ω, ρ, u) ↦ 𝒢_{ρ,u}(ω)(x)` (the arrow `G ω ρ u x : Fin 4`) and the coordinates `(ω, ρ, u) ↦ γ_{ρ,u}(x; ω)_n` (`markedRay G ω ρ u x n`, `n ∈ ℕ`) are measurable on it. Uses: `measurable_tMinus_tPlus_varNodes` (`{u ∈ K_ρ}` Borel), `measurable_marked_cocycle`
(`b_{ρ,u}(x, y)` jointly measurable), `exists_tightRay_of_mem_varNodes`, uniqueness of the first neighbour (`IsFirstNeighbour` determines the arrow when the set of tight rays is nonempty), `exists_borel_domain_jumpSetIntPlus`, `measurable_oneSided_joint` (the arrows at `u = 0, 𝔏_ρ` are first steps of the measurable rays `G_{ρ±}(x; ω)`), König's lemma. Proof: for `u ∈ K_ρ ∩ (0, 𝔏_ρ)` the arrow at `x` is the first neighbour `i` such that some `b_{ρ,u}`-tight ray from `x` starts with
`x + unitStep i`; by König's lemma (finitely many neighbours, prefixes of tight paths), this holds iff for every `m ≥ 1` there is an `m`-step `b_{ρ,u}`-tight path from `x` starting with `(x, x + unitStep i)` (a countable intersection over `m` of finite unions over paths of the measurable events `b_{ρ,u}(e_j) = T_ω(e_j)`, `measurable_marked_cocycle`, `measurable_passageTime_real`), so each event `{G ω ρ u x = i}` is Borel (the least `i` with the property;
the specification determines `G` on `𝒥_int^+(ω) × K_ρ(ω)`). At `u = 0` and `u = 𝔏_ρ(ω)` the arrow is the first step of the measurable ray `G_{ρ±}(x; ω)` (`measurable_oneSided_joint`, `left_end`, `right_end`), and the clause `u ∈ K_ρ` is measurable (`measurable_tMinus_tPlus_varNodes`). The coordinates of the trajectory are iterates of the arrow field: `γ_{ρ,u}(x; ω)_{n+1} = γ_{ρ,u}(x; ω)_n + unitStep (G ω ρ u (γ_{ρ,u}(x; ω)_n))`, measurable by induction over the countably
many vertex values. -/
theorem measurable_marked_graph (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (Ms : ℝ) (Xint : Set (Config × Slope)) (hXm : MeasurableSet Xint)
    (D : MarkedVarData) (hD : IsMarkedVarParam P μ C J O Ms Xint D) (G : MarkedArrows)
    (hG : IsMarkedGraph P μ C J O Ms Xint D G) :
    ∃ E : Set Config, MeasurableSet E ∧ P Eᶜ = 0 ∧
      MeasurableSet {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧
        q.2.2 ∈ varNodes C J O q.1 q.2.1} ∧
      ∀ x : Vertex, (Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} =>
        G q.1.1 q.1.2.1 q.1.2.2 x)) ∧
        ∀ n : ℕ, Measurable (fun q : {q : Config × Slope × ℝ // q.1 ∈ E ∧
          q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xint q.1 ∧ q.2.2 ∈ varNodes C J O q.1 q.2.1} =>
          markedRay G q.1.1 q.1.2.1 q.1.2.2 x n) := by
  exact Wired.F748 P hP hμ hQ hC hJ hO Ms Xint hXm D hD G hG

end AhlbergHoffman.A2.PartF
