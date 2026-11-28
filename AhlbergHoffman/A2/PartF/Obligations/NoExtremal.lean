/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
import AhlbergHoffman.A2.PartF.Wired

/-!
# Exclusion of the purely extremal Palm regime

Structure. The theorem is `0 < Q₀(𝒳_int^+) ∨ 0 < Q₀(𝒳_int^-)` (`exists_pos_palmIntPlus_or_palmIntMinus`). Under the contradiction hypothesis `Q₀(𝒳_int^+ ∪
𝒳_int^-) = 0` the set `𝒳_ext` has full measure (`measure_palmExt_compl_eq_zero`) and the bigeodesics through the sites have forward and backward rays
among `G_{ρ±}(x_m)`, `G_{(-ρ)±}(x_m)` (`ae_palmExt_bigeodesics_mem_oneSided`); the selection `q₀` (`exists_palmBigeoSelection`) gives the bigeodesics `q_m` with signs (`ae_palmBigeo_mem_Qbi_exists_sign`), pairwise
disjoint from the other sites (`ae_palmBigeo_start_not_mem_range`) and not double-coalescing (`ae_not_coalesce_palmBigeo_both_ends`), so one of the four end sets has two elements (`ae_exists_endSet_encard_two`);
the orbit of a point of `𝒳_ext` stays in `𝒳_ext` (`ae_zIter_mem_palmExt`); the symmetries of Palm data (the rotation `exists_rotated_palmData`, the reflection `exists_reflected_palmData`) reduce to `E_+^+` (`exists_data_palmExtTwoEnds_pos`); two sites with ordered ends and a bin and
prefix (`ae_exists_sites_bin_prefix`) give a finite maximal detour cost (`detourMax_mem_Icc_of_nonCoalescing`), which has `Q₀`-measure zero (`measure_palmExtTwoEnds_eq_zero`, with `measure_detourMax_mem_Ico_eq_zero`).

Conventions. `H₀ ∈ ℕ`, `H₀ ≥ 1`; the data `X` (sites), `R = T⁻¹`, `Q₀` are data with the specifications
`IsSiteData`, `IsPalmInverse`, `IsPalmMeasure`, and `hA : 0 < P(A_{H₀}(0))`; statements about the system are `∀ᵐ ω ∂P, …`.
The sets `𝒳_ext`, `E_+^+`, `𝒳_int^±` are not assumed measurable: `Q₀` is applied to them as an outer
measure, which is all the argument needs (`𝒳_int^±` is Borel up to a `P`-null set of configurations; the outer measure of a union is bounded by
the sum, and the outer measure is monotone).

Remarks.
(1) `IsPalmBigeoSelection P μ C J t₀ H₀ O X R q₀` (`PartF/Core/Palm.lean`) states the membership of `q₀(ω, ρ)` in `Qbi_{0,int(J)}(ω)`
(with `q₀⁺` linear to `ρ`) almost surely in `ω` for `(ω, ρ) ∈ 𝒳_ext`, plus the Borel property of every coordinate `z ↦ q₀ z n`. (A requirement for every `z ∈ 𝒳_ext` could not be met: `X`, `R`, `O`
are unconstrained off an almost sure event, so `𝒳_ext` may contain an arbitrary set of points over a `P`-null event, where the sections of the bigeodesic family are not closed and no Borel selection need exist.) `exists_palmBigeoSelection` states
the existence `∃ q₀, IsPalmBigeoSelection …`, and the statements below take `IsPalmBigeoSelection` as hypothesis (`hq₀`); the Borel property of `E_+^+` is not used.
(2) For `x_n ∉ Q^±(x_m, H₀) ⊇ q_m`: the exclusion of `Q^±(y)` from `K₁(x)` holds only for `y` to the right of `x`, i.e. (with `x = x_n`, `y = x_m`) for `x_n` to the left of `x_m`; for `x_n` to the right of `x_m` the exclusion follows directly from the definition of the cones and `|(x_n - x_m)₁| ≥ ℓ(H₀) >
H₀ / s_J` (`ae_palmBigeo_start_not_mem_range`).
(3) The detour bound `detourInfty_le_four_mul_passageTime` is proved for `k₀^{prop} = max{i : (g₂)_i ∈ V(G(x₂, x₁))} + 1`, while the theorem takes a strictly
larger `k₀` (past the fork with `G_{ρ-}`). The argument uses that `Δ_{m,k₀}` is nonincreasing in `k₀` (`E(q⁺[k₀', m]) ⊆ E(q⁺[k₀, m])`
for `k₀ ≤ k₀'`: the class of competitors grows), shown in the proof of `detourMax_mem_Icc_of_nonCoalescing`.
(4) The covariance of the Palm data under the 180° rotation and the horizontal reflection includes that
the cut ray changes (to `G_{-r⋆}`, resp. to the image of `G_{r⋆}'` of the reflected chart `J'`), the order of the sites reverses
(`x'_m = -x_{-m}`, resp. `ℋ x_{-m}`), and `Q₀' = Φ_* Q₀`. `exists_rotated_palmData`, `exists_reflected_palmData` state it as the existence
of transformed data with the specifications and the measure identities that the reductions use; the four end-set cases are
reached from `E_+^+` by the identity, the rotation (`(σ, -) ↦ (σ, +)`), the reflection (`(-, +) ↦ (+, +)`) and their
composition (`exists_data_palmExtTwoEnds_pos`).
(5) The contradiction hypothesis enters only through `Q₀(𝒳_ext) > 0` (`measure_palmExt_compl_eq_zero`); the steps `ae_palmExt_bigeodesics_mem_oneSided`, `ae_palmBigeo_mem_Qbi_exists_sign`, `ae_palmBigeo_start_not_mem_range`, `ae_not_coalesce_palmBigeo_both_ends`, `ae_exists_endSet_encard_two`, `ae_exists_sites_bin_prefix`, `detourMax_mem_Icc_of_nonCoalescing`, `measure_palmExtTwoEnds_eq_zero` hold for every
data: `measure_palmExtTwoEnds_eq_zero` states `Q₀(E_+^+) = 0` unconditionally.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The bigeodesics through the sites on `𝒳_ext`**. For the Palm data, almost
surely, for every `(ω, ρ) ∈ 𝒳_ext`, every `m ∈ ℤ` and every bigeodesic `q ∈ Qbi_{x_m,int(J)}(ω)` with `q⁺` linear to `ρ`:
`q⁺ ∈ {G_{ρ+}(x_m), G_{ρ-}(x_m)}` and `q⁻ ∈ {G_{(-ρ)+}(x_m), G_{(-ρ)-}(x_m)}`. Uses: the orbit formula
`T^m(ω, ρ) = (θ_{x_m} ω, ρ)`, the covariance of the one-sided objects, `hX`, `hR`. Proof: by definition of `palmExt`, `T^m(ω, ρ) ∈ 𝒳 ∖
(𝒳_int^+ ∪ 𝒳_int^-)`, and `T^m(ω, ρ) = (θ_{x_m} ω, ρ)`. The translate `q' := q - x_m` of `q` lies in `Qbi_{0,int(J)}(θ_{x_m} ω)`
with `q'⁺` linear to `ρ` (translation covariance of bigeodesics, passage times and Busemann functions), so the
negation of the definitions of `𝒳_int^±` at `(θ_{x_m} ω, ρ)` gives `q'⁺ ∈ {G_{ρ±}(0; θ_{x_m} ω)}` and `q'⁻ ∈ {G_{(-ρ)±}(0; θ_{x_m}
ω)}`; by the covariance of the one-sided objects, `G_{ρ±}(0; θ_{x_m} ω) = G_{ρ±}(x_m; ω) - x_m` (and likewise for `-ρ`), so `q⁺ = q'⁺ + x_m` and `q⁻ = q'⁻ + x_m` are as stated. -/
theorem ae_palmExt_bigeodesics_mem_oneSided (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m : ℤ,
      ∀ q ∈ Qbi₀ ω (X ω ρ m) (J.int μ), BusemannLinearTo ω (fun n : ℕ => q n) ρ →
        ((fun n : ℕ => q n) = O.Gp ρ ω (X ω ρ m) ∨ (fun n : ℕ => q n) = O.Gm ρ ω (X ω ρ m)) ∧
        ((fun n : ℕ => q (-(n : ℤ))) = O.Gnp ρ ω (X ω ρ m) ∨
          (fun n : ℕ => q (-(n : ℤ))) = O.Gnm ρ ω (X ω ρ m)) := by
  exact Wired.F516 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR

/-- **`𝒳_ext` has full measure**. For the Palm data with `P(A_{H₀}(0)) > 0` and the contradiction
hypothesis `Q₀(𝒳_int^+ ∪ 𝒳_int^-) = 0`: `Q₀(𝒳_extᶜ) = 0` (so `Q₀(𝒳_ext) = Q₀(𝒳) > 0`). Uses: `T`, `R` are `Q₀`-a.e. Borel and preserve
`Q₀`; `Q₀(𝒳ᶜ) = 0`, `Q₀(𝒳) > 0`; the site covariance and the orbit formula `T^m(ω, ρ) = (θ_{x_m} ω, ρ)`. Proof: `𝒳_extᶜ ⊆ 𝒳ᶜ ∪ ⋃_{m ∈ ℤ} {z ∈ 𝒳 : T^m z ∈ (𝒳_int^+ ∪ 𝒳_int^-) ∪ 𝒳ᶜ}`; `Q₀((T^m)⁻¹ N) = Q₀(N)` for
`T^m = zIter` (iterates of `T`, resp. of `R`, preserve `Q₀`), and `Q₀(𝒳_int^+ ∪ 𝒳_int^-) = 0`, `Q₀(𝒳ᶜ) = 0`, so each term is null and the countable union is null.
(The `T`-invariance of `𝒳_ext` is `ae_zIter_mem_palmExt`.) -/
theorem measure_palmExt_compl_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (hnull : Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O ∪ palmIntMinus μ C J t₀ (H₀ : ℝ) O) = 0) :
    Q₀ (palmExt μ C J t₀ (H₀ : ℝ) O X R)ᶜ = 0 := by
  exact Wired.F517 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hnull

/-- **The canonical bigeodesic selection exists**. For the Palm data (`H₀ ∈ ℕ`, `H₀ ≥ 1`, sites `X`, inverse `R`, one-sided objects `O`) there is
`q₀ : Config × Slope → ℤ → Vertex` with `IsPalmBigeoSelection P μ C J t₀ H₀ O X R q₀`: every coordinate `z ↦ q₀ z n` is Borel and, almost surely in `ω`, for every `ρ` with `(ω, ρ) ∈ 𝒳_ext`,
`q₀(ω, ρ) ∈ Qbi_{0,int(J)}(ω)` with `q₀(ω, ρ)⁺` linear to `ρ` (a bigeodesic of slope `ρ` through `0`). The membership clause is stated almost surely (remark (1)
of the module docstring: a requirement for every `z ∈ 𝒳_ext` could not be met over the null event where `X`, `R`, `O` are unconstrained). Uses: the compact
sections and the Borel graph of `Qbi`, the Borel version of `𝒳`, the Borel graph of the bigeodesic slopes, the Borel window sets of `Qbi`, the uniqueness of the
slope of a bigeodesic ray in `int(J)`, `cutLE_iff_label_mem_closedBin`, the interval characterization of `Qbi`, `ρ ∈ D` for Palm slopes, and the
proved `AhlbergHoffman.Bigeo.Part1.exists_measurable_lexLeast` (the lexicographically least measurable selection for `𝓕`-closed
families of step codes, which replaces Arsenin–Kunugui). Arsenin–Kunugui is not used
(neither Mathlib nor the repository has it). Proof: for a finite window `S ⊆ ℤ` and `w : ℤ → Vertex`
let `W(S, w) := {z | ∃ q ∈ Qbi₀ z.1 0 (J.int μ), BusemannLinearTo z.1 (fun n : ℕ => q n) z.2 ∧ ∀ j ∈ S, q j = w j}`. Take `z` in
the Borel version of `𝒳` and work on the Borel full event on which these statements hold. Then `z ∈ W(S, w)` iff for every rational
bin `(α, β)` with `Chart.r α < Chart.r z.2 < Chart.r β` some `q ∈ Qbi z.1 0 (J.openBin μ α β)` has `q j = w j` on `S`: the backward
direction holds because these sets are compact and directed, so they have a common element `q`, which has `ρ(q⁺) ∈ D`
(`all_rays_busemann_linear`) in every bin; `z.2 ∈ D`, so `ρ(q⁺) = z.2` (the slope is unique). Hence `W(S, w)` is a countable intersection of
sets that are Borel by the window clause and the continuity of `Chart.r`. Define `q₀ z` by choosing, at the indices `0, 1, -1, 2,
-2, …` in turn, the least of the four neighbours that keeps `z` in the window set of the choices made so far (equivalently, code
paths by their steps and apply `exists_measurable_lexLeast`); off the Borel version of `𝒳` take a constant path. Each coordinate is
a finite Boolean combination of the sets `W(S, w)`, hence Borel, and by compactness the limit path lies in the section.
`𝒳_ext ⊆ 𝒳` (`palmExt_subset_palmSpace`), so the membership clause holds for every `(ω, ρ) ∈ 𝒳_ext` with `ω` in the full event,
i.e. almost surely. -/
theorem exists_palmBigeoSelection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) :
    ∃ q₀ : Config × Slope → ℤ → Vertex, IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀ := by
  exact Wired.F518 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR

/-- **The bigeodesics `q_m` and their signs**. For the Palm data and a selection `q₀`
(`hq₀ : IsPalmBigeoSelection`, the specification of `exists_palmBigeoSelection`): almost surely, for every `(ω, ρ) ∈ 𝒳_ext` and `m ∈ ℤ`, `q_m = q₀(T^m(ω, ρ)) + x_m` (`palmBigeo`) is a
bigeodesic `q_m ∈ Qbi_{x_m,int(J)}(ω)` with `q_m⁺` linear to `ρ`, and there are signs `σ_m^+, σ_m^- ∈ {+, -}` with `q_m⁺ =
G_{ρσ_m^+}(x_m)` and `q_m⁻ = G_{(-ρ)σ_m^-}(x_m)` (`IsSignPlus`, `IsSignMinus`; the relations, so that when the two rays coincide both signs
satisfy them). Uses: the orbit formula, `ae_palmExt_bigeodesics_mem_oneSided`, `ae_zIter_mem_palmExt`, `hq₀`, `hP.ergodic.1`. Proof: `T^m(ω, ρ) = (θ_{x_m} ω, ρ) ∈ 𝒳_ext` (the orbit formula, `ae_zIter_mem_palmExt`), so by `hq₀` (its a.s. event shifted by the countably many `θ_{x_m}`, each preserving `P`) `q₀(T^m(ω, ρ)) ∈
Qbi_{0,int(J)}(θ_{x_m} ω)` with linear forward ray; its translate by `x_m` is in `Qbi_{x_m,int(J)}(ω)` (translation covariance), and `ae_palmExt_bigeodesics_mem_oneSided` gives
`q_m⁺ ∈ {G_{ρ±}(x_m)}`, `q_m⁻ ∈ {G_{(-ρ)±}(x_m)}`, i.e. the existence of the signs. -/
theorem ae_palmBigeo_mem_Qbi_exists_sign (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m : ℤ,
      palmBigeo X R q₀ m (ω, ρ) ∈ Qbi₀ ω (X ω ρ m) (J.int μ) ∧
      BusemannLinearTo ω (fun n : ℕ => palmBigeo X R q₀ m (ω, ρ) n) ρ ∧
      (∃ σ : Bool, IsSignPlus O X R q₀ m σ (ω, ρ)) ∧ ∃ σ : Bool, IsSignMinus O X R q₀ m σ (ω, ρ) := by
  exact Wired.F519 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀

/-- **`q_m ≠ q_n`**. For the Palm data and the selection `q₀`: almost surely,
for every `(ω, ρ) ∈ 𝒳_ext` and all `m ≠ n`, the site `x_n` (the origin of `q_n`) does not lie on `q_m`: `q_n(0) ∉ range(q_m)`. In
particular `q_m ≠ q_n`. Uses: `ae_palmBigeo_mem_Qbi_exists_sign`, the cone containment (`ae_ray_mem_Qplus_of_label_mem_arc`, `ae_ray_mem_Qminus_of_neg_label_mem_arc`: a ray with label in `J`, resp. `-J`,
lies in `Q^+(z, H_J(z))`, resp. `Q^-(z, H_J(z))`), `ae_coneHeight_nonneg_lt_top`, `oneSided_neg_eq_min_max_labelRays`, the orbit formula. Proof: `x_m, x_n ∈ Λ_{H₀}` are distinct points
of the line `x₂ = 0`, so `|(x_n - x_m)₁| ≥ ℓ(H₀) > H₀ / s_J` (`ℓ(H₀) = ⌈(2H₀ + 10)/s_J⌉ + 2`) and `x_n - x_m` has second coordinate `0`,
hence `x_n ∉ Q^±(x_m, H₀)` directly from the definition of the cones. Since `ω ∈ A_{H₀}(x_m)`, `H_J(x_m; ω) ≤ H₀`, so `Q^±(x_m, H_J(x_m)) ⊆
Q^±(x_m, H₀)`; the forward ray `q_m⁺` has label `ρ ∈ int(J)` (`ae_palmBigeo_mem_Qbi_exists_sign`) and lies in `Q^+(x_m, H_J(x_m))` (`ae_ray_mem_Qplus_of_label_mem_arc`), the backward ray `q_m⁻ =
G_{(-ρ)σ}(x_m)` has label `-ρ ∈ -J` (`oneSided_neg_eq_min_max_labelRays`) and lies in `Q^-(x_m, H_J(x_m))` (`ae_ray_mem_Qminus_of_neg_label_mem_arc`). So `range(q_m) ⊆ Q^+(x_m, H₀) ∪ Q^-(x_m, H₀)` misses `x_n`. -/
theorem ae_palmBigeo_start_not_mem_range (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m n : ℤ, m ≠ n →
      palmBigeo X R q₀ n (ω, ρ) 0 ∉ Set.range (palmBigeo X R q₀ m (ω, ρ)) := by
  exact Wired.F520 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀

/-- **`q_m` and `q_n` cannot coalesce on both ends**. For the Palm data and the
selection `q₀`: almost surely, for every `(ω, ρ) ∈ 𝒳_ext` and all `m ≠ n`, it is not the case that both `q_m⁺, q_n⁺` and `q_m⁻, q_n⁻`
coalesce (share an identical tail, `Coalesce`). Uses: `ae_palmBigeo_mem_Qbi_exists_sign`, `ae_palmBigeo_start_not_mem_range`, `hP.noTies` (A2 (iv)), unique finite geodesics on
`Ω_metric`. Proof: suppose `q_m(i₁ + k) = q_n(j₁ + k)` and `q_m(-(i₂ + k)) = q_n(-(j₂ + k))` for all `k`. With
`u⁺ := q_m(i₁) = q_n(j₁)`, `u⁻ := q_m(-i₂) = q_n(-j₂)`, the segments `q_m[-i₂, i₁]` and `q_n[-j₂, j₁]` are geodesic paths from `u⁻` to `u⁺`
(segments of bigeodesics), so by uniqueness of the finite geodesic they have the same vertex sequence (and length `i₁ + i₂ = j₁ + j₂`),
whence `q_n(s) = q_m(s + c)` for all `s ∈ ℤ`, `c = i₁ - j₁`: with the equal tails the two paths agree. Then `q_n(0) = x_n = q_m(c) ∈ range(q_m)`,
contradicting `ae_palmBigeo_start_not_mem_range`. -/
theorem ae_not_coalesce_palmBigeo_both_ends (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m n : ℤ, m ≠ n →
      ¬ (Coalesce (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) k) (fun k : ℕ => palmBigeo X R q₀ n (ω, ρ) k) ∧
        Coalesce (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) (-(k : ℤ)))
          (fun k : ℕ => palmBigeo X R q₀ n (ω, ρ) (-(k : ℤ)))) := by
  exact Wired.F521 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀

/-- **One of the four end sets has two elements**. For the Palm data and the selection `q₀`:
almost surely, for every `(ω, ρ) ∈ 𝒳_ext` there is `σ ∈ {+, -}` with `|ℰ_σ^+(ω, ρ)| ≥ 2` or `|ℰ_σ^-(ω, ρ)| ≥ 2` (`endSetPlus`,
`endSetMinus`, cardinality `Set.encard`). Uses: `ae_palmBigeo_mem_Qbi_exists_sign`, `ae_not_coalesce_palmBigeo_both_ends`, the site enumeration on `𝒳`. Proof: choose for every `m ∈ ℤ` signs `(σ_m^+, σ_m^-) ∈ {+,-}²` (`ae_palmBigeo_mem_Qbi_exists_sign`);
as `ℤ` is infinite, some pair `(a, b)` occurs for infinitely many (in particular two distinct) `m ≠ n`. If `|ℰ_a^+| ≤ 1` and `|ℰ_b^-| ≤ 1`, the ends of
`q_m⁺ = G_{ρa}(x_m)` and `q_n⁺ = G_{ρa}(x_n)` coincide, and likewise the ends of `q_m⁻` and `q_n⁻`, i.e. `q_m⁺, q_n⁺` and `q_m⁻, q_n⁻` coalesce
(ends are coalescence classes: `Quot.mk` of an equivalence relation on the metric event), contradicting `ae_not_coalesce_palmBigeo_both_ends`. -/
theorem ae_exists_endSet_encard_two (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R →
      ∃ σ : Bool, 2 ≤ (endSetPlus O X R q₀ σ (ω, ρ)).encard ∨
        2 ≤ (endSetMinus O X R q₀ σ (ω, ρ)).encard := by
  exact Wired.F522 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀

/-- **The half-turn-transported canonical and one-sided data**. Put `ω̃ := ι ω`, the half turn `ω̃_e = ω_{-e}` (`ι = rotateConfig ∘ rotateConfig`). There are canonical data `C'` and one-sided objects `O'` with the defining equations
`C'.G r ω x = -C.G (-r) ω̃ (-x)`, `C'.B r ω x y = C.B (-r) ω̃ (-x) (-y)` and `O'.Gp ρ ω x = -O.Gnp ρ ω̃ (-x)`, `O'.Gm ρ ω x = -O.Gnm ρ ω̃ (-x)`, `O'.Gnp ρ ω x = -O.Gp ρ ω̃ (-x)`, `O'.Gnm ρ ω x = -O.Gm ρ ω̃ (-x)` (and `O'.Bp ρ ω x y = O.Bnp ρ ω̃ (-x) (-y)`, `O'.Bm = O.Bnm`, `O'.Bnp = O.Bp`, `O'.Bnm = O.Bm`, at the same arguments),
such that `IsCanon P C'` and `IsOneSided P μ Q J C' O'`. Uses: `hP.symmetric` (A2 (i): `P` is invariant under `ι`, and `D = slopeSet P` is closed under `r ↦ -r`), `hC`, `hO`. Proof: the half turn transports passage times, `T_{ω̃}(a, b) = T_ω(-a, -b)`, hence geodesic rays (`g ↦ -g`), their coalescence, covariance (`ι (θ_z ω) = θ_{-z} (ι ω)`) and Busemann
functions (`B^{ω̃}_{g}(-x, -y) = B^ω_{-g}(x, y)`, no sign), so for `r ∈ D` (then `-r ∈ D`) `C'.G r` is a canonical family of slope `-(-r) = r` and `C'.B r` its cocycle (`IsCanon`; `ι` preserves `P`, so the almost sure events of `hC` at `-r` are carried by `ι`). For `IsOneSided`: the filters `rightFilter`, `leftFilter` and the sets `D_acc^±` do
not involve `ω`; the `+` objects `O'.Gp`, `O'.Gnp`, `O'.Bp`, `O'.Bnp` are the limits of `C'.G q = -C.G (-q) ω̃ (-x)`, `C'.G (-q) = -C.G q ω̃ (-x)`, … along `rightFilter`, which are `-O.Gnp`, `-O.Gp`, … by the `+` clause of `hO` at `(ω̃, ρ, -x, -y)` (negation is a homeomorphism of rays); on an isolated side `O'.Gp = -C.G (-ρ) ω̃ (-x) = C'.G ρ ω x`, etc. -/
theorem exists_rotated_canon_oneSided (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) :
    ∃ (C' : Canon) (O' : OneSided),
      (∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n)) ∧
      (∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n)) ∧
      (∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y)) ∧
      (∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y)) ∧
      IsCanon P C' ∧ IsOneSided P μ Q J C' O' := by
  exact Wired.F559 P hP hμ hQ hC hJ hO ι hι

/-- **The Palm space and `𝒳_int^±` under the half turn**. For the data `C'`, `O'` of `exists_rotated_canon_oneSided` (given by their defining equations; `ω̃ = ι ω`): `H'_J(z; ω) = H_J(-z; ω̃)` for all `ω, z` (the two suprema of `coneHeight` are exchanged); and almost surely in `ω`: `Sbi^heavy(x; ω) = Sbi^heavy(-x; ω̃)` for all `x`;
`ω ∈ A'_{H₀}(x) ⇔ ω̃ ∈ A_{H₀}(-x)`; `S'(ρ; ω) = -S(ρ; ω̃)`; and for every `ρ`: `(ω, ρ) ∈ 𝒳' ⇔ (ω̃, ρ) ∈ 𝒳`, `(ω, ρ) ∈ 𝒳_int^{+\prime} ⇔ (ω̃, ρ) ∈ 𝒳_int^-` and `(ω, ρ) ∈ 𝒳_int^{-\prime} ⇔ (ω̃, ρ) ∈ 𝒳_int^+`. Uses: `exists_rotated_canon_oneSided` (only the defining equations of `C'`, `O'` are used), `ae_bigeodesic_smooth_reduction`
(almost surely every bigeodesic whose forward arm is linear to `ρ` has backward arm linear to `-ρ`, and to no other slope), `hP.symmetric`. Proof: `C'.G (±J.ρ_{ℓ,r}) ω z = -C.G (∓J.ρ_{ℓ,r}) ω̃ (-z)`, and `w = -v` carries `s_J |w₁ - z₁| - (w₂ - z₂)` to `s_J |v₁ - (-z)₁| + (v₂ - (-z)₂)`, so the first supremum of `H'_J(z; ω)` is the second of `H_J(-z; ω̃)` and conversely;
`u ∈ K₁(x) ⇔ -u ∈ K₁(-x)` gives the cone-height clause of `A'`. For `Sbi^heavy`: `q ↦ q̃_j := -q_{-j}` maps `Qbi_{x,int(J)}(ω)` to the bigeodesics of `ω̃` through `-x` (`T_{ω̃}(-a, -b) = T_ω(a, b)`, and passage times are symmetric) and edges `e ∋ x`, `ω_e > t₀` to `-e ∋ -x`, `ω̃_{-e} = ω_e > t₀`; the forward arm `q̃⁺ = -q⁻` is linear to `ρ` in `ω̃` iff `q⁻` is linear to
`-ρ` in `ω`, which by `ae_bigeodesic_smooth_reduction` (at `ω` for `⊆`, at `ω̃` for `⊇`; `ι` preserves `P`) is equivalent to `q⁺` linear to `ρ`. Then `S'`, `𝒳'` follow, and `q⁺ ∉ {O'.Gp ρ ω 0, O'.Gm ρ ω 0} = {-O.Gnp ρ ω̃ 0, -O.Gnm ρ ω̃ 0}` iff `q̃⁻ = -q⁺ ∉ {O.Gnp ρ ω̃ 0, O.Gnm ρ ω̃ 0}` (and with `q⁻` in place of `q⁺`, `Gnp, Gnm` in place of `Gp, Gm` for `𝒳_int^{-\prime}`). -/
theorem ae_palmSpace_intPlusMinus_rotated (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y)) :
    (∀ (ω : Config) (z : Vertex), coneHeight C' J ω z = coneHeight C J (ι ω) (-z)) ∧
    ∀ᵐ ω ∂P,
      (∀ x : Vertex, heavyBigeoSlopes μ J t₀ ω x = heavyBigeoSlopes μ J t₀ (ι ω) (-x)) ∧
      (∀ x : Vertex, ω ∈ heavyEventA μ C' J t₀ (H₀ : ℝ) x ↔
        ι ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) (-x)) ∧
      (∀ ρ : Slope, horizontalSet μ C' J t₀ (H₀ : ℝ) 0 ρ ω =
        (fun y : Vertex => -y) '' horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ (ι ω)) ∧
      ∀ ρ : Slope,
        ((ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) ↔ (ι ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ)) ∧
        ((ω, ρ) ∈ palmIntPlus μ C' J t₀ (H₀ : ℝ) O' ↔ (ι ω, ρ) ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
        ((ω, ρ) ∈ palmIntMinus μ C' J t₀ (H₀ : ℝ) O' ↔ (ι ω, ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O) := by
  exact Wired.F560 P hP hμ hQ hC hJ hO hc H₀ hH₀ ι hι C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm

/-- **The sites and the inverse of the half-turned Palm data**. For the data `C'` of `exists_rotated_canon_oneSided` (defining equations; `ω̃ = ι ω`) and sites `X` with `IsSiteData` for `(C, J)` there are `X'`, `R'` with `IsSiteData` for `(C', J)` and `IsPalmInverse` for `(X', R')`, such that almost surely, for
`(ω, ρ) ∈ 𝒳'` (the Palm space of `C'`) and all `m`, `X' ω ρ m = -X ω̃ ρ (-m)` (the sites reverse: `x'_m(ω, ρ) = -x_{-m}(ω̃, ρ)`), and for all `(ω, ρ)`, `R' (ω, ρ) = (θ_{-x_1(ω̃, ρ)} ω, ρ)` (`T' = Φ R Φ` and `R' = Φ T Φ` with `Φ(ω, ρ) = (ω̃, ρ)`). Uses: `ae_palmSpace_intPlusMinus_rotated` (`S'(ρ; ω) = -S(ρ; ω̃)`, `𝒳' = Φ⁻¹ 𝒳`), the uniqueness of an ordered enumeration, the site enumeration
(`X ω̃ ρ` enumerates `S(ρ; ω̃)` on `𝒳`), the site covariance (`T` maps `𝒳` to `𝒳`, `x_k(θ_{x_m} ω, ρ) = x_{m+k} - x_m`), `hX`, `hP.symmetric`. Proof: `X' ω ρ := h.choose` if `h : ∃ x, IsSiteEnumeration` for `(C', J)` at `(ω, ρ)`, and `-X ω̃ ρ (-·)` otherwise; `IsSiteData` is the uniqueness of the ordered enumeration. On the almost sure event of the site enumeration and of `ae_palmSpace_intPlusMinus_rotated`, for `(ω, ρ) ∈ 𝒳'`, `m ↦ -X ω̃ ρ (-m)` is an ordered enumeration of
`-S(ρ; ω̃) = S'(ρ; ω)` (`0 ↦ 0`, strictly increasing first coordinate, same range), so it equals `X' ω ρ`. `R' (ω, ρ) := (θ_{-X ω̃ ρ 1} ω, ρ)`; for `(ω, ρ) ∈ 𝒳'` and the shifted configuration `ω₁ = θ_{X' ω ρ 1} ω`, `ι ω₁ = θ_{X ω̃ ρ (-1)} ω̃` (`ι (θ_z ω) = θ_{-z} (ι ω)`), the site covariance at `(ω̃, ρ)` with `m = -1`, `k = 1` gives `x_1(ι ω₁, ρ) = -x_{-1}(ω̃, ρ)`,
so `R' (T' (ω, ρ)) = (ω, ρ)`; the site covariance with `m = 1`, `k = -1` gives `(ι ω₁', ρ) ∈ 𝒳` for `ω₁' = θ_{-x_1(ω̃, ρ)} ω` (so `(ω₁', ρ) ∈ 𝒳'` by `ae_palmSpace_intPlusMinus_rotated`, as the almost sure events are shifted by the countably many `θ_z`) and `T'(R'(ω, ρ)) = (ω, ρ)`. -/
theorem exists_rotated_sites_inverse (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)) :
    ∃ (X' : Config → Slope → ℤ → Vertex) (R' : Config × Slope → Config × Slope),
      IsSiteData μ C' J t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R' ∧
      (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
        ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m))) ∧
      ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ) := by
  exact Wired.F561 P hP hμ hQ hC hJ hc H₀ hH₀ hX ι hι C' hC'G hC'B

/-- **The transported Palm measure**. For `H₀ ∈ ℕ`, `H₀ ≥ 1` with `P(A_{H₀}(0)) > 0`, `Q₀` with `IsPalmMeasure` for `(C, J)` and the data `C'` of `exists_rotated_canon_oneSided` (defining equations; `ω̃ = ι ω`): the push-forward `Q₀' := Φ_* Q₀` under `Φ(ω, ρ) = (ω̃, ρ)` satisfies `IsPalmMeasure` for `(C', J)`, and
`P(A'_{H₀}(0)) > 0`. Uses: `ae_palmSpace_intPlusMinus_rotated` (`Sbi^heavy(0; ω̃) = Sbi^heavy(0; ω)` and `ω ∈ A'_{H₀}(0) ⇔ ω̃ ∈ A_{H₀}(0)` almost surely), `hQ₀`, `hP.symmetric` (`ι` is a measure preserving involution of `Config`, hence a measurable equivalence). Proof: `Φ` is a measurable involution, so `(Φ_* Q₀)(F) = Q₀(Φ⁻¹ F)` for every measurable `F`; by `hQ₀`
this is `∫⁻ ω, ∑'_{ρ ∈ Sbi^heavy(0; ω)} 1_F(ω̃, ρ) 1_{A_{H₀}(0)}(ω) dP`; the substitution `ω ↦ ω̃` (`P` is `ι`-invariant, `ι ι = id`, valid for arbitrary integrands by `MeasurePreserving.lintegral_comp_emb`) turns it into `∫⁻ ω, ∑'_{ρ ∈ Sbi^heavy(0; ω̃)} 1_F(ω, ρ) 1_{A_{H₀}(0)}(ω̃) dP`, and by `ae_palmSpace_intPlusMinus_rotated` `Sbi^heavy(0; ω̃) = Sbi^heavy(0; ω)`,
`1_{A_{H₀}(0)}(ω̃) = 1_{A'_{H₀}(0)}(ω)` almost surely, which is the right side of `IsPalmMeasure` for `C'`. Also `P(A') = P(ι⁻¹ A) = P(A) > 0` (`A' = ι⁻¹ A` almost surely, `ι` preserves `P`). -/
theorem isPalmMeasure_map_rotated (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
 (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0)) {Q₀ : Measure (Config × Slope)}
    (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y)) :
    IsPalmMeasure P μ C' J t₀ (H₀ : ℝ) (Measure.map (fun z : Config × Slope => (ι z.1, z.2)) Q₀) ∧
      0 < P (heavyEventA μ C' J t₀ (H₀ : ℝ) 0) := by
  exact Wired.F562 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀ ι hι C' hC'G hC'B

/-- **`𝒳_ext` and the selection `q₀'` of the half-turned data**. For the Palm data `(X, R, q₀)` with their specifications, the data `C'`, `O'` of `exists_rotated_canon_oneSided` and `X'`, `R'` with the specifications and defining equations of `exists_rotated_sites_inverse` (`ω̃ = ι ω`): almost surely, for every `ρ`, `(ω, ρ) ∈ 𝒳_ext'` iff
`(ω̃, ρ) ∈ 𝒳_ext`; and `q₀'(ω, ρ) := q̃_j = -q₀(ω̃, ρ)_{-j}` satisfies `IsPalmBigeoSelection` for `(C', J, O', X', R')`. Uses: `ae_palmSpace_intPlusMinus_rotated`, `exists_rotated_canon_oneSided` (`IsCanon` of `C'`, needed by the orbit formula for the transported data), `exists_rotated_sites_inverse`, the orbit formula (`T^m(ω, ρ) = (θ_{x_m} ω, ρ)`, for the original and for the transported data), `ae_bigeodesic_smooth_reduction`, `hq₀`. Proof: for `(ω, ρ) ∈ 𝒳'` (a necessary condition of both sides, `ae_palmSpace_intPlusMinus_rotated`), the orbit formula for `(X', R')` and `(X, R)` and the sites
`x'_m = -x_{-m}(ω̃, ρ)` (`hX'eq`) give `T'^m(ω, ρ) = (θ_{-x_{-m}(ω̃, ρ)} ω, ρ) = Φ(T^{-m}(ω̃, ρ))` (`ι (θ_z ω) = θ_{-z} (ι ω)`); by `ae_palmSpace_intPlusMinus_rotated` at the shifted configurations (the almost sure event is carried to all `θ_z ω`, `z ∈ ℤ²`) `T'^m(ω, ρ) ∈ 𝒳' ∖ (𝒳_int^{+\prime} ∪ 𝒳_int^{-\prime})` iff `T^{-m}(ω̃, ρ) ∈ 𝒳 ∖ (𝒳_int^+ ∪ 𝒳_int^-)` (the two int sets are exchanged, their union is not), for all `m ∈ ℤ`.
Measurability of `z ↦ -q₀(Φ z)_{-n}` is that of `q₀` composed with the measurable `Φ`. For `(ω, ρ) ∈ 𝒳_ext'` and `q = q₀(ω̃, ρ) ∈ Qbi_{0,int(J)}(ω̃)` (`hq₀` at `ω̃`, `ι` preserves `P`) with `q⁺` linear to `ρ`, the reversal `q̃_j = -q_{-j}` is a bigeodesic of `ω` through `0`, its forward arm `-q⁻` is linear to `ρ` in `ω` because `q⁻` is linear to `-ρ` in `ω̃` (`ae_bigeodesic_smooth_reduction` at `ω̃`), so `q̃ ∈ Qbi_{0,int(J)}(ω)`. -/
theorem palmExt_selection_rotated (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y))
    {X' : Config → Slope → ℤ → Vertex} (hX' : IsSiteData μ C' J t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (hR' : IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R')
    (hX'eq : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m)))
    (hR'eq : ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ)) :
    (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ↔
      (ι ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R) ∧
    IsPalmBigeoSelection P μ C' J t₀ (H₀ : ℝ) O' X' R' (fun z n => -(q₀ (ι z.1, z.2) (-n))) := by
  exact Wired.F563 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ ι hι C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm hX' hR' hX'eq hR'eq

/-- **The end sets of the half-turned data**. For the data of `palmExt_selection_rotated` and `q₀'(ω, ρ)_n = -q₀(ω̃, ρ)_{-n}` (`ω̃ = ι ω`): almost surely, for every `(ω, ρ) ∈ 𝒳_ext'` and both signs `σ`, `|ℰ_σ^{+\prime}(ω, ρ)| = |ℰ_σ^-(ω̃, ρ)|` and `|ℰ_σ^{-\prime}(ω, ρ)| = |ℰ_σ^+(ω̃, ρ)|` (`Set.encard`).
Uses: `palmExt_selection_rotated` (the orbit relation `T'^m(ω, ρ) = Φ(T^{-m}(ω̃, ρ))` in its proof, and `𝒳_ext' ⊆ 𝒳'`), the orbit formula (as there), `hX'eq`. Proof: for `(ω, ρ) ∈ 𝒳_ext'` and all `m`, the orbit relation and `x'_m = -x_{-m}(ω̃, ρ)` give `q'_m(j) = q₀'(T'^m(ω, ρ))_j + x'_m = -(q₀(T^{-m}(ω̃, ρ))_{-j} + x_{-m}(ω̃, ρ)) = -q_{-m}(ω̃, ρ)_{-j}`: `q'_m` is the
reversal of `q_{-m}`. As `G'_{ρσ}(x'_m) = cond σ (-G_{(-ρ)+}(x_{-m}; ω̃)) (-G_{(-ρ)-}(x_{-m}; ω̃)) = -G_{(-ρ)σ}(x_{-m}; ω̃)` (`oneSidedRay`, `oneSidedNegRay`, the defining equations of `O'`), `σ_m^{+\prime} = σ` iff `q'_m⁺ = -q_{-m}(ω̃, ρ)⁻ = -G_{(-ρ)σ}(x_{-m}; ω̃)` iff `σ_{-m}^-(ω̃, ρ) = σ`.
So `ℰ_σ^{+\prime}(ω, ρ) = {end(-g) : end(g) ∈ ℰ_σ^-(ω̃, ρ)}`; negation `g ↦ -g` preserves `Coalesce`, so `end(-g) ↔ end(g)` is a bijection of `Quot Coalesce` and the cardinalities agree; likewise `ℰ_σ^{-\prime} ↔ ℰ_σ^+`. -/
theorem ae_encard_endSet_rotated (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y))
    {X' : Config → Slope → ℤ → Vertex} (hX' : IsSiteData μ C' J t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (hR' : IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R')
    (hX'eq : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m)))
    (hR'eq : ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (hq₀' : q₀' = fun z n => -(q₀ (ι z.1, z.2) (-n))) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' → ∀ σ : Bool,
      (endSetPlus O' X' R' q₀' σ (ω, ρ)).encard = (endSetMinus O X R q₀ σ (ι ω, ρ)).encard ∧
      (endSetMinus O' X' R' q₀' σ (ω, ρ)).encard = (endSetPlus O X R q₀ σ (ι ω, ρ)).encard := by
  exact Wired.F564 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ ι hι C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm hX' hR' hX'eq hR'eq hq₀'

/-- **The measure identities of the half-turned data**. For the data of `ae_encard_endSet_rotated` and `Q₀' = Φ_* Q₀` (`Φ(ω, ρ) = (ω̃, ρ)`, `hQ₀'`), `Q₀` with `IsPalmMeasure`, `P(A_{H₀}(0)) > 0`: `Q₀'(𝒳_int^{+\prime}) = Q₀(𝒳_int^-)`, `Q₀'(𝒳_int^{-\prime}) = Q₀(𝒳_int^+)` and, for both signs `σ`,
`Q₀'(E_σ^{+\prime}) = Q₀(E_σ^-)`, `Q₀'(E_σ^{-\prime}) = Q₀(E_σ^+)`, where `E_σ^± = {z ∈ 𝒳_ext : |ℰ_σ^±(z)| ≥ 2}` and `E_σ^{±\prime}` are those of the transported data. Uses: `ae_palmSpace_intPlusMinus_rotated` (`𝒳_int^{±\prime}`),
`palmExt_selection_rotated` (`𝒳_ext'`), `ae_encard_endSet_rotated` (`|ℰ_σ^{±\prime}|`), the absolute continuity `π_Ω # Q₀ ≪ P` (from `hQ₀`, `hA`), `hQ₀'`. Proof: `Φ` is a measurable involution, so `Q₀'(S) = Q₀(Φ⁻¹ S)` for every set `S` (`MeasurableEquiv.map_apply`; the sets need not be measurable). By these three statements the sets `Φ⁻¹ S'` and the
corresponding `S` of `Q₀` (`𝒳_int^∓`, `E_σ^∓`) differ only inside `π_Ω⁻¹ N` for a `P`-null `N` (the identities hold for `ω` and `ω̃` outside a null event, `ι ι = id`, `ι` preserves `P`; the iff of `ae_palmSpace_intPlusMinus_rotated` at `ι ω` reads `(ω, ρ) ∈ 𝒳_int^{+\prime}` as `(ι ω, ρ) ∈ 𝒳_int^{+\prime}` iff
`(ω, ρ) ∈ 𝒳_int^-`). A `P`-null set lies in a Borel `P`-null set `N'`, and `Q₀(π_Ω⁻¹ N') = (π_Ω # Q₀)(N') = 0` by the absolute continuity, so the two sets are `Q₀`-a.e. equal and their outer measures agree. -/
theorem measure_identities_rotated (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
 (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (ι : Config → Config) (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω))
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (-r) (ι ω) (-x) (-y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = fun n => -(O.Gnp ρ (ι ω) (-x) n))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = fun n => -(O.Gnm ρ (ι ω) (-x) n))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bnp ρ (ι ω) (-x) (-y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bnm ρ (ι ω) (-x) (-y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = fun n => -(O.Gp ρ (ι ω) (-x) n))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = fun n => -(O.Gm ρ (ι ω) (-x) n))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bp ρ (ι ω) (-x) (-y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bm ρ (ι ω) (-x) (-y))
    {X' : Config → Slope → ℤ → Vertex} (hX' : IsSiteData μ C' J t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (hR' : IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R')
    (hX'eq : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = -(X (ι ω) ρ (-m)))
    (hR'eq : ∀ (ω : Config) (ρ : Slope), R' (ω, ρ) = (latticeShift (-(X (ι ω) ρ 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (hq₀' : q₀' = fun z n => -(q₀ (ι z.1, z.2) (-n)))
    {Q₀' : Measure (Config × Slope)}
    (hQ₀' : Q₀' = Measure.map (fun z : Config × Slope => (ι z.1, z.2)) Q₀) :
    Q₀' (palmIntPlus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
    Q₀' (palmIntMinus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ σ z).encard}) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ σ z).encard}) := by
  exact Wired.F565 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀ ι hι C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm hX' hR' hX'eq hR'eq hq₀' hQ₀'

/-- **The 180° rotation of the Palm data**. For the
Palm data (`P(A_{H₀}(0)) > 0`, `X`, `R`, `Q₀`) and a selection `q₀` there are rotated data for the same `P`, `Q`, `J`, `H₀`: a canonical family `C'`, one-sided
objects `O'`, sites `X'`, inverse `R'`, measure `Q₀'`, selection `q₀'`, all with the specifications (`IsCanon`, `IsOneSided`,
`IsSiteData`, `IsPalmInverse`, `IsPalmMeasure`, `P(A'_{H₀}(0)) > 0`, `hq₀'`), such that `Q₀'(𝒳_int^{+\prime}) = Q₀(𝒳_int^-)`, `Q₀'(𝒳_int^{-\prime}) = Q₀(𝒳_int^+)`
and, for both signs `σ`, `Q₀'(E_σ^{+\prime}) = Q₀(E_σ^-)`, `Q₀'(E_σ^{-\prime}) = Q₀(E_σ^+)`, where `E_σ^± := {z ∈ 𝒳_ext : |ℰ_σ^±(z)| ≥ 2}`. Uses: `exists_rotated_canon_oneSided` (`C'`, `O'` with their defining equations, `IsCanon`, `IsOneSided`), `exists_rotated_sites_inverse` (`X'`, `R'` with `IsSiteData`, `IsPalmInverse` and their defining equations), `isPalmMeasure_map_rotated` (`Q₀' = Φ_* Q₀` with `IsPalmMeasure`, and `P(A'_{H₀}(0)) > 0`), `palmExt_selection_rotated` (`𝒳_ext'` and `IsPalmBigeoSelection` of `q₀'`), `measure_identities_rotated` (the measure identities);
`ae_palmSpace_intPlusMinus_rotated` and `ae_encard_endSet_rotated` enter through those pieces. Proof: let `ι = rotateConfig ∘ rotateConfig`, so that `ω̃ = ι ω` and `Φ(ω, ρ) = (ι ω, ρ)` is a measure preserving involution (`hP.symmetric`, A2 (i)). Take `C'`, `O'` from `exists_rotated_canon_oneSided`, with the defining equations `C'.G r ω x = -C.G (-r) ω̃ (-x)`, `C'.B r ω x y = C.B (-r) ω̃ (-x) (-y)`,
`O'.Gp ρ ω x = -O.Gnp ρ ω̃ (-x)`, … (`IsCanon`, `IsOneSided`); `X'`, `R'` from `exists_rotated_sites_inverse` (`IsSiteData`, `IsPalmInverse`; almost surely `X' ω ρ m = -X ω̃ ρ (-m)` on `𝒳'`, and `R' = Φ T Φ`); `Q₀' := Φ_* Q₀` (`isPalmMeasure_map_rotated`: `IsPalmMeasure` for `C'`, `P(A'_{H₀}(0)) > 0`); and `q₀'(z)_n := -q₀(Φ z)_{-n}` (`palmExt_selection_rotated`: `IsPalmBigeoSelection`).
`measure_identities_rotated` applies to exactly these data (its hypotheses are the specifications and defining equations just obtained, `hA`, `hQ₀`, `hq₀`) and gives the four identities `Q₀'(𝒳_int^{+\prime}) = Q₀(𝒳_int^-)`, `Q₀'(𝒳_int^{-\prime}) = Q₀(𝒳_int^+)`, `Q₀'(E_σ^{+\prime}) = Q₀(E_σ^-)`, `Q₀'(E_σ^{-\prime}) = Q₀(E_σ^+)`, which are the last four conjuncts. The transport of the geometry (`ae_palmSpace_intPlusMinus_rotated`), the orbit relation and the end sets (`palmExt_selection_rotated`, `ae_encard_endSet_rotated`) are inside the proofs of the pieces. -/
theorem exists_rotated_palmData (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∃ (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
      (q₀' : Config × Slope → ℤ → Vertex),
      IsCanon P C' ∧ IsOneSided P μ Q J C' O' ∧ 0 < P (heavyEventA μ C' J t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J t₀ (H₀ : ℝ) Q₀' ∧
      IsPalmBigeoSelection P μ C' J t₀ (H₀ : ℝ) O' X' R' q₀' ∧
      Q₀' (palmIntPlus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
      Q₀' (palmIntMinus μ C' J t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ σ z).encard}) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ σ z).encard}) := by
  exact Wired.F523 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀

/-- **The Palm space and `𝒳_int^±` under the horizontal reflection**. Let `H` be the horizontal reflection `(u₁, u₂) ↦ (-u₁, u₂)` (`Hv`, `Hr`, `Hc`, `Hs ρ = ρ ∘ H` of `reflect_isBigeodesic_busemannLinearTo_iff`) and `J'`, `C'`, `O'` the reflected chart, canonical data and one-sided objects, given by their defining equations. Deterministically, for all `ω` and `ρ`:
`(ω, ρ) ∈ 𝒳' ⇔ (Hc ω, Hs ρ) ∈ 𝒳`, `(ω, ρ) ∈ 𝒳_int^{+\prime} ⇔ (Hc ω, Hs ρ) ∈ 𝒳_int^+` and `(ω, ρ) ∈ 𝒳_int^{-\prime} ⇔ (Hc ω, Hs ρ) ∈ 𝒳_int^-` (the cone-height, `Sbi^heavy`, `A_{H₀}` and `S` clauses are `reflected_heavy_objects_iff`). Uses: the defining equations of `J'`, `C'`, `O'`, `reflected_heavy_objects_iff`, `reflect_isBigeodesic_busemannLinearTo_iff`, `reflect_slope_correspondence`, `hμ`, `hP.symmetric`.
Proof: `ρ ∈ J'.int ⇔ Hs ρ ∈ J.int` (`reflect_slope_correspondence`), and `ω ∈ A'_{H₀}(0) ⇔ Hc ω ∈ A_{H₀}(0)`, `ρ ∈ Sbi^heavy_{J'}(0; ω) ⇔ Hs ρ ∈ Sbi^heavy_J(0; Hc ω)` (`reflected_heavy_objects_iff` at `x = 0`, `Hv 0 = 0`) give the Palm space. `q ↦ Hv ∘ q` maps `Qbi_{0,int(J')}(ω)` onto `Qbi_{0,int(J)}(Hc ω)` (`reflect_isBigeodesic_busemannLinearTo_iff`: injectivity, bigeodesics, Busemann linearity to `Hs ρ`; `reflect_slope_correspondence`: `int(J')`),
the forward arm to the forward arm and the backward arm to the backward arm; by the defining equations `O'.Gp ρ ω 0 = Hr (O.Gm (Hs ρ) (Hc ω) 0)` and `O'.Gm ρ ω 0 = Hr (O.Gp (Hs ρ) (Hc ω) 0)`, so `q⁺ ∉ {O'.Gp ρ ω 0, O'.Gm ρ ω 0}` iff `(Hv ∘ q)⁺ ∉ {O.Gp (Hs ρ) (Hc ω) 0, O.Gm (Hs ρ) (Hc ω) 0}`; likewise for `q⁻`, `Gnp`, `Gnm`. -/
theorem palmSpace_intPlusMinus_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y)) :
    ∀ (ω : Config) (ρ : Slope),
      ((ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) ↔ (Hc ω, Hs ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ)) ∧
      ((ω, ρ) ∈ palmIntPlus μ C' J' t₀ (H₀ : ℝ) O' ↔
        (Hc ω, Hs ρ) ∈ palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
      ((ω, ρ) ∈ palmIntMinus μ C' J' t₀ (H₀ : ℝ) O' ↔
        (Hc ω, Hs ρ) ∈ palmIntMinus μ C J t₀ (H₀ : ℝ) O) := by
  exact Wired.F566 P hP hμ hQ hC hJ hO hc H₀ hH₀ Hv hHv Hr hHr Hc hHc Hs hHs J' hJ'l hJ'r C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm

/-- **The sites and the inverse of the reflected Palm data**. For the reflected `J'`, `C'` (defining equations; `Hv`, `Hc`, `Hs` as in `reflect_isBigeodesic_busemannLinearTo_iff`) and sites `X` with `IsSiteData` for `(C, J)` there are `X'`, `R'` with `IsSiteData` for `(C', J')` and `IsPalmInverse` for `(X', R')`,
such that almost surely, for `(ω, ρ) ∈ 𝒳'` and all `m`, `X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m))` (`x'_m = H x_{-m}`: `H` reverses the order of `Λ`), and for all `(ω, ρ)`, `R' (ω, ρ) = (θ_{Hv x_1(Hc ω, Hs ρ)} ω, ρ)` (`R' = Φ T Φ`, `Φ(ω, ρ) = (Hc ω, Hs ρ)`). Uses: `palmSpace_intPlusMinus_reflected` (and `reflected_heavy_objects_iff`: `S'(ρ; ω) = Hv S(Hs ρ; Hc ω)`, `𝒳' = Φ⁻¹ 𝒳`),
the uniqueness of the ordered enumeration, the site enumeration and the site covariance for `(C, J)`, `hX`, `hP.symmetric`. Proof: as `exists_rotated_sites_inverse` with `m ↦ Hv X (Hc ω) (Hs ρ) (-m)` in place of `m ↦ -X ω̃ ρ (-m)`: `Hv` is additive, `(Hv v)₁ = -v₁`, so `m ↦ Hv x_{-m}` is increasing in the first coordinate, sends `0 ↦ 0` and has range `Hv S`;
`Hc (θ_{Hv z} ω) = θ_z (Hc ω)` and `Hc (Hc ω) = ω` transport the shifts (`Hc ω₁ = θ_{x_{-1}(Hc ω, Hs ρ)} (Hc ω)` for `ω₁ = θ_{Hv x_{-1}} ω`), and the site covariance for `(Hc ω, Hs ρ)` with `(m, k) = (-1, 1)` and `(1, -1)` gives the two inverse identities. -/
theorem exists_reflected_sites_inverse (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)) :
    ∃ (X' : Config → Slope → ℤ → Vertex) (R' : Config × Slope → Config × Slope),
      IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
      (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
        ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m))) ∧
      ∀ (ω : Config) (ρ : Slope),
        R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ) := by
  exact Wired.F567 P hP hμ hQ hC hJ hc H₀ hH₀ hX Hv hHv Hr hHr Hc hHc Hs hHs J' hJ'l hJ'r C' hC'G hC'B

/-- **The transported Palm measure of the reflected data**. For `H₀ ∈ ℕ`, `H₀ ≥ 1` with `P(A_{H₀}(0)) > 0`, `Q₀` with `IsPalmMeasure` for `(C, J)` and the reflected `J'`, `C'` (defining equations): the push-forward
`Q₀' := Φ_* Q₀` under `Φ(ω, ρ) = (Hc ω, Hs ρ)` satisfies `IsPalmMeasure` for `(C', J')`, and `P(A'_{H₀}(0)) > 0`. Uses: `reflected_heavy_objects_iff` (`ρ ∈ Sbi^heavy_{J'}(0; ω) ⇔ Hs ρ ∈ Sbi^heavy_J(0; Hc ω)`, `ω ∈ A'_{H₀}(0) ⇔ Hc ω ∈ A_{H₀}(0)`), `hQ₀`, `hP.symmetric` (`Hc` is a measure preserving involution of `Config`;
`Hs` is a measurable involution of `Slope`, continuous for the operator norm). Proof: as `isPalmMeasure_map_rotated`: `(Φ_* Q₀)(F) = Q₀(Φ⁻¹ F) = ∫⁻ ω, ∑'_{ρ ∈ Sbi^heavy(0; ω)} 1_F(Hc ω, Hs ρ) 1_{A_{H₀}(0)}(ω) dP`; the substitution `ω ↦ Hc ω` and the reindexing of the counting sum by the bijection `Hs` between `Sbi^heavy_J(0; Hc ω)` and `Sbi^heavy_{J'}(0; ω)`
(`reflected_heavy_objects_iff`, `Hv 0 = 0`) give `∫⁻ ω, ∑'_{ρ ∈ Sbi^heavy_{J'}(0; ω)} 1_F(ω, ρ) 1_{A'_{H₀}(0)}(ω) dP`. Also `P(A') = P(Hc⁻¹ A) = P(A) > 0` (`A' = Hc⁻¹ A`, deterministic by `reflected_heavy_objects_iff`). -/
theorem isPalmMeasure_map_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
 (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0)) {Q₀ : Measure (Config × Slope)}
    (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y)) :
    IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ)
        (Measure.map (fun z : Config × Slope => (Hc z.1, Hs z.2)) Q₀) ∧
      0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0) := by
  exact Wired.F568 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀ Hv hHv Hr hHr Hc hHc Hs hHs J' hJ'l hJ'r C' hC'G hC'B

/-- **`𝒳_ext` and the selection `q₀'` of the reflected data**. For the Palm data `(X, R, q₀)` with their specifications, the reflected `J'`, `C'`, `O'` (defining equations) and `X'`, `R'` with the specifications and defining equations of `exists_reflected_sites_inverse` (`Hv`, `Hc`, `Hs` as in `reflect_isBigeodesic_busemannLinearTo_iff`):
almost surely, for every `ρ`, `(ω, ρ) ∈ 𝒳_ext'` iff `(Hc ω, Hs ρ) ∈ 𝒳_ext`; and `q₀'(ω, ρ) := Hv ∘ q₀(Hc ω, Hs ρ)` satisfies `IsPalmBigeoSelection` for `(C', J', O', X', R')`. Uses: `palmSpace_intPlusMinus_reflected`, `reflected_heavy_objects_iff`, `reflect_isBigeodesic_busemannLinearTo_iff`, the reflected data (`IsChart`, `IsCanon` of the transported data, needed by the orbit formula), `exists_reflected_sites_inverse`, the orbit formula (for the original and for the transported data), `hq₀`. Proof: as `palmExt_selection_rotated`: for `(ω, ρ) ∈ 𝒳'`, the orbit formula for `(X', R')` and `(X, R)` with
`x'_m = Hv x_{-m}(Hc ω, Hs ρ)` give `T'^m(ω, ρ) = (θ_{Hv x_{-m}} ω, ρ) = Φ(T^{-m}(Hc ω, Hs ρ))` (`Hc (θ_{Hv z} ω) = θ_z (Hc ω)`), and `palmSpace_intPlusMinus_reflected` at the shifted configurations (the almost sure event is carried to all `θ_z ω`) transports `𝒳 ∖ (𝒳_int^+ ∪ 𝒳_int^-)` along the orbit, for all `m ∈ ℤ`. Measurability of `z ↦ Hv q₀(Φ z)_n` is that of `q₀` composed with the measurable `Φ`. For `(ω, ρ) ∈ 𝒳_ext'` and
`q = q₀(Hc ω, Hs ρ) ∈ Qbi_{0,int(J)}(Hc ω)` with `q⁺` linear to `Hs ρ`, the reflection `Hv ∘ q` is a bigeodesic of `ω` through `0` whose forward arm is linear to `ρ` (`reflect_isBigeodesic_busemannLinearTo_iff`), so `Hv ∘ q ∈ Qbi_{0,int(J')}(ω)` (`reflect_slope_correspondence`). -/
theorem palmExt_selection_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    {X' : Config → Slope → ℤ → Vertex} (hX' : IsSiteData μ C' J' t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (hR' : IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R')
    (hX'eq : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m)))
    (hR'eq : ∀ (ω : Config) (ρ : Slope),
      R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ)) :
    (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ↔
      (Hc ω, Hs ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R) ∧
    IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' (fun z n => Hv (q₀ (Hc z.1, Hs z.2) n)) := by
  exact Wired.F569 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ Hv hHv Hr hHr Hc hHc Hs hHs J' hJ'l hJ'r C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm hX' hR' hX'eq hR'eq

/-- **The end sets of the reflected data**. For the data of `palmExt_selection_reflected` and `q₀'(ω, ρ)_n = Hv q₀(Hc ω, Hs ρ)_n`: almost surely, for every `(ω, ρ) ∈ 𝒳_ext'` and both signs `σ`, `|ℰ_σ^{+\prime}(ω, ρ)| = |ℰ_{¬σ}^+(Hc ω, Hs ρ)|` and `|ℰ_σ^{-\prime}(ω, ρ)| = |ℰ_{¬σ}^-(Hc ω, Hs ρ)|`
(`Set.encard`). Uses: `palmExt_selection_reflected` (the orbit relation `T'^m(ω, ρ) = Φ(T^{-m}(Hc ω, Hs ρ))` in its proof, `𝒳_ext' ⊆ 𝒳'`), the orbit formula, `hX'eq`. Proof: for `(ω, ρ) ∈ 𝒳_ext'` and all `m`, the orbit relation and `x'_m = Hv x_{-m}(Hc ω, Hs ρ)` give `q'_m = q₀'(T'^m(ω, ρ)) + x'_m = Hv (q₀(T^{-m}(Hc ω, Hs ρ)) + x_{-m}) = Hv ∘ q_{-m}(Hc ω, Hs ρ)` (`Hv` is additive): `q'_m` is the reflection of `q_{-m}`, with forward arm `Hr (q_{-m}⁺)`.
By the defining equations of `O'`, `G'_{ρσ}(x'_m) = cond σ (Hr G_{(Hs ρ)-}(x_{-m})) (Hr G_{(Hs ρ)+}(x_{-m})) = Hr G_{(Hs ρ)¬σ}(x_{-m}; Hc ω)` (`oneSidedRay`), so `σ_m^{+\prime} = σ` iff `σ_{-m}^+(Hc ω, Hs ρ) = ¬σ`, and likewise with `oneSidedNegRay` for the backward arms. Hence `ℰ_σ^{+\prime}(ω, ρ) = {end(Hr g) : end(g) ∈ ℰ_{¬σ}^+(Hc ω, Hs ρ)}`; `g ↦ Hr g` preserves `Coalesce`,
so `end(Hr g) ↔ end(g)` is a bijection of `Quot Coalesce` and the cardinalities agree; likewise for `ℰ^-`. -/
theorem ae_encard_endSet_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    {X' : Config → Slope → ℤ → Vertex} (hX' : IsSiteData μ C' J' t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (hR' : IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R')
    (hX'eq : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m)))
    (hR'eq : ∀ (ω : Config) (ρ : Slope),
      R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (hq₀' : q₀' = fun z n => Hv (q₀ (Hc z.1, Hs z.2) n)) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' → ∀ σ : Bool,
      (endSetPlus O' X' R' q₀' σ (ω, ρ)).encard = (endSetPlus O X R q₀ (!σ) (Hc ω, Hs ρ)).encard ∧
      (endSetMinus O' X' R' q₀' σ (ω, ρ)).encard = (endSetMinus O X R q₀ (!σ) (Hc ω, Hs ρ)).encard := by
  exact Wired.F570 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀ Hv hHv Hr hHr Hc hHc Hs hHs J' hJ'l hJ'r C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm hX' hR' hX'eq hR'eq hq₀'

/-- **The measure identities of the reflected data**. For the data of `ae_encard_endSet_reflected` and `Q₀' = Φ_* Q₀` (`Φ(ω, ρ) = (Hc ω, Hs ρ)`, `hQ₀'`), `Q₀` with `IsPalmMeasure`, `P(A_{H₀}(0)) > 0`: `Q₀'(𝒳_int^{+\prime}) = Q₀(𝒳_int^+)`, `Q₀'(𝒳_int^{-\prime}) = Q₀(𝒳_int^-)` and,
for both signs `σ`, `Q₀'(E_σ^{+\prime}) = Q₀(E_{¬σ}^+)`, `Q₀'(E_σ^{-\prime}) = Q₀(E_{¬σ}^-)`, where `E_σ^± = {z ∈ 𝒳_ext : |ℰ_σ^±(z)| ≥ 2}` and `E_σ^{±\prime}` are those of the transported data. Uses: `palmSpace_intPlusMinus_reflected`, `palmExt_selection_reflected`, `ae_encard_endSet_reflected`, the absolute continuity `π_Ω # Q₀ ≪ P` (from `hQ₀`, `hA`), `hQ₀'`. Proof: as `measure_identities_rotated`: `Φ` is a measurable involution, so `Q₀'(S) = Q₀(Φ⁻¹ S)` for every set `S` (`MeasurableEquiv.map_apply`);
by these three statements the sets `Φ⁻¹ S'` and `S` differ only inside `π_Ω⁻¹ N` for a `P`-null `N` (the identities hold for `ω` and `Hc ω` outside a null event, `Hc Hc = id`, `Hs Hs = id`, `Hc` preserves `P`), which is `Q₀`-null by the absolute continuity (a `P`-null set lies in a Borel `P`-null set `N'`, `Q₀(π_Ω⁻¹ N') = (π_Ω # Q₀)(N') = 0`), so the outer measures agree. -/
theorem measure_identities_reflected (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀)
 (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (Hv : Vertex → Vertex) (hHv : ∀ x, Hv x = (-x.1, x.2))
    (Hr : Ray → Ray) (hHr : ∀ g n, Hr g n = Hv (g n))
    (Hc : Config → Config)
    (hHc : ∀ ω, Hc ω = AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)))
    (Hs : Slope → Slope)
    (hHs : ∀ ρ u, Hs ρ u = ρ (AhlbergHoffman.A2.planeRefl (AhlbergHoffman.A2.planeRot
      (AhlbergHoffman.A2.planeRot u))))
    (J' : Chart) (hJ'l : J'.ρl = Hs J.ρr) (hJ'r : J'.ρr = Hs J.ρl)
    (C' : Canon) (hC'G : ∀ r ω x, C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x)))
    (hC'B : ∀ r ω x y, C'.B r ω x y = C.B (Hs r) (Hc ω) (Hv x) (Hv y))
    (O' : OneSided) (hO'Gp : ∀ ρ ω x, O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gm : ∀ ρ ω x, O'.Gm ρ ω x = Hr (O.Gp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bp : ∀ ρ ω x y, O'.Bp ρ ω x y = O.Bm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bm : ∀ ρ ω x y, O'.Bm ρ ω x y = O.Bp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Gnp : ∀ ρ ω x, O'.Gnp ρ ω x = Hr (O.Gnm (Hs ρ) (Hc ω) (Hv x)))
    (hO'Gnm : ∀ ρ ω x, O'.Gnm ρ ω x = Hr (O.Gnp (Hs ρ) (Hc ω) (Hv x)))
    (hO'Bnp : ∀ ρ ω x y, O'.Bnp ρ ω x y = O.Bnm (Hs ρ) (Hc ω) (Hv x) (Hv y))
    (hO'Bnm : ∀ ρ ω x y, O'.Bnm ρ ω x y = O.Bnp (Hs ρ) (Hc ω) (Hv x) (Hv y))
    {X' : Config → Slope → ℤ → Vertex} (hX' : IsSiteData μ C' J' t₀ (H₀ : ℝ) X')
    {R' : Config × Slope → Config × Slope} (hR' : IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R')
    (hX'eq : ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C' J' t₀ (H₀ : ℝ) →
      ∀ m : ℤ, X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m)))
    (hR'eq : ∀ (ω : Config) (ρ : Slope),
      R' (ω, ρ) = (latticeShift (Hv (X (Hc ω) (Hs ρ) 1)) ω, ρ))
    {q₀' : Config × Slope → ℤ → Vertex} (hq₀' : q₀' = fun z n => Hv (q₀ (Hc z.1, Hs z.2) n))
    {Q₀' : Measure (Config × Slope)}
    (hQ₀' : Q₀' = Measure.map (fun z : Config × Slope => (Hc z.1, Hs z.2)) Q₀) :
    Q₀' (palmIntPlus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
    Q₀' (palmIntMinus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ (!σ) z).encard}) ∧
    (∀ σ : Bool,
      Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
        Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ (!σ) z).encard}) := by
  exact Wired.F571 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀ Hv hHv Hr hHr Hc hHc Hs hHs J' hJ'l hJ'r C' hC'G hC'B O' hO'Gp hO'Gm hO'Bp hO'Bm hO'Gnp hO'Gnm hO'Bnp hO'Bnm hX' hR' hX'eq hR'eq hq₀' hQ₀'

/-- **The horizontal reflection of the Palm data**. For the Palm data and a selection `q₀`
there are reflected data: a chart `J'` (`IsChart P μ Q J'`, the horizontal reflection of `J`) and canonical family `C'`, one-sided objects `O'`, sites `X'`, inverse `R'`, measure `Q₀'`,
selection `q₀'`, all with the specifications for `(C', J')`, `P(A'_{H₀}(0)) > 0`, such that `Q₀'(𝒳_int^{+\prime}) = Q₀(𝒳_int^+)`, `Q₀'(𝒳_int^{-\prime}) = Q₀(𝒳_int^-)` and, for both signs `σ`,
`Q₀'(E_σ^{+\prime}) = Q₀(E_{¬σ}^+)`, `Q₀'(E_σ^{-\prime}) = Q₀(E_{¬σ}^-)`. Uses: the reflected chart `J'` and the canonical and one-sided data `C'`, `O'`, with their defining equations, `IsChart`, `IsCanon`, `IsOneSided`; `exists_reflected_sites_inverse` (`X'`, `R'` with `IsSiteData`, `IsPalmInverse` and their defining equations), `isPalmMeasure_map_reflected` (`Q₀' = Φ_* Q₀` with `IsPalmMeasure`, and `P(A'_{H₀}(0)) > 0`), `palmExt_selection_reflected` (`𝒳_ext'` and `IsPalmBigeoSelection` of `q₀'`), `measure_identities_reflected` (the measure identities);
`palmSpace_intPlusMinus_reflected` and `ae_encard_endSet_reflected` enter through those pieces, and the reflection lemmas `reflect_isBigeodesic_busemannLinearTo_iff`, `reflect_slope_correspondence`, `isChart_reflected`, `isCanonicalFamily_reflected`, `ae_isBusemann_reflected`, `reflected_heavy_objects_iff` (the pieces of `exists_reflected_chart`, the reflected chart and canonical data) through the reflected data and `palmSpace_intPlusMinus_reflected`. Proof: let `H(x₁, x₂) = (-x₁, x₂)`, with `Hv`, `Hr`, `Hc ω = reflectConfig (rotateConfig (rotateConfig ω))` (`(Hc ω)_e = ω_{H e}`) and `Hs ρ = ρ ∘ H` as in `reflect_isBigeodesic_busemannLinearTo_iff` (`Hs` is the involution `ρ ↦ ρ ∘ H` of the dual, a continuous linear map constructed here as `rotCLM` is);
`Φ(ω, ρ) = (Hc ω, Hs ρ)` is a measurable involution and `Hc` preserves `P` (`hP.symmetric`, A2 (i)). The reflected data `J'`, `C'`, `O'` satisfy `J'.ρl = Hs J.ρr`, `J'.ρr = Hs J.ρl`, `C'.G r ω x = Hr (C.G (Hs r) (Hc ω) (Hv x))`, `O'.Gp ρ ω x = Hr (O.Gm (Hs ρ) (Hc ω) (Hv x))`, … (`IsChart`, `IsCanon`, `IsOneSided`); `exists_reflected_sites_inverse` gives `X'`, `R'` (almost surely `X' ω ρ m = Hv (X (Hc ω) (Hs ρ) (-m))` on `𝒳'`, and `R' = Φ T Φ`);
`Q₀' := Φ_* Q₀` (`isPalmMeasure_map_reflected`) and `q₀'(z)_n := Hv (q₀(Φ z)_n)` (`palmExt_selection_reflected`: `IsPalmBigeoSelection`). `measure_identities_reflected` applies to exactly these data (its hypotheses are the specifications and defining equations just obtained, `hA`, `hQ₀`, `hq₀`) and gives the four identities `Q₀'(𝒳_int^{±\prime}) = Q₀(𝒳_int^±)`, `Q₀'(E_σ^{+\prime}) = Q₀(E_{¬σ}^+)`, `Q₀'(E_σ^{-\prime}) = Q₀(E_{¬σ}^-)`, which are the last four conjuncts.
The transport of the geometry (`palmSpace_intPlusMinus_reflected`), the orbit relation and the end sets (`palmExt_selection_reflected`, `ae_encard_endSet_reflected`) are inside the proofs of the pieces. -/
theorem exists_reflected_palmData (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∃ (J' : Chart) (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
      (q₀' : Config × Slope → ℤ → Vertex),
      IsChart P μ Q J' ∧ IsCanon P C' ∧ IsOneSided P μ Q J' C' O' ∧
      0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ) Q₀' ∧
      IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀' ∧
      Q₀' (palmIntPlus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∧
      Q₀' (palmIntMinus μ C' J' t₀ (H₀ : ℝ) O') = Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetPlus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetPlus O X R q₀ (!σ) z).encard}) ∧
      (∀ σ : Bool,
        Q₀' {z | z ∈ palmExt μ C' J' t₀ (H₀ : ℝ) O' X' R' ∧ 2 ≤ (endSetMinus O' X' R' q₀' σ z).encard} =
          Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧ 2 ≤ (endSetMinus O X R q₀ (!σ) z).encard}) := by
  exact Wired.F524 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀

/-- **The reduction to `E_+^+`**. For the Palm data, a selection `q₀` and signs `τ, σ`
such that `Q₀{z ∈ 𝒳_ext : |ℰ_σ^τ(z)| ≥ 2} > 0` (`ℰ_σ^τ` is `endSetPlus … σ` for `τ = true` and `endSetMinus … σ` for `τ = false`), there are Palm data `(J', C', O', X', R', Q₀', q₀')` for the
same `P`, `Q` (a chart `J'`, canonical data, … with all specifications and `P(A'_{H₀}(0)) > 0`) such that `Q₀'(E_+^+) > 0` (`palmExtTwoEnds`). Uses: `exists_rotated_palmData` (rotation), `exists_reflected_palmData` (reflection).
Proof: the identity if `(τ, σ) = (+, +)`; the rotation if `(τ, σ) = (-, +)` (`Q₀'(E_+^{+\prime}) = Q₀(E_+^-)`); the reflection if `(τ, σ) = (+, -)`
(`Q₀'(E_+^{+\prime}) = Q₀(E_-^+)`); for `(-, -)` rotate (giving `Q₀'(E_-^{+\prime}) = Q₀(E_-^-)`) and then reflect the rotated data (giving `Q₀''(E_+^{+\prime\prime}) = Q₀'(E_-^{+\prime})`); each step
produces data satisfying the hypotheses of the next. -/
theorem exists_data_palmExtTwoEnds_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀)
    (τ σ : Bool)
    (hpos : 0 < Q₀ {z | z ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R ∧
      2 ≤ (if τ then endSetPlus O X R q₀ σ z else endSetMinus O X R q₀ σ z).encard}) :
    ∃ (J' : Chart) (C' : Canon) (O' : OneSided) (X' : Config → Slope → ℤ → Vertex)
      (R' : Config × Slope → Config × Slope) (Q₀' : Measure (Config × Slope))
      (q₀' : Config × Slope → ℤ → Vertex),
      IsChart P μ Q J' ∧ IsCanon P C' ∧ IsOneSided P μ Q J' C' O' ∧
      0 < P (heavyEventA μ C' J' t₀ (H₀ : ℝ) 0) ∧
      IsSiteData μ C' J' t₀ (H₀ : ℝ) X' ∧ IsPalmInverse P μ C' J' t₀ (H₀ : ℝ) X' R' ∧
      IsPalmMeasure P μ C' J' t₀ (H₀ : ℝ) Q₀' ∧
      IsPalmBigeoSelection P μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀' ∧
      0 < Q₀' (palmExtTwoEnds μ C' J' t₀ (H₀ : ℝ) O' X' R' q₀') := by
  exact Wired.F525 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀ τ σ hpos

/-- **Two sites, a bin and a prefix**. For the Palm data and the selection `q₀`: almost surely,
for every `(ω, ρ) ∈ E_+^+` there are `m₁, m₂ ∈ ℤ` with `σ_{m₁}^+ = σ_{m₂}^+ = +` and `end(G_{ρ+}(x_{m₂})) ≺ end(G_{ρ+}(x_{m₁}))` (`cutLT`), a rational bin `I₀ = (α₀, β₀)_J` with
`Sbi(x_{m₂}; ω) ∩ I₀ = {ρ}` (`bigeoSlopes`; `Sbi(x_{m₂}; ω) ∩ int(J)` is finite), and a finite simple path `P_*` from `x_{m₂}` of length `k₀ ≥ 1`, `P_* = G_{ρ+}(x_{m₂})[0, k₀]`, such
that: `P_* ≠ G_{ρ-}(x_{m₂})[0, k₀]` whenever `G_{ρ+}(x_{m₂}) ≠ G_{ρ-}(x_{m₂})` (`k₀` is past the fork); for every geodesic path `G` from `x_{m₂}` to `x_{m₁}` the last index `i` with
`G_{ρ+}(x_{m₂})_i ∈ V(G)` satisfies `i + 1 < k₀` (`k₀` is larger than `max{i : …} + 1`); `q_{m₂} ∈ Qbi_{x_{m₂},I₀,P_*}(ω)`; and every `q ∈ Qbi_{x_{m₂},I₀,P_*}(ω)` has `q⁺ = G_{ρ+}(x_{m₂})`.
Uses: `ae_palmBigeo_mem_Qbi_exists_sign`, `ae_palmExt_bigeodesics_mem_oneSided`, `exists_last_index_mem_support` (the last index exists for each geodesic), `two_sided_infinite`, `ae_finite_slopesThroughEdge` (`Sbi(x_{m₂}; ω) ∩ int(J)` finite), the smoothness of `ρ`, the nested bins
(`⋂ (q₁, q₂)_J ∩ D = {ρ}` and a bin around `ρ` containing no other slope of a finite set: `r` is injective on `J` (`chartR_strictMonoOn`) and `Q` is accumulated at `ρ ∈ D_sm`), `hP.noTies`. Proof. Sites: `|ℰ_+^+| ≥ 2`
gives sites with `σ^+ = +` and distinct ends `e₁ ≠ e₂` of `G_{ρ+}(x_{m₁}), G_{ρ+}(x_{m₂})`; `≺` is a strict total order on ends (cut order: `PartD.endsLE_or_endsLT`, `PartA.endsCCW_or_endsCCW`, `disjoint_rays_of_cutLT`-type disjointness), so after naming the sites suitably
`e₂ ≺ e₁`. Bin: the finite set `Sbi(x_{m₂}; ω) ∩ int(J)` contains `ρ` (`q_{m₂}` has slope `ρ`), `ρ ∈ D_sm` is accumulated from both sides in `Q ∩ J` (`accumulation_sets`) and `r` is injective (`chartR_strictMonoOn`), so
rational `α₀, β₀ ∈ Q ∩ J` with `r(α₀) < r(ρ) < r(β₀)` exclude the other finitely many slopes. Prefix: the geodesic `G` from `x_{m₂}` to `x_{m₁}` is unique (A2 (iv)) and `G_{ρ+}(x_{m₂})` meets it in finitely
many vertices (`exists_last_index_mem_support`), with last index `i`; choose `k₀ > i + 1` and, if `G_{ρ+}(x_{m₂}) ≠ G_{ρ-}(x_{m₂})`, past their first difference. Then `q_{m₂}⁺ = G_{ρ+}(x_{m₂})` (sign `+`) has prefix `P_*` and slope in `I₀`; if
`q ∈ Qbi_{x_{m₂},I₀,P_*}(ω)` then `ρ(q⁺) ∈ I₀ ∩ Sbi(x_{m₂}; ω) = {ρ}`, so `q⁺ ∈ {G_{ρ±}(x_{m₂})}` by `ae_palmExt_bigeodesics_mem_oneSided` (as `T^{m₂}(ω, ρ) ∈ 𝒳_ext`), and the prefix `P_*` excludes `G_{ρ-}(x_{m₂})`. -/
theorem ae_exists_sites_bin_prefix (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex}
    (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X) {R : Config × Slope → Config × Slope}
    (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExtTwoEnds μ C J t₀ (H₀ : ℝ) O X R q₀ →
      ∃ (m₁ m₂ : ℤ) (α₀ β₀ : Slope) (Pstar : List Vertex),
        IsSignPlus O X R q₀ m₁ true (ω, ρ) ∧ IsSignPlus O X R q₀ m₂ true (ω, ρ) ∧
        cutLT C J ω (X ω ρ m₂) (O.Gp ρ ω (X ω ρ m₂)) (O.Gp ρ ω (X ω ρ m₁)) ∧
        IsRationalBin μ Q J α₀ β₀ ∧ bigeoSlopes ω (X ω ρ m₂) ∩ J.openBin μ α₀ β₀ = {ρ} ∧
        IsSimplePathFrom (X ω ρ m₂) Pstar ∧ 1 ≤ Pstar.length ∧
        Pstar = PartD.pathPrefix (O.Gp ρ ω (X ω ρ m₂)) Pstar.length ∧
        (O.Gp ρ ω (X ω ρ m₂) ≠ O.Gm ρ ω (X ω ρ m₂) →
          Pstar ≠ PartD.pathPrefix (O.Gm ρ ω (X ω ρ m₂)) Pstar.length) ∧
        (∀ G : grid.Walk (X ω ρ m₂) (X ω ρ m₁), G.IsPath → IsGeodesic ω G →
          ∃ i : ℕ, O.Gp ρ ω (X ω ρ m₂) i ∈ G.support ∧
            (∀ j : ℕ, i < j → O.Gp ρ ω (X ω ρ m₂) j ∉ G.support) ∧ i + 1 < Pstar.length) ∧
        palmBigeo X R q₀ m₂ (ω, ρ) ∈ Qbi ω (X ω ρ m₂) (J.openBin μ α₀ β₀) Pstar ∧
        ∀ q ∈ Qbi ω (X ω ρ m₂) (J.openBin μ α₀ β₀) Pstar,
          (fun n : ℕ => q n) = O.Gp ρ ω (X ω ρ m₂) := by
  exact Wired.F526 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀

/-- **The detour cost is finite**. Almost surely, for all `ρ ∈ D ∩ int(J)`, vertices `x₁, x₂` with
`end(G_{ρ+}(x₂)) ≺ end(G_{ρ+}(x₁))`, rational bin `I₀`, simple path `P_*` from `x₂` with `Qbi_{x₂,I₀,P_*}(ω) ≠ ∅`, every element of which has `q⁺ = G_{ρ+}(x₂)`, and such that for every geodesic path
`G` from `x₂` to `x₁` the last index `i` with `G_{ρ+}(x₂)_i ∈ V(G)` has `i + 1 < |P_*|`: `D_max^{+,k₀}(x₂; I₀, P_*; ω) ∈ [0, 4 T_ω(x₁, x₂)]` (`k₀ = |P_*|`, `detourMax` in `EReal`). Uses:
`detourInfty_le_four_mul_passageTime` (`Δ_∞^{+,i+1}(q; ω) ≤ 4 T(x₁, x₂)` for the bigeodesics `q` through `x₂` with `q⁺ = G_{ρ+}(x₂)`), `detourInfty ≥ 0` (so `detourMax ≥ 0` on a nonempty set), the nonnegativity and the monotone limit of the detour costs,
`hP.noTies` (a geodesic from `x₂` to `x₁` exists a.s.). Proof: for `k₀ ≤ k₀'` and `m > k₀'`, `E(q⁺[k₀', m]) ⊆ E(q⁺[k₀, m])`, so every competitor admissible for `Δ_{m,k₀}` is admissible for `Δ_{m,k₀'}`
and `Δ_{m,k₀'} ≤ Δ_{m,k₀}` (the infimum over a larger set); taking `sup_{m > k₀'} ≤ sup_{m > k₀}` (`detourInfty` is the `sup` over `m > k₀`; for `m ≤ k₀'` nothing is added) gives `Δ_∞^{+,k₀'} ≤ Δ_∞^{+,k₀}`. With the
a.s. geodesic `G` from `x₂` to `x₁` and `i + 1 < |P_*| = k₀'`, `detourInfty_le_four_mul_passageTime` (at `k₀ = i + 1`) gives `Δ_∞^{+,k₀'}(q; ω) ≤ 4 T(x₁, x₂)` for every `q ∈ Qbi_{x₂,I₀,P_*}(ω)`; `Δ_∞ ≥ 0`, so every element of the set in the
definition of `detourMax` lies in `[0, 4T]` and the supremum of the nonempty set does too. -/
theorem detourMax_mem_Icc_of_nonCoalescing (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x₁ x₂ : Vertex,
      cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) →
        ∀ (α₀ β₀ : Slope) (Pstar : List Vertex), IsRationalBin μ Q J α₀ β₀ →
          IsSimplePathFrom x₂ Pstar → (Qbi ω x₂ (J.openBin μ α₀ β₀) Pstar).Nonempty →
          (∀ q ∈ Qbi ω x₂ (J.openBin μ α₀ β₀) Pstar, (fun n : ℕ => q n) = O.Gp ρ ω x₂) →
          (∀ G : grid.Walk x₂ x₁, G.IsPath → IsGeodesic ω G →
            ∃ i : ℕ, O.Gp ρ ω x₂ i ∈ G.support ∧ (∀ j : ℕ, i < j → O.Gp ρ ω x₂ j ∉ G.support) ∧
              i + 1 < Pstar.length) →
            0 ≤ detourMax ω x₂ (J.openBin μ α₀ β₀) Pstar ∧
              detourMax ω x₂ (J.openBin μ α₀ β₀) Pstar ≤ ((4 * (passageTime ω x₁ x₂ : ℝ) : ℝ) : EReal) := by
  exact Wired.F527 P hP hμ hQ hC hJ hO

/-- **`Q₀(E_+^+) = 0`**. For the Palm data with `P(A_{H₀}(0)) > 0` and the selection `q₀`: `Q₀(E_+^+) = 0`, i.e. `Q₀{z ∈ 𝒳_ext :
|ℰ_+^+(z)| ≥ 2} = 0` (`palmExtTwoEnds`), unconditionally. Uses: `ae_exists_sites_bin_prefix`, `detourMax_mem_Icc_of_nonCoalescing`, `measure_detourMax_mem_Ico_eq_zero` (`P(D_max^{+,k₀}(x; I₀, P_*; ω) ∈ [0, ∞)) = 0` for every `x`, rational bin, `k₀` and simple
`P_*` from `x`), the absolute continuity `π_Ω # Q₀ ≪ P`, `ρ ∈ D` for the slopes of `𝒳` (which `detourMax_mem_Icc_of_nonCoalescing` needs; `𝒳` does not carry it). Proof: by `ae_exists_sites_bin_prefix` and `detourMax_mem_Icc_of_nonCoalescing`, almost surely every `(ω, ρ) ∈ E_+^+` has some `(x₂, α₀, β₀, P_*)` with `D_max^{+,k₀}(x₂; (α₀, β₀)_J, P_*; ω) ∈ [0, ∞)`, where `(x₂, α₀, β₀, P_*)`
ranges over the countable set `ℤ² × (Q ∩ J)² × List ℤ²`. So `E_+^+ ⊆ (π_Ω⁻¹ N) ∪ ⋃_{tuples} π_Ω⁻¹ {ω : D_max^{tuple}(ω) ∈ [0, ∞)}` with `N` the exceptional `P`-null event; each `P`-null set has `Q₀`-null preimage
(`π_Ω # Q₀ ≪ P`) — the sets `{D_max^{tuple} ∈ [0, ∞)}` are `P`-null by `measure_detourMax_mem_Ico_eq_zero` (null sets are contained in Borel null sets, so absolute continuity applies) — and the countable union is null. -/
theorem measure_palmExtTwoEnds_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    {q₀ : Config × Slope → ℤ → Vertex}
    (hq₀ : IsPalmBigeoSelection P μ C J t₀ (H₀ : ℝ) O X R q₀) :
    Q₀ (palmExtTwoEnds μ C J t₀ (H₀ : ℝ) O X R q₀) = 0 := by
  exact Wired.F528 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hq₀

/-- **Exclusion of the purely extremal Palm regime**. For the Palm data (`H₀ ∈ ℕ`, `H₀ ≥ 1`, `P(A_{H₀}(0)) > 0`, sites `X`, inverse `R`, measure `Q₀`):
`0 < Q₀(𝒳_int^+) ∨ 0 < Q₀(𝒳_int^-)` (equivalently `Q₀(𝒳_int^+ ∪ 𝒳_int^-) > 0`). Uses: `measure_palmExt_compl_eq_zero`, `exists_palmBigeoSelection`, `ae_exists_endSet_encard_two`, `exists_data_palmExtTwoEnds_pos`, `measure_palmExtTwoEnds_eq_zero`, `Q₀(𝒳) > 0`. Proof: suppose both vanish. Then `Q₀(𝒳_int^+ ∪ 𝒳_int^-) = 0`, so
`Q₀(𝒳_ext) = Q₀(𝒳) > 0` (`measure_palmExt_compl_eq_zero`). Take `q₀` (`exists_palmBigeoSelection`). By `ae_exists_endSet_encard_two` every `z ∈ 𝒳_ext` (a.e.) lies in one of the four sets `E_σ^τ = {z ∈ 𝒳_ext : |ℰ_σ^τ(z)| ≥ 2}`, so by subadditivity of the outer
measure `Q₀(E_σ^τ) > 0` for some `(τ, σ)`. `exists_data_palmExtTwoEnds_pos` gives Palm data `(J', C', O', X', R', Q₀', q₀')` with all specifications, `P(A'_{H₀}(0)) > 0` and `Q₀'(E_+^+) > 0`, contradicting `measure_palmExtTwoEnds_eq_zero` applied to the new data. -/
theorem exists_pos_palmIntPlus_or_palmIntMinus (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀) :
    0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O) ∨ 0 < Q₀ (palmIntMinus μ C J t₀ (H₀ : ℝ) O) := by
  exact Wired.F529 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀

/-- **`𝒳_ext` is invariant under `T`, `R` and their powers**. For the Palm data, almost surely, for every `(ω, ρ) ∈ 𝒳_ext` and every `m ∈ ℤ`,
`T^m(ω, ρ) = (θ_{x_m} ω, ρ) ∈ 𝒳_ext` (in particular `T(ω, ρ), R(ω, ρ) ∈ 𝒳_ext`). Uses: the site covariance, the orbit formula, `hX`, `hR`, `hP.ergodic.1`. Proof: by the orbit formula, `zIter (siteShift X) R k (θ_{x_m} ω, ρ) = (θ_{x_k(θ_{x_m} ω, ρ)} θ_{x_m} ω, ρ)`
and `x_k(θ_{x_m} ω, ρ) = x_{m+k} - x_m` (site covariance), so this is `(θ_{x_{m+k}} ω, ρ) = zIter … (m + k) (ω, ρ) ∈ 𝒳 ∖ (𝒳_int^+ ∪ 𝒳_int^-)` by the definition of `palmExt` at the index `m + k`, for all `k`; the a.s. events of
these two statements are shifted by the countably many `θ_{x_m}`. -/
theorem ae_zIter_mem_palmExt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (H₀ : ℕ)
    (hH₀ : 1 ≤ H₀) {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R) :
    ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R → ∀ m : ℤ,
      (latticeShift (X ω ρ m) ω, ρ) ∈ palmExt μ C J t₀ (H₀ : ℝ) O X R := by
  exact Wired.F558 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR

end AhlbergHoffman.A2.PartF
