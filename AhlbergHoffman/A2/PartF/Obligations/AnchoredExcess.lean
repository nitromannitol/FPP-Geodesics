/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartD.Core.Fusion
public import AhlbergHoffman.A2.PartB.Defs
import AhlbergHoffman.A2.PartF.Wired

/-!
# The canonical excess: divergence, monotonicity and single-exception recovery

The canonical excess `F_x^±(γ)`, the `ρ`-admissible cylinders, and the lemma on divergent canonical excess with the
steps of its proof. The lemma has three parts: (i) boundary
divergence, (ii) cylinder supremum divergence, (iii) monotonicity (M) and single-exception recovery (R±). The redraw
arguments of (i) and (ii) (the events `E₀`, `E₁`, the drop inequality, the four applications of (I8)) are stated in
`AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw`.

Conventions. `F_x^+(γ)`, `F_x^-(γ)` are `canonExcessPlus O ω x ρ γ h`, `canonExcessMinus O ω x ρ γ h` (`EReal`-valued, with
the Busemann function `B_γ = PartE.rayBusemann`; `h : γ ∈ rays ω x`); `𝓘_ρ(x)` is `labelRays ω x ρ` (the rays from `x` with
label `ρ`), identified with the end interval `endInterval` by `labelRays_eq_endInterval`; `⪯`, `≺` are `cutLE`, `cutLT`; a
`ρ`-admissible cylinder is `IsAdmissibleCyl`; `Mstar`-anchoring is `IsAnchoredLeft`, `IsAnchoredRight` with
`Ms = Mstar A₀ t₀ γ _` and `A₀ > 6 μ(e₁)`. The almost sure event `Ω₃` of the lemma, a translation-invariant Borel full event, is `∀ᵐ ω ∂P`
(`AhlbergHoffman.A2.PartD.exists_invariant_measurableSet_of_ae` converts). The right-anchored statements
(i)–(ii) are obtained from the left-anchored ones for the reflected chart data (the reflection reduction), and
(iii)(c) is the mirror of (iii)(b) for `F^-`, both stated separately.

Remarks. (1) The defect `Φ_0^+(ω) := sup_{z ∈ V(G_{ρ+}(0))} d_{B_{ρ-}}(0, z)` of the one-sided cocycle `B_{ρ-}` is
compared with the defect `F_0^+(G_{ρ-}(0))` of the Busemann function of the single ray
`G_{ρ-}(0)`. The two are not known to agree at this point: `B_{G_{ρ-}(0)} ≤ B_{ρ-}` (the cocycle is dominated by `T` and tight on the ray), with equality
at `(0, z)` only if `G_{ρ-}(z)` coalesces with `G_{ρ-}(0)`, which is proved only later. The proof of (i) uses
the cocycle version `Φ_0^+` throughout (the drop inequality is computed with `B_s → B_{ρ-}`), and concludes
`F_0^+(G_{ρ-}(0)) = +∞` from `Φ_0^+ = +∞` by `Φ_0^+ ≤ F_0^+(G_{ρ-}(0))`: so only the inequality is needed. `cocycleDefect_le_canonExcessPlus` states it
and the redraw arguments use the cocycle `Φ_0^+`. (2) The proofs of (i) and (ii) check that every anchored
`ρ` arises as `ρ*(w₀, P₂; ω)` for a tuple `(w₀, P₂)` from a countable family (`P₂ = G_{ρ-}(w₀)[0, m₂]`, `m₂` large).
(3) The reflected chart has a different cut ray; the statements of
(i), (ii) do not involve the cut ray (the third clause of admissibility is automatic for cylinders in `𝓘_ρ(x)`), which the
reflection reduction uses (`boundary_divergence_right`, `cylinder_supremum_divergence_right`).

The lemma as a whole is not stated separately: its users cite the parts `boundary_divergence_left`,
`boundary_divergence_right` (i), `cylinder_supremum_divergence_left`, `cylinder_supremum_divergence_right` (ii),
`monotone_and_divergent_at_extremes`, `single_exception_recovery_plus`, `single_exception_recovery_minus` (iii).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The two readings of `𝓘_ρ(x)` agree.** Almost surely, for every `ρ ∈ D ∩ int(J)` and every vertex `x`, the
rays from `x` with label `ρ` (`labelRays ω x ρ`) are exactly the rays of the end interval `[G_{ρ+}(x),
G_{ρ-}(x)]` in the cut order (`endInterval C J O ω x ρ`). Uses: `oneSided_eq_min_max_labelRays` (`G_{ρ+}(x) = min
𝓘_ρ(x)`, `G_{ρ-}(x) = max 𝓘_ρ(x)`), `cutLE_iff_label_mem_closedBin` (`G_β ⪯ g ⪯ G_α ⟺ ρ(g) ∈ D ∩ [α,
β]_J`), `accumulation_sets`, `chartR_strictMonoOn` (`r` strictly increasing on `J`), `AhlbergHoffman.A2.all_rays_busemann_linear`.
Proof: `⊆` is `oneSided_eq_min_max_labelRays`: a ray `g` of label `ρ` satisfies `G_{ρ+}(x) ⪯ g ⪯ G_{ρ-}(x)` and is a ray. For `⊇`, let `g ∈ rays ω
x` with `G_{ρ+}(x) ⪯ g ⪯ G_{ρ-}(x)`; its slope `σ ∈ D` exists by (I7). For `α, β ∈ Q ∩ J` with `r(α) < r(ρ) < r(β)`
one has `G_β ⪯ G_{ρ+} ⪯ g ⪯ G_{ρ-} ⪯ G_α` (monotonicity of `q ↦ G_q` and the definition of `G_{ρ±}` as
limits), so `cutLE_iff_label_mem_closedBin` gives `σ ∈ [α, β]_J`; where `ρ ∉ D_acc^±` the isolated side lies in `Q` (`accumulation_sets`) and `α` or `β` may be
taken equal to `ρ`. Letting `r(α) ↑ r(ρ)`, `r(β) ↓ r(ρ)` gives `r(σ) = r(ρ)`, and `σ = ρ` by `chartR_strictMonoOn` (`r` is injective on
`J`). -/
theorem labelRays_eq_endInterval (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex,
      labelRays ω x ρ = endInterval C J O ω x ρ := by
  exact Wired.F617 P hP hμ hQ hC hJ hO

/-- **Supremum equals limit in the definition of `F_x^±`, and
`F_x^± ≥ 0`.** Almost surely, for every `ρ ∈ D ∩ int(J)`, vertex `x` and ray `γ ∈ 𝓘_ρ(x)`: `F_x^+(γ) ≥ 0` and `F_x^+(γ)
= lim_{m→∞} (B_{ρ+}(x, G_{ρ+}(x)_m) - B_γ(x, G_{ρ+}(x)_m))`, and likewise `F_x^-(γ) ≥ 0` and `F_x^-(γ) = lim_m
(B_{ρ-}(x, G_{ρ-}(x)_m) - B_γ(x, G_{ρ-}(x)_m))` (limits in `[0, ∞]`). Uses: `oneSided_isCalibratedGraph` (`B_{ρ±}(x, z) = T(x, z)`
on `G_{ρ±}(x)`: the rays are tight for their cocycles; cocycles dominated by `T`),
`AhlbergHoffman.A2.PartE.excess_monotone_along_ray_route` (`z ↦ T(x, z) - B_γ(x, z)` is nondecreasing along a geodesic ray
from `x`), `AhlbergHoffman.A2.PartE.tendsto_rayBusemann`. Proof: `B_{ρ±}(x, G_{ρ±}(x)_m) = T(x, G_{ρ±}(x)_m)` by
tightness (`oneSided_isCalibratedGraph`), so each term is the defect `d_{B_γ}(x, G_{ρ±}(x)_m) = T - B_γ`, which is `≥ 0` (`B_γ ≤ T`:
`rayBusemann_le`) and nondecreasing in `m` (`T(x, g_m) - T(z, g_m)` is nondecreasing along the geodesic ray `g =
G_{ρ±}(x)`, `monotone_busemann_seq`, hence so is its negative-difference form `excess_monotone_along_ray_route`). A
nondecreasing sequence in `EReal` converges to its supremum (`tendsto_atTop_iSup`), and the supremum over the range of
the ray is the supremum over `m` (`canonExcessPlus_eq_iSup_nat`). -/
theorem tendsto_canonExcess_defect (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ : Ray) (hγ : γ ∈ labelRays ω x ρ),
      0 ≤ canonExcessPlus O ω x ρ γ hγ.1 ∧
      Tendsto (fun m : ℕ => (((O.Bp ρ ω x (O.Gp ρ ω x m) -
        PartE.rayBusemann ω γ x (O.Gp ρ ω x m) hγ.1 : ℝ)) : EReal)) atTop
        (𝓝 (canonExcessPlus O ω x ρ γ hγ.1)) ∧
      0 ≤ canonExcessMinus O ω x ρ γ hγ.1 ∧
      Tendsto (fun m : ℕ => (((O.Bm ρ ω x (O.Gm ρ ω x m) -
        PartE.rayBusemann ω γ x (O.Gm ρ ω x m) hγ.1 : ℝ)) : EReal)) atTop
        (𝓝 (canonExcessMinus O ω x ρ γ hγ.1)) := by
  exact Wired.F618 P hP hμ hQ hC hJ hO

/-- **The cocycle defect `Φ_0^+` is at most the ray excess
`F_x^+(G_{ρ-}(x))`.** Almost surely, for every `ρ ∈ D ∩ int(J)` and vertex `x`,
`sup_{z ∈ V(G_{ρ+}(x))} (T(x, z) - B_{ρ-}(x, z)) ≤ F_x^+(G_{ρ-}(x))`. Uses: `oneSided_isCalibratedGraph` (`B_{ρ-}` additive,
dominated by `T`, `G_{ρ-}(x)` tight for it), `AhlbergHoffman.R418.isBusemann_abs_le`, `PartE.rayBusemann`. Proof: for
`η = G_{ρ-}(x)` and every `z`, `T(x, η_k) = B_{ρ-}(x, η_k) = B_{ρ-}(x, z) + B_{ρ-}(z, η_k) ≤ B_{ρ-}(x, z) + T(z, η_k)`
(tightness, additivity, domination), so `T(x, η_k) - T(z, η_k) ≤ B_{ρ-}(x, z)` for all `k`, and in the limit `B_η(x,
z) ≤ B_{ρ-}(x, z)`, i.e. `T(x, z) - B_{ρ-}(x, z) ≤ T(x, z) - B_η(x, z) = d_{B_η}(x, z) ≤ F_x^+(η)` for `z ∈
V(G_{ρ+}(x))`. Equality can fail: `B_η(x, z) < B_{ρ-}(x, z)` when `G_{ρ-}(z)` never meets `η`. -/
theorem cocycleDefect_le_canonExcessPlus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ h : O.Gm ρ ω x ∈ rays ω x,
      (⨆ z ∈ Set.range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - O.Bm ρ ω x z : ℝ) : EReal)) ≤
        canonExcessPlus O ω x ρ (O.Gm ρ ω x) h := by
  exact Wired.F619 P hP hμ hQ hC hJ hO

/-- **The four-end step.** Almost surely, for
every `ρ ∈ D ∩ int(J)`, vertex `x`, rays `γ ⪯ γ'` in `𝓘_ρ(x)` with `γ ≠ γ'` and `γ ≠ G_{ρ+}(x)`, and every `z ∈
V(G_{ρ+}(x))`: `(B_{ρ+} - B_{γ'})(x, z) ≥ min((B_{ρ+} - B_γ)(x, z), (B_{ρ+} - B_{r⋆})(x, z))`, with `B_γ` the Busemann
function of the ray and `B_{r⋆}` the cocycle of `G_{r⋆}`. Uses: `oneSided_eq_min_max_labelRays` (`G_{ρ+}(x) ⪯ γ ⪯ γ' ⪯ G_{ρ-}(x)`),
`cutOrder_chain` (`Γ⋆ ≺ G_{ρ+}`: `r⋆ ∉ J`), `AhlbergHoffman.A2.PartA.not_busemann_alternate` (with `PartA.endsCCW_or_endsCCW`
and `EndsCCW.rotate` for the second phase),
the analogous four-ray comparison for gap rays, `PartE.rayBusemann_le`.
Proof: `γ ≠ γ'` are rays from `x`, so their ends differ and `γ ≺ γ'`; `G_{ρ+}(x) ≺ γ` since `G_{ρ+}(x) ⪯ γ`
(`oneSided_eq_min_max_labelRays`) and
`γ ≠ G_{ρ+}(x)`; `Γ⋆ ≺ G_{ρ+}(x)` because the slope `ρ` of `G_{ρ+}(x)` is not `r⋆`. Hence `(G_{ρ+}(x), γ, γ',
G_{r⋆}(x))` is in strict counterclockwise cyclic order. For `z ∈ V(G_{ρ+}(x))`, `B_{γ'}(x, z) ≤ T(x, z) = B_{ρ+}(x,
z)`, so `min(B_{ρ+}, B_{γ'})(x, z) = B_{γ'}(x, z)`; four-end nonalternation forbids `min(B_{ρ+}, B_{γ'}) >
max(B_γ, B_{r⋆})`, so `B_{γ'}(x, z) ≤ max(B_γ(x, z), B_{r⋆}(x, z))`, which is the displayed inequality after
subtracting from `B_{ρ+}(x, z)`. -/
theorem fourEnd_busemann_inequality (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' → γ ≠ γ' →
        γ ≠ O.Gp ρ ω x → ∀ z ∈ Set.range (O.Gp ρ ω x),
          min (O.Bp ρ ω x z - PartE.rayBusemann ω γ x z hγ.1) (O.Bp ρ ω x z - C.B J.rStar ω x z) ≤
            O.Bp ρ ω x z - PartE.rayBusemann ω γ' x z hγ'.1 := by
  exact Wired.F620 P hP hμ hQ hC hJ hO

/-- **(iii)(a), the four-end step at the `-` end**, the mirror
of `fourEnd_busemann_inequality`, which treats the `+` end. Almost surely, for every `ρ ∈ D ∩ int(J)`, vertex `x`, rays `γ ⪯ γ'` in `𝓘_ρ(x)` with `γ ≠ γ'` and
`γ' ≠ G_{ρ-}(x)`, and every `z ∈ V(G_{ρ-}(x))`: `(B_{ρ-} - B_γ)(x, z) ≥ min((B_{ρ-} - B_{γ'})(x, z), (B_{ρ-} -
B_{r⋆})(x, z))`, with `B_γ` the Busemann function of the ray and `B_{r⋆}` the cocycle of `G_{r⋆}`. Uses:
`oneSided_eq_min_max_labelRays` (`G_{ρ+}(x) ⪯ γ ⪯ γ' ⪯ G_{ρ-}(x)`), `cutOrder_chain` (`Γ⋆ ≺ G_{ρ+}`: `r⋆ ∉ J`),
`oneSided_isCalibratedGraph` (`B_{ρ-}(x, z) = T(x, z)` on
`G_{ρ-}(x)`), `AhlbergHoffman.A2.PartA.not_busemann_alternate` (with `PartA.endsCCW_or_endsCCW` and
`EndsCCW.rotate`), `PartE.rayBusemann_le`. Proof: the proof of `fourEnd_busemann_inequality` with the ends exchanged. `γ ≠ γ'` are
rays from `x`, so their ends differ and `γ ≺ γ'`; `γ' ≺ G_{ρ-}(x)` since `γ' ⪯ G_{ρ-}(x)` (`oneSided_eq_min_max_labelRays`) and `γ' ≠ G_{ρ-}(x)`;
`Γ⋆` is the minimum of the cut order and differs from the end of `G_{ρ-}(x)` (its slope `ρ` is not `r⋆`). Hence `(γ,
γ', G_{ρ-}(x), G_{r⋆}(x))` is in strict counterclockwise cyclic order. For `z ∈ V(G_{ρ-}(x))`, `B_γ(x, z) ≤ T(x, z) =
B_{ρ-}(x, z)`, so `min(B_γ, B_{ρ-})(x, z) = B_γ(x, z)`; four-end nonalternation (I2) forbids `min(B_γ, B_{ρ-}) >
max(B_{γ'}, B_{r⋆})`, so `B_γ(x, z) ≤ max(B_{γ'}(x, z), B_{r⋆}(x, z))`, which is the displayed inequality after
subtracting from `B_{ρ-}(x, z)`. -/
theorem fourEnd_busemann_inequality_minus (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' → γ ≠ γ' →
        γ' ≠ O.Gm ρ ω x → ∀ z ∈ Set.range (O.Gm ρ ω x),
          min (O.Bm ρ ω x z - PartE.rayBusemann ω γ' x z hγ'.1) (O.Bm ρ ω x z - C.B J.rStar ω x z) ≤
            O.Bm ρ ω x z - PartE.rayBusemann ω γ x z hγ.1 := by
  exact Wired.F699 P hP hμ hQ hC hJ hO

/-- **(iii)(a), divergence from the cut ray.** Almost surely, for every `ρ ∈ D_sm ∩ int(J)` and vertex `x`, `(B_{ρ+} - B_{r⋆})(x, z) →
+∞` as `z → ∞` along `G_{ρ+}(x)`, and `(B_{ρ-} - B_{r⋆})(x, z) → +∞` along `G_{ρ-}(x)`.
Uses: the definition of `D_sm` (for `ρ ∈ D_sm`,
`S_ρ = {u_ρ}` and `Dir(G_{ρ±}(x)) = {u_ρ}`), (C1) (`u_ρ ∉ S_{r⋆}`), (I1) (`T(x, z) = μ(z) + o(|z|)`),
`B_{r⋆}(x, z) = r⋆(z) + o(|z|)`, `oneSided_isCalibratedGraph` (`B_{ρ±}(x, z) = T(x, z)` on `G_{ρ±}(x)`). Proof: on `G_{ρ±}(x)`, `B_{ρ±}(x, z)
= T(x, z) = μ(z) + o(|z|)` and `B_{r⋆}(x, z) = r⋆(z) + o(|z|)`; `z/|z| → u_ρ` (`Dir = {u_ρ}`, compactness of the
circle) and `ρ(u_ρ) = μ(u_ρ) > r⋆(u_ρ)` because `u_ρ ∉ S_{r⋆}` (a supporting functional satisfies `r⋆ ≤ μ`, with
equality exactly on `S_{r⋆}`), so `(B_{ρ±} - B_{r⋆})(x, z) = (μ(u_ρ) - r⋆(u_ρ)) |z| + o(|z|) → +∞`, and `|G_{ρ±}(x)_m|
→ ∞` (the ray is injective, balls are finite). -/
theorem tendsto_oneSided_sub_rStar (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex,
      Tendsto (fun m : ℕ => O.Bp ρ ω x (O.Gp ρ ω x m) - C.B J.rStar ω x (O.Gp ρ ω x m)) atTop atTop ∧
      Tendsto (fun m : ℕ => O.Bm ρ ω x (O.Gm ρ ω x m) - C.B J.rStar ω x (O.Gm ρ ω x m)) atTop atTop := by
  exact Wired.F621 P hP hμ hQ hC hJ hO

/-- **(iii)(a), monotonicity of `F^+`.** Almost
surely, for every `ρ ∈ D_sm ∩ int(J)`, vertex `x` and rays `γ ⪯ γ'` in `𝓘_ρ(x)`, `F_x^+(γ) ≤ F_x^+(γ')`. Uses:
`fourEnd_busemann_inequality` (the four-end inequality for `γ ≠ γ'`, `γ ≠ G_{ρ+}(x)`), `tendsto_oneSided_sub_rStar`
(`(B_{ρ+} - B_{r⋆})(x, z) → +∞`), `tendsto_canonExcess_defect`
(`F^+` is the limit along `G_{ρ+}(x)`). Proof: if `γ = γ'` there is nothing to show; if `γ = G_{ρ+}(x)` then `F_x^+(γ)
= 0 ≤ F_x^+(γ')` (`B_{ρ+} = B_{G_{ρ+}(x)}` at `(x, z)` for `z` on its own ray: `T(x, z) - B_γ(x, z) = 0` by tightness,
and `F^+ ≥ 0`, `tendsto_canonExcess_defect`). Otherwise, for `z = G_{ρ+}(x)_m`, `fourEnd_busemann_inequality` gives `(B_{ρ+} - B_{γ'})(x, z) ≥ min((B_{ρ+} - B_γ)(x,
z), (B_{ρ+} - B_{r⋆})(x, z))`; the left side is the `m`-th term of `F^+(γ')` and the first argument of the minimum
that of `F^+(γ)`; the second argument tends to `+∞` (`tendsto_oneSided_sub_rStar`), so in the limit `m → ∞` (`tendsto_canonExcess_defect`) `F^+(γ') ≥ min(F^+(γ), +∞)
= F^+(γ)`. -/
theorem canonExcessPlus_mono (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' →
        canonExcessPlus O ω x ρ γ hγ.1 ≤ canonExcessPlus O ω x ρ γ' hγ'.1 := by
  exact Wired.F622 P hP hμ hQ hC hJ hO

/-- **(iii)(a), the `F^-` inequality.** Almost surely, for every `ρ ∈ D_sm ∩ int(J)`, vertex `x` and rays `γ ⪯ γ'` in `𝓘_ρ(x)`, `F_x^-(γ) ≥ F_x^-(γ')`.
Uses: `tendsto_canonExcess_defect` (`F^-` is the limit along `G_{ρ-}(x)`), `tendsto_oneSided_sub_rStar`
(`(B_{ρ-} - B_{r⋆})(x, z) → +∞` along `G_{ρ-}(x)`),
`oneSided_eq_min_max_labelRays`, `cutOrder_chain`, `AhlbergHoffman.A2.PartA.not_busemann_alternate` with `PartA.endsCCW_or_endsCCW` (the second phase of the
four-end statement). Proof: if `γ = γ'` or `γ' = G_{ρ-}(x)` (where `F_x^-(G_{ρ-}(x)) = 0`) the inequality is
immediate. Otherwise `G_{ρ+}(x) ⪯ γ ≺ γ' ≺ G_{ρ-}(x) ≺ …` and `(G_{ρ-}(x), G_{r⋆}(x), γ, γ')` is in strict
counterclockwise cyclic order (the cut `Γ⋆` is the minimum, and `G_{ρ-}(x) ≺ γ'` is the largest of the four slopes'
ends, so after `G_{ρ-}` the cycle passes through `Γ⋆ = G_{r⋆}`, then `γ`, `γ'`). For `z ∈ V(G_{ρ-}(x))`, `B_γ(x, z) ≤
T(x, z) = B_{ρ-}(x, z)` and four-end nonalternation (second phase) gives `(B_{ρ-} - B_γ)(x, z) ≥ min((B_{ρ-} -
B_{γ'})(x, z), (B_{ρ-} - B_{r⋆})(x, z))`; letting `z → G_{ρ-}(x)` with `tendsto_oneSided_sub_rStar`, `tendsto_canonExcess_defect` gives `F^-(γ) ≥ F^-(γ')`. -/
theorem canonExcessMinus_anti (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex, ∀ (γ γ' : Ray)
      (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' →
        canonExcessMinus O ω x ρ γ' hγ'.1 ≤ canonExcessMinus O ω x ρ γ hγ.1 := by
  exact Wired.F623 P hP hμ hQ hC hJ hO

/-- **(iii)(a): (M) and divergence at the cylinder extremes.** Almost surely, for every `ρ ∈ D_sm ∩ int(J)` and vertex `x`: for rays `γ ⪯ γ'` in `𝓘_ρ(x)`,
`F_x^+(γ) ≤ F_x^+(γ')` and `F_x^-(γ) ≥ F_x^-(γ')`; and for every `ρ`-admissible cylinder `C = Cyl_x(P₁; ω)` at `x`, if
`ρ` is anchored on the left at `x` then `F_x^+(max_⪯ C) = +∞`, and if `ρ` is anchored on the right at `x` then
`F_x^-(min_⪯ C) = +∞`. Uses: `canonExcessPlus_mono`, `canonExcessMinus_anti` (the two monotonicities), `cylinder_supremum_divergence_left`,
`cylinder_supremum_divergence_right` (`sup_{γ ∈ C} F_x^± = +∞`, part (ii)), `labelRays_eq_endInterval`. Proof: the first
part is `canonExcessPlus_mono` and `canonExcessMinus_anti`. For the second, `F_x^+(max_⪯ C) ≥ sup_{γ ∈ C} F_x^+(γ)`
since every `γ ∈ C` has `γ ⪯ max_⪯ C` (`canonExcessPlus_mono`, the rays of `C` lie in `𝓘_ρ(x)` by admissibility), and the supremum is
`+∞` by `cylinder_supremum_divergence_left`; symmetrically `F_x^-(min_⪯ C) ≥ sup_{γ ∈ C} F_x^-(γ) = +∞` by
`canonExcessMinus_anti` and `cylinder_supremum_divergence_right`. -/
theorem monotone_and_divergent_at_extremes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ smoothSlopes μ (slopeSet P) Q, ρ ∈ J.int μ → ∀ x : Vertex,
      (∀ (γ γ' : Ray) (hγ : γ ∈ labelRays ω x ρ) (hγ' : γ' ∈ labelRays ω x ρ), cutLE C J ω x γ γ' →
        canonExcessPlus O ω x ρ γ hγ.1 ≤ canonExcessPlus O ω x ρ γ' hγ'.1 ∧
          canonExcessMinus O ω x ρ γ' hγ'.1 ≤ canonExcessMinus O ω x ρ γ hγ.1) ∧
      ∀ P₁ : List Vertex, IsAdmissibleCyl C J O ω x ρ P₁ →
        (IsAnchoredLeft P μ J O Ms ω x ρ → ∀ γ, IsCutMax C J ω x (PartD.cyl ω x P₁) γ →
          ∀ h : γ ∈ rays ω x, canonExcessPlus O ω x ρ γ h = ⊤) ∧
        (IsAnchoredRight P μ J O Ms ω x ρ → ∀ γ, IsCutMin C J ω x (PartD.cyl ω x P₁) γ →
          ∀ h : γ ∈ rays ω x, canonExcessMinus O ω x ρ γ h = ⊤) := by
  exact Wired.F624 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(iii)(b), the exceptional ray is the immediate
successor.** Almost surely, for every `ρ ∈ D_sm ∩ int(J)` anchored on the left at `x` and every `h ∈ 𝓘_ρ(x)` with
`G_{ρ+}(x) ≺ h ≺ G_{ρ-}(x)` and `F_x^+(h) < ∞`, no ray `w ∈ Tree_x(ω)` satisfies `G_{ρ+}(x) ≺ w ≺ h`. Uses:
`monotone_and_divergent_at_extremes` (`F^+(max C) = +∞` for admissible `C` and monotonicity), the order-convexity of
cut-avoiding cylinders, `labelRays_eq_endInterval`. Proof: suppose `w ∈ rays ω x` with `G_{ρ+}(x) ≺ w ≺ h`. Choose `m ≥ 1` strictly past the
forks of `w` with `G_{ρ+}(x)`, `h`, `G_{ρ-}(x)`, `G_{r⋆}(x)`; then `C := Cyl_x(w[0, m]; ω)` is order-convex and
contains `w` but none of the four rays, so `C ⊆ (G_{ρ+}(x), h) ⊆ 𝓘_ρ(x)` and `w[0, m] ∉ {G_{ρ±}(x)[0, m], G_{r⋆}(x)[0,
m]}`; thus `C` is `ρ`-admissible with `max_⪯ C ≺ h`. By (iii)(a), `F^+(h) ≥ F^+(max_⪯ C) = +∞`, contradicting `F^+(h)
< ∞`. -/
theorem no_ray_between_of_finite_excess (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredLeft P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessPlus O ω x ρ h hh.1 ≠ ⊤ →
          ∀ w ∈ rays ω x, ¬ (cutLT C J ω x (O.Gp ρ ω x) w ∧ cutLT C J ω x w h) := by
  exact Wired.F625 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(iii)(b), the exceptional ray is a limit from
above.** Under the hypotheses of `no_ray_between_of_finite_excess`, for every `m ≥ 1` there is `w ∈ Cyl_x(h[0, m]; ω) ∩ 𝓘_ρ(x)` with `h ≺ w`.
Uses: `monotone_and_divergent_at_extremes`, `labelRays_eq_endInterval`, the order-convexity of cut-avoiding cylinders.
Proof: if for some `m₀` no such `w` exists, take `m ≥ m₀`
strictly past the forks of `h` with `G_{ρ+}(x)`, `G_{ρ-}(x)`, `G_{r⋆}(x)`. Then `C := Cyl_x(h[0, m]; ω)` is
order-convex, contains `h` but neither `G_{ρ+}(x)` nor `G_{ρ-}(x)` (which flank `h`), so `C ⊆ (G_{ρ+}(x), G_{ρ-}(x)) ⊆
𝓘_ρ(x)` and `C` is `ρ`-admissible; `C ⊆ Cyl_x(h[0, m₀]; ω)` has no ray of `𝓘_ρ(x)` above `h`, so `max_⪯ C = h`, and
(iii)(a) gives `F^+(h) = F^+(max_⪯ C) = +∞`, a contradiction. -/
theorem exists_ray_above_of_finite_excess (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredLeft P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessPlus O ω x ρ h hh.1 ≠ ⊤ →
          ∀ m : ℕ, 1 ≤ m → ∃ w ∈ PartD.cyl ω x (PartD.pathPrefix h m) ∩ labelRays ω x ρ,
            cutLT C J ω x h w := by
  exact Wired.F626 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(iii)(b), single-exception recovery (R+).**
Almost surely, for every `ρ ∈ D_sm ∩ int(J)` anchored on the left at `x` and every `h ∈ 𝓘_ρ(x)` with `G_{ρ+}(x) ≺ h ≺
G_{ρ-}(x)` and `F_x^+(h) < ∞` (so `F_x^+(h) = +∞` for every such `h` except possibly one): `h` is the immediate
`≺`-successor of `G_{ρ+}(x)` in `Tree_x(ω)` (no ray `w` has `G_{ρ+}(x) ≺ w ≺ h`) and a limit from above in `𝓘_ρ(x)`
(for every `m ≥ 1` some `w ∈ Cyl_x(h[0, m]; ω) ∩ 𝓘_ρ(x)` has `h ≺ w`). Uses: `no_ray_between_of_finite_excess`, `exists_ray_above_of_finite_excess`. Proof: the two
conclusions are `no_ray_between_of_finite_excess` and `exists_ray_above_of_finite_excess`; uniqueness of the exceptional ray at `x` follows from the immediate-successor property
(two rays that are both immediate successors of `G_{ρ+}(x)` coincide, as `≺` is a total strict order on ends and rays
from `x` are determined by their ends). -/
theorem single_exception_recovery_plus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredLeft P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessPlus O ω x ρ h hh.1 ≠ ⊤ →
          (∀ w ∈ rays ω x, ¬ (cutLT C J ω x (O.Gp ρ ω x) w ∧ cutLT C J ω x w h)) ∧
          ∀ m : ℕ, 1 ≤ m → ∃ w ∈ PartD.cyl ω x (PartD.pathPrefix h m) ∩ labelRays ω x ρ,
            cutLT C J ω x h w := by
  exact Wired.F627 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(iii)(c), single-exception recovery (R-).**
Almost surely, for every `ρ ∈ D_sm ∩ int(J)` anchored on the right at `x` and every `h ∈ 𝓘_ρ(x)` with `G_{ρ+}(x) ≺ h ≺
G_{ρ-}(x)` and `F_x^-(h) < ∞`: `h` is the immediate `≺`-predecessor of `G_{ρ-}(x)` in `Tree_x(ω)` (no ray `w` has `h ≺
w ≺ G_{ρ-}(x)`) and a limit from below in `𝓘_ρ(x)` (for every `m ≥ 1` some `w ∈ Cyl_x(h[0, m]; ω) ∩ 𝓘_ρ(x)` has `w ≺
h`). Uses: `monotone_and_divergent_at_extremes` (`F^-(min C) = +∞` for right-anchored admissible `C`), `canonExcessMinus_anti`
(`F^-` is nonincreasing), `labelRays_eq_endInterval`, the order-convexity of cut-avoiding cylinders. Proof: the mirror of (b) with the order reversed, `F^+` replaced by `F^-`, `max` by
`min` and `G_{ρ+}` by `G_{ρ-}` (no reflection is needed, since (iii)(a) and (ii) are already stated for both sides).
If `w` with `h ≺ w ≺ G_{ρ-}(x)` existed, a cylinder `C = Cyl_x(w[0, m]; ω)` with `m` past the forks of `w` with
`G_{ρ±}(x)`, `h`, `G_{r⋆}(x)` is order-convex, `ρ`-admissible, contained in `(h, G_{ρ-}(x))`, so `min_⪯ C ≻ h` and
`F^-(h) ≥ F^-(min_⪯ C) = +∞` by `canonExcessMinus_anti` and `monotone_and_divergent_at_extremes`, a contradiction. If for some `m₀` no `w ∈ Cyl_x(h[0, m₀]; ω) ∩ 𝓘_ρ(x)`
has `w ≺ h`, a cylinder `C = Cyl_x(h[0, m]; ω)`, `m ≥ m₀` past the forks, is `ρ`-admissible with `min_⪯ C = h`, again
forcing `F^-(h) = +∞`. -/
theorem single_exception_recovery_minus (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ smoothSlopes μ (slopeSet P) Q → ρ ∈ J.int μ →
      IsAnchoredRight P μ J O Ms ω x ρ →
      ∀ (h : Ray) (hh : h ∈ labelRays ω x ρ), cutLT C J ω x (O.Gp ρ ω x) h →
        cutLT C J ω x h (O.Gm ρ ω x) → canonExcessMinus O ω x ρ h hh.1 ≠ ⊤ →
          (∀ w ∈ rays ω x, ¬ (cutLT C J ω x h w ∧ cutLT C J ω x w (O.Gm ρ ω x))) ∧
          ∀ m : ℕ, 1 ≤ m → ∃ w ∈ PartD.cyl ω x (PartD.pathPrefix h m) ∩ labelRays ω x ρ,
            cutLT C J ω x w h := by
  exact Wired.F628 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(i), left anchoring (boundary divergence).** Almost surely, for every vertex `x` and slope `ρ` anchored on the left at
`x` with `G_{ρ+}(x) ≠ G_{ρ-}(x)`, `F_x^+(G_{ρ-}(x)) = +∞`. Uses: the Borel measurability of `E₀`, the drop
inequality, the nullity of the three regimes of `Φ_0^+` (by (I8)), `cocycleDefect_le_canonExcessPlus` (`Φ_0^+ ≤
F_0^+(G_{ρ-}(0))`), the recovery of `ρ` by `ρ*` for `P₂ = G_{ρ-}(w₀)[0, m₂]`, `m₂` large, the fact that anchored slopes lie in `D_sm
∩ int(J)`, the covariance of `O` under `latticeShift` and `hP.ergodic.1` (translation invariance). Proof: the
statement at `x` is the statement at `0` for `θ_x ω` (covariance of `O` under `latticeShift`, `P`-invariance), and
there are countably many `x`; so take `x = 0`. Suppose, for a configuration in the intersection of the full events of
the results used, that `ρ` is left-anchored at `0`, `G_{ρ+}(0) ≠ G_{ρ-}(0)` and `F_0^+(G_{ρ-}(0)) < ∞`. Take `w₀`
from the anchoring (jump `> 2 M_*` at `(w₀, 0)`), `m₂` large and `P₂ = G_{ρ-}(w₀)[0, m₂]`: then `ρ*(w₀, P₂;
ω) = ρ`. Take `m₁` so that `P₊ = G_{ρ+}(0)[0, m₁] ≠ P₋ = G_{ρ-}(0)[0, m₁]` (distinct rays). Then `ω ∈ E₀(w₀, P₂, P₊,
P₋)` and `Φ_0^+(ω) ≤ F_0^+(G_{ρ-}(0)) < ∞` (`cocycleDefect_le_canonExcessPlus`); the three regimes cover `[0, ∞)`: `[j δ₀/8, (j+1) δ₀/8)` with `j ≥
2` cover `[δ₀/4, ∞)`, the dyadic windows `[2^{-k-1}, 2^{-k})`, `2^{-k} ≤ δ₀` cover `(0, δ₀/2)`, and
`{0}` is the third regime. So `ω` lies in one of countably many null events indexed by `(w₀, P₂, P₊, P₋, j or k)`, which are
removed from the full event. -/
theorem boundary_divergence_left (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredLeft P μ J O Ms ω x ρ →
      O.Gp ρ ω x ≠ O.Gm ρ ω x → ∀ h : O.Gm ρ ω x ∈ rays ω x,
        canonExcessPlus O ω x ρ (O.Gm ρ ω x) h = ⊤ := by
  exact Wired.F629 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(i), right anchoring.** Almost surely, for every vertex `x` and slope `ρ` anchored on the right at `x` with `G_{ρ+}(x) ≠
G_{ρ-}(x)`, `F_x^-(G_{ρ+}(x)) = +∞`. Uses: `boundary_divergence_left` (for arbitrary chart data, here the reflected
data), the reflected chart, canonical data and one-sided objects, the fact that right anchoring is left anchoring of
the reflection, `hP.symmetric` (`P ∘ Hc⁻¹ = P`). Proof: apply `boundary_divergence_left` to the reflected data `(J', C', O')` (valid for
every `IsChart`, `IsCanon`, `IsOneSided` data) at `Hc ω`, `Hx`, `Hρ`: left anchoring of `Hρ` at `Hx` is
right anchoring of `ρ` at `x`, and `G'_{Hρ+}(Hx; Hω) = H G_{ρ-}(x; ω) ≠ H G_{ρ+}(x; ω) = G'_{Hρ-}(Hx; Hω)`. So
`F'^+_{Hx}(G'_{Hρ-}(Hx)) = +∞`; as `H` is an isometry of the passage metric, `F'^+_{Hx}(G'_{Hρ-}(Hx; Hω)) = sup_{z ∈
V(H G_{ρ-}(x))} d_{B_{H G_{ρ+}(x)}}(Hx, z) = F_x^-(G_{ρ+}(x); ω)` (the defects are transported by `H`). The almost
sure event is transported by `Hc` (`P`-invariant). -/
theorem boundary_divergence_right (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredRight P μ J O Ms ω x ρ →
      O.Gp ρ ω x ≠ O.Gm ρ ω x → ∀ h : O.Gp ρ ω x ∈ rays ω x,
        canonExcessMinus O ω x ρ (O.Gp ρ ω x) h = ⊤ := by
  exact Wired.F630 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(ii), left anchoring (cylinder supremum divergence (C+)).** Almost surely, for every vertex `x`, slope `ρ` anchored on
the left at `x` and `ρ`-admissible cylinder `C = Cyl_x(P₁; ω)` at `x`, `sup_{γ ∈ C} F_x^+(γ) = +∞`. Uses:
the Borel measurability of `E₁` and `Φ_{0,P₁}^+`, the lowering step, the application of (I8): `P(E₁ ∩ {r₀ ≤ Φ_{0,P₁}^+ ≤
r₀ + δ₀/2}) = 0`, the recovery of `ρ` by `ρ*`, the fact that anchored slopes lie in `D_sm ∩ int(J)`, `labelRays_eq_endInterval`
(`C ⊆ 𝓘_ρ(x)` is `C ⊆ [G_{ρ+}(x), G_{ρ-}(x)]`), the covariance of `O`.
Proof: reduce to `x = 0` by covariance and countability of `x`, `P₁`. Suppose `ρ` is left-anchored at `0`, `C =
Cyl_0(P₁; ω)` is `ρ`-admissible and `Φ_{0,P₁}^+ = sup_{γ ∈ C} F_0^+(γ) < ∞` (the identity `sup_z sup_γ (T - B_γ) =
sup_γ F^+(γ)` interchanges two suprema). Take `w₀` from the anchoring, `m₂` large, `P₂ = G_{ρ-}(w₀)[0, m₂]`; then
`ρ*(w₀, P₂; ω) = ρ`, so `ω ∈ E₁(w₀, P₂, P₁)` (`labelRays_eq_endInterval` turns `C ⊆ 𝓘_ρ(0)` into `C ⊆ endInterval`), and `Φ_{0,P₁}^+(ω)
∈ [r₀, r₀ + δ₀/2]` for some integer multiple `r₀ = j δ₀/2`, `j ≥ 0`. By (I8) these countably many events are null;
remove them. -/
theorem cylinder_supremum_divergence_left (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredLeft P μ J O Ms ω x ρ → ∀ P₁ : List Vertex,
      IsAdmissibleCyl C J O ω x ρ P₁ →
        (⨆ (γ : Ray) (h : γ ∈ PartD.cyl ω x P₁), canonExcessPlus O ω x ρ γ h.1) = ⊤ := by
  exact Wired.F631 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

/-- **(ii), right anchoring (C-).** Almost surely, for every vertex `x`, slope `ρ` anchored on the right at `x` and
`ρ`-admissible cylinder `C = Cyl_x(P₁; ω)` at `x`, `sup_{γ ∈ C} F_x^-(γ) = +∞`. Uses: `cylinder_supremum_divergence_left` for the
reflected data, the fact that right anchoring is left anchoring of the reflection, `hP.symmetric`. Proof: as for
`boundary_divergence_right`: `H` carries the `ρ`-admissible cylinder `C` at `x` to a
`Hρ`-admissible cylinder `H C = Cyl_{Hx}(H P₁; Hω)` for the reflected data, contained in `𝓘'_{Hρ}(Hx)` (the labels are
transported, `𝓘'_{Hρ}(Hx) = H 𝓘_ρ(x)`) with `H P₁ ∉ {G'_{Hρ+}, G'_{Hρ-}}[0, m₁]` (the exchanged one-sided rays) and `H
P₁` not the prefix of the reflected cut ray `G'_{r⋆'}(Hx)`: that ray has slope `r⋆' ≠ Hρ`, so it is not in the
cylinder, whose rays all have label `Hρ` (uniqueness of the label); so the third
clause of admissibility is automatic. `Hρ` is left-anchored at `Hx`, so `cylinder_supremum_divergence_left` gives `sup_{γ' ∈ H C}
F'^+_{Hx}(γ') = +∞`, and `F'^+_{Hx}(Hγ) = F_x^-(γ)` by transport of defects. -/
theorem cylinder_supremum_divergence_right (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), IsAnchoredRight P μ J O Ms ω x ρ → ∀ P₁ : List Vertex,
      IsAdmissibleCyl C J O ω x ρ P₁ →
        (⨆ (γ : Ray) (h : γ ∈ PartD.cyl ω x P₁), canonExcessMinus O ω x ρ γ h.1) = ⊤ := by
  exact Wired.F632 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀

end AhlbergHoffman.A2.PartF
