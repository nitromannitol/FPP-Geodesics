/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core
public import AhlbergHoffman.A2.PartF.Core.Constants
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.Statements.IsBigeodesic
import AhlbergHoffman.A2.PartF.Wired

/-!
# The final contradiction and the assembly (proof of the main theorem)

This file completes the proof of the main theorem from the results on the marked crossing system: the final contradiction,
its last sentence ("this contradiction refutes `𝐐₀(𝒳_int^+) > 0`"), and the contradiction hypothesis that
`P(∃ bigeodesic) > 0`. The measurability of the event is the proved
`AhlbergHoffman.Bigeo.Part2.measurableSet_bigeodesicEvent`.

Conventions. As in `PalmSystem.lean` and `JumpDiverge.lean`: `H₀ ∈ ℕ`, `H₀ ≥ 1`, `P(A_{H₀}(0)) > 0`, the data `X`, `R`, `Q₀`
with their specifications, `Xint = palmIntPlusRec … X R`. The first theorem is the final contradiction for the data of
the earlier reductions with `𝐐₀(𝒳_int^+) > 0`; it assembles the results of `MarkedCrossing.lean`, `MarkedCoalescence.lean`,
`MarkedDrift.lean`, `MarkedRecord.lean` and the existence results for the data. The second theorem is the conclusion: under
A2, `P(∃ bigeodesic) > 0` is impossible; it chains the earlier reductions (the zero-one law, the existence
results, the dichotomy between `𝒳_int^+` and `𝒳_int^-` and the reduction to `𝒳_int^+`) with the first. The event
`{ω | ∃ g, Injective g ∧ IsBigeodesic ω g}` is `AhlbergHoffman.Bigeo.bigeodesicEvent` by `rfl`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

/-- **The final contradiction.**
For the data of the earlier reductions (`P` under A2, a shape norm `μ`, a slope net `Q`, canonical data `C`, a chart `J`,
one-sided objects `O`, the constants `t₀, δ₀, γ` of the finite-energy clause of A2, `H₀ ∈ ℕ` with `P(A_{H₀}(0)) > 0`, sites `X`, inverse
`R`, Palm measure `𝐐₀`) with `𝐐₀(𝒳_int^+) > 0`, `False`. This is the last sentence of the proof of the main theorem: the
contradiction reached from the marked system refutes `𝐐₀(𝒳_int^+) > 0`. Inputs: `exists_isJumpSubfamily_jumpSetIntPlus` (the Borel version `Xb`),
`jumpSetIntPlus_nonempty_and_flux_pos`, `exists_isIntSiteData`, existence of the variation data
(`∃ D, IsMarkedVarParam P μ C J O Ms Xb D`) and of the graphs (`∃ G, IsMarkedGraph P μ C J O Ms Xb D G`),
the existence of the current `M` and the fact that `P_+` is a probability measure, the fullness and invariance
of `Σ_good^+`, the measurability and invariance of the split, the choice of `ι`, the divergence and the order of the
reference family, `P_ι(Σ_- ∪ Σ_+) = 1` and `P_ι(Σ_σ) = 0`, and the results behind them. Proof:
(1) Constants: `A₀ := 6 μ(e₁) + 1`, `Ms := Mstar A₀ t₀ γ hc.2.2.1` (`hMs` is `rfl`, `hA₀` is `linarith`).
(2) The Borel version of `𝒳_int^+`: with `Xint := palmIntPlusRec μ C J t₀ H₀ O X R` and sites `Y` from `exists_isIntSiteData`,
`exists_isJumpSubfamily_jumpSetIntPlus` gives `Xb` Borel, `Xb ⊆ Xint`, `𝐐₀(Xint ∖ Xb) = 0`, a shift-invariant Borel full event `Ω'` with
`IsJumpSubfamily` and `𝒥_int^+(·; Xb) = 𝒥_int^+(·; Xint)` almost surely: this conjunction is the hypothesis `hXb` of every
result on the marked system; `jumpSetIntPlus_nonempty_and_flux_pos` (with `hpos`,
transferred to `Xb` by the a.e. equality) gives the nonempty jump set and the positive flux. (3) The data: `D` with
`IsMarkedVarParam P μ C J O Ms Xb D` and `G` with `IsMarkedGraph P μ C J O Ms Xb D G` (from the variation-parametrization lemma) and the current `M`
with `IsMarkedCurrent P μ J O Ms Xb D M`. (4) The marked system: the results on `Σ_var`, `M_var`, the
invariance of `S`, the velocity `v`, `v ∥ u_ρ` and the flux identity; `0 < M_var(Σ_var^+)` and `P_+` is a
probability measure; `S` preserves `P_+`. (5) Coalescence: classes, mass transport, Jordan
trapping, coalescence of all `g_n^-` (resp. `g_n^+`) into one end, the end order, so `Σ_good^+ = markedGood` is
`P_+`-full, null-measurable and `S`-invariant. Then the split, the choice of `ι` with `M_var(Σ_var^{(ι)}) > 0`
(so that `P_ι` is a probability measure), the divergence of the reference family, and the strict order `(e⁺, e⁻, end(G_ref))`.
(6) Zero drift: `f ∈ L¹(P_ι)` with zero conditional mean, the ergodic-theorem step, `M₀ = 4M + 1`, the
vertices `w_N`, the pigeonhole, `Λ_*^σ` and `Σ_σ`, the structure of `L_*^σ`; `P_ι(Σ_- ∪ Σ_+) = 1`. (7) Record returns: `P_ι(Σ_σ) = 0` for both
`σ`. Conclusion: with `ι` as chosen, `P_ι` is a probability measure, `P_ι(Σ_- ∪ Σ_+) = 1` and `P_ι(Σ_-) =
P_ι(Σ_+) = 0`, which is absurd (`1 = P_ι(Σ_- ∪ Σ_+) ≤ P_ι(Σ_-) + P_ι(Σ_+) = 0`). Each result on the marked system
is applied to `(D, G, M)` and `Xb` as above; the statement itself has no `Ms`, `Xb`, `D`, `G`, `M`: they are
constructed in the proof. -/
theorem false_of_measure_palmIntPlus_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope}
    (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (H₀ : ℕ) (hH₀ : 1 ≤ H₀) (hA : 0 < P (heavyEventA μ C J t₀ (H₀ : ℝ) 0))
    {X : Config → Slope → ℤ → Vertex} (hX : IsSiteData μ C J t₀ (H₀ : ℝ) X)
    {R : Config × Slope → Config × Slope} (hR : IsPalmInverse P μ C J t₀ (H₀ : ℝ) X R)
    {Q₀ : Measure (Config × Slope)} (hQ₀ : IsPalmMeasure P μ C J t₀ (H₀ : ℝ) Q₀)
    (hpos : 0 < Q₀ (palmIntPlus μ C J t₀ (H₀ : ℝ) O)) :
    False := by
  exact Wired.F868 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hpos

/-- **No bigeodesic under A2**: `0 < P(∃ bigeodesic)` is impossible, i.e. `False`
from `0 < P {ω | ∃ g : ℤ → ℤ², Injective g ∧ IsBigeodesic ω g}`. With the measurability of the event
(`AhlbergHoffman.Bigeo.Part2.measurableSet_bigeodesicEvent`) this gives `P(∃ bigeodesic) = 0`, the
last sentence of the proof. Inputs: the zero-one law for the bigeodesic event (`P(E) > 0`
gives `P(E) = 1`), `AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2`,
the existence of a slope net, of canonical data and of a chart, `exists_isOneSided`, `hasDownwardFiniteEnergy_iff`
(`PartF/Core/Constants.lean`), the existence of `H₀` with `P(A_{H₀}(0)) > 0`, the existence of the sites,
of the inverse and of the Palm measure, `exists_pos_palmIntPlus_or_palmIntMinus` (the dichotomy between `𝒳_int^+` and `𝒳_int^-`),
`exists_data_palmIntPlus_pos_of_palmIntMinus_pos` (the reduction from `𝒳_int^-` to `𝒳_int^+`), and the final contradiction. Proof: by contradiction from
`hpos`. Get the event of full measure from `hpos`; get `μ` from `exists_isShapeNorm_of_assumptionA2`, then `Q`, `C`, `J`, `O`;
`⟨t₀, δ₀, γ, hc⟩ := (hasDownwardFiniteEnergy_iff P).1 hP.downwardFiniteEnergy`; `H₀` with
`P(A_{H₀}(0)) > 0`; the sites `X`, the inverse `R` and the Palm measure `Q₀` from the existence results
(all with the same arguments `P hP hμ hQ hC hJ hc H₀ hH₀`). Then `exists_pos_palmIntPlus_or_palmIntMinus` gives `0 < Q₀ (palmIntPlus …) ∨ 0 < Q₀ (palmIntMinus …)`.
First case: the final contradiction applies directly. Second case: `exists_data_palmIntPlus_pos_of_palmIntMinus_pos`
(same arguments and the positivity) gives `C'`, `O'`,
`X'`, `R'`, `Q₀'` with `IsCanon P C'`, `IsOneSided P μ Q J C' O'`, `0 < P (heavyEventA μ C' J t₀ H₀ 0)`, `IsSiteData …
X'`, `IsPalmInverse … R'`, `IsPalmMeasure … Q₀'` and `0 < Q₀' (palmIntPlus μ C' J t₀ H₀ O')`, with the same `μ`, `Q`,
`J`, `t₀, δ₀, γ`, `H₀`, so the contradiction applies to the new data. -/
theorem false_of_measure_bigeodesicEvent_pos (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hpos : 0 < P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g}) :
    False := by
  exact Wired.F869 P hP hpos

end AhlbergHoffman.A2.PartF
