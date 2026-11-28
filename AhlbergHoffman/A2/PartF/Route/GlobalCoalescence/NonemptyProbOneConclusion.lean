/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.NonemptyProbOneFlux
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.BirkhoffLimitIncrement

/-!
# Nonemptiness and positive integrable flux

Transfer the Borel subfamily conclusions to the
original family. Nonnegative Palm increments convert the positive
Lebesgue integral of the jump flux into a strictly positive real integral.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- The anchored family is nonempty and has strictly positive integrable flux. -/
theorem Route.F659 (hF657 : Stmt.F657) (hF658 : Stmt.F658)
    (hF656 : Stmt.F656) (hF542 : Stmt.F542) (hF535 : Stmt.F535)
    (hF506 : Stmt.F506) (hF258 : Stmt.F258) (hF508 : Stmt.F508) : Stmt.F659 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xint hXint Y hY hpos
  classical
  refine ⟨hF657 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY hpos, ?_⟩
  obtain ⟨Xb, E, _, _, _, hE, hEP, _, hfamily, heq⟩ :=
    hF656 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY
  let F : Config → Set Slope := fun ω => {ρ | ω ∈ E ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}
  have hFeq : ∀ᵐ ω ∂P, F ω = jumpSetIntPlus P μ J O Ms Xint ω :=
    GlobalCoalescenceAux.ae_restricted_jump_family_eq hE hEP heq
  have hsum : (fun ω => ∑' ρ : ↥(F ω),
      (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0))) =ᵐ[P]
      (fun ω => ∑' ρ : ↥(jumpSetIntPlus P μ J O Ms Xint ω),
        (O.Bp (ρ : Slope) ω 0 (1, 0) - O.Bm (ρ : Slope) ω 0 (1, 0))) := by
    filter_upwards [hFeq] with ω hω
    rw [hω]
  refine ⟨((hF535 P hP hμ hQ hC hJ hO hfamily).2.2).congr hsum, ?_⟩
  rw [← integral_congr_ae hsum]
  obtain ⟨hi, _, hbound⟩ := hF542 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hfamily
  have h506 := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have hac := h506.2.2.2.2.2.2
  have transfer : ∀ {p : Config → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ z ∂Q₀, p z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hs : ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) := ae_iff.2 h506.2.1
  let S : Set (Config × Slope) := {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ F z.1}
  let φ : Config × Slope → ℝ := fun z =>
    O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)
  have hSgraph : S =ᵐ[Q₀] {z : Config × Slope | z.2 ∈ F z.1} :=
    GlobalCoalescenceAux.ae_palm_saturation_eq hac hs (Filter.Eventually.of_forall fun _ => rfl)
  have hSm : NullMeasurableSet S Q₀ := hfamily.2.2.nullMeasurableSet.congr hSgraph.symm
  have hnonneg : ∀ᵐ z ∂(Q₀.restrict S), 0 ≤ φ z := by
    filter_upwards [ae_restrict_mem₀ hSm,
      ae_restrict_of_ae (transfer (JumpFluxAux.jump_at_next_site_nonneg hF258 hF508
        hP hμ hQ hC hJ hO hc H₀ hH₀ hX))] with z hz hn
    exact hn z.2 ⟨(hfamily.1 z.1 hz.2).1, hz.1.1⟩ hz.1
  have hSS : S =ᵐ[Q₀] {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧
      z.2 ∈ jumpSetIntPlus P μ J O Ms Xint z.1} := by
    filter_upwards [transfer hFeq] with z hz
    change (_ ∧ z.2 ∈ F z.1) = (_ ∧ _)
    rw [hz]
  have hposL : 0 < ∫⁻ z in S, ENNReal.ofReal (φ z) ∂Q₀ := by
    rw [Measure.restrict_congr_set hSS]
    exact hF658 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY hpos
  have hposI : 0 < ∫ z in S, φ z ∂Q₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg] at hposL
    exact ENNReal.ofReal_pos.mp hposL
  have hell : 0 < (ell (H₀ : ℝ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (TelescopingAux.two_le_ell (H₀ : ℝ))
  exact (mul_pos (inv_pos.mpr hell) hposI).trans_le hbound

end AhlbergHoffman.A2.PartF
