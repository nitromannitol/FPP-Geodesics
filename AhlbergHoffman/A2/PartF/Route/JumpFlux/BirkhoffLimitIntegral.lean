/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.BirkhoffLimitIncrement
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.BirkhoffLimitMonotone

/-!
# Integrating the jump flux bound

Take expectations in the conditional expectation comparison and apply
monotone convergence to the nonnegative Palm increment, with both cutoffs.
Measurable representatives are used only on full events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux JumpFluxAux

theorem Route.F542 (hF536 : Stmt.F536) (hF541 : Stmt.F541) (hF258 : Stmt.F258)
    (hF500 : Stmt.F500) (hF503 : Stmt.F503) (hF506 : Stmt.F506)
    (hF508 : Stmt.F508) (hF222 : Stmt.F222) : Stmt.F542 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ J' hJ'
  classical
  let ξ : Config → ℝ := fun ω => ∑' ρ : ↥(J' ω),
    (O.Bp ρ ω 0 ((1 : ℤ), (0 : ℤ)) - O.Bm ρ ω 0 ((1 : ℤ), (0 : ℤ)))
  let gK : ℕ → Config → ℝ := fun K ω =>
    ∑' ρ : ↥(J' ω ∩ heavyBigeoSlopes μ J t₀ ω 0),
      (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ)) ω *
        (if (X ω ρ 1).1 ≤ (K : ℤ) then
          min (O.Bp ρ ω 0 (X ω ρ 1) - O.Bm ρ ω 0 (X ω ρ 1)) (K : ℝ) else 0)
  have hg := hF536 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hJ' gK (fun _ _ => rfl)
  have hepos : (0 : ℝ) < ell (H₀ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega) (TelescopingAux.two_le_ell (H₀ : ℝ)))
  have hbound (K : ℕ) (hK : 1 ≤ K) : ∫ ω, gK K ω ∂P ≤ (ell (H₀ : ℝ) : ℝ) * ∫ ω, ξ ω ∂P := by
    have h := hF541 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hJ' ξ (fun _ => rfl)
      gK (fun _ _ => rfl) K hK
    have hi := integral_mono_ae (integrable_condExp.const_mul _) integrable_condExp h
    rw [integral_const_mul, integral_condExp (MeasurableSpace.invariants_le _),
      integral_condExp (MeasurableSpace.invariants_le _)] at hi
    exact (inv_mul_le_iff₀ hepos).mp hi
  have hcost : 0 ≤ (ell (H₀ : ℝ) : ℝ) * ∫ ω, ξ ω ∂P :=
    (integral_nonneg_of_ae ((hg 1 (by omega)).1.mono fun _ h => h.1)).trans (hbound 1 (by omega))
  have h506 := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  let : IsFiniteMeasure Q₀ := h506.1
  have hac := h506.2.2.2.2.2.2
  have transfer : ∀ {Ψ : Config → Prop}, (∀ᵐ ω ∂P, Ψ ω) → ∀ᵐ z ∂Q₀, Ψ z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  obtain ⟨x, hxm, hxe⟩ := exists_measurable_next_site hP hμ hQ hC hJ hc H₀ hH₀ hA hX hQ₀
    hF500 hF503 hF506 hF508
  obtain ⟨E, _, hEae, hB⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  obtain ⟨E', f, _, hE'ae, hfm, hfe⟩ := exists_measurable_jump hF222 hP hμ hQ hC hJ hO
  let S : Set (Config × Slope) := {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1}
  let B : Set (Config × Slope) := {z | z.1 ∈ E ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1}
  have hBm : MeasurableSet B := by
    convert hB.inter hJ'.2.2 using 1
    ext z
    simp only [B, mem_inter_iff, mem_ofPred_eq, and_assoc]
  have hBS : B =ᵐ[Q₀] S := by
    filter_upwards [transfer hEae] with z hz
    simp only [B, S, mem_ofPred_eq, hz, true_and]
  let φ : Config × Slope → ℝ := fun z => f (z, x z)
  let ψ : Config × Slope → ℝ := fun z => O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)
  have hφm : Measurable φ := hfm.comp (measurable_id.prodMk hxm)
  have heq : ∀ᵐ z ∂Q₀, z ∈ S → φ z = ψ z := by
    filter_upwards [transfer hE'ae, hxe] with z hz hx hs
    have hρ : z.2 ∈ slopeSet P ∩ J.int μ := ⟨(hJ'.1 z.1 hs.2).1, hs.1.1⟩
    exact (congrArg (fun y => f (z, y)) (hx hs.1)).trans (hfe z.1 hz z.2 hρ _)
  have hnn : ∀ᵐ z ∂Q₀, z ∈ S → 0 ≤ ψ z := by
    filter_upwards [transfer (jump_at_next_site_nonneg hF258 hF508 hP hμ hQ hC hJ hO hc H₀ hH₀ hX)]
      with z hz hs
    exact hz z.2 ⟨(hJ'.1 z.1 hs.2).1, hs.1.1⟩ hs.1
  let ν := Q₀.restrict B
  have hνnn : ∀ᵐ z ∂ν, 0 ≤ φ z := by
    filter_upwards [ae_restrict_mem hBm, ae_restrict_le heq, ae_restrict_le hnn] with z hz he hn
    have hs : z ∈ S := ⟨hz.2.1, hz.2.2⟩
    rw [he hs]
    exact hn hs
  have hcut (K : ℕ) :
      ∫ z, (if (x z).1 ≤ (K : ℤ) then min (φ z) (K : ℝ) else 0) ∂ν =
        ∫ z in {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1 ∧
            (X z.1 z.2 1).1 ≤ (K : ℤ)}, min (ψ z) (K : ℝ) ∂Q₀ := by
    let D : Set (Config × Slope) := {z | (x z).1 ≤ (K : ℤ)}
    have hDm : MeasurableSet D := measurableSet_le (measurable_fst.comp hxm) measurable_const
    have hs : {z : Config × Slope | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ J' z.1 ∧
        (X z.1 z.2 1).1 ≤ (K : ℤ)} =ᵐ[Q₀] D ∩ B := by
      filter_upwards [hBS, hxe] with z hz hx
      apply propext
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
      rw [hz]
      constructor
      · rintro ⟨hp, hj, hle⟩
        exact ⟨by change (x z).1 ≤ _; rw [hx hp]; exact hle, hp, hj⟩
      · rintro ⟨hle, hp, hj⟩
        exact ⟨hp, hj, by rw [← hx hp]; exact hle⟩
    have hind : (fun z => if (x z).1 ≤ (K : ℤ) then min (φ z) (K : ℝ) else 0) =
        D.indicator (fun z => min (φ z) (K : ℝ)) := by
      funext z
      simp [D, Set.indicator]
    rw [hind]
    rw [integral_indicator hDm, Measure.restrict_restrict hDm, Measure.restrict_congr_set hs]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hDm.inter hBm), ae_restrict_le heq] with z hz he
    rw [he ⟨hz.2.2.1, hz.2.2.2⟩]
  have hb (n : ℕ) : ∫ z, (if (x z).1 ≤ (n + 1 : ℕ) then min (φ z) ((n + 1 : ℕ) : ℝ) else 0) ∂ν ≤
      (ell (H₀ : ℝ) : ℝ) * ∫ ω, ξ ω ∂P := by
    rw [hcut, ← (hg (n + 1) (by omega)).2.2]
    exact hbound (n + 1) (by omega)
  obtain ⟨hφi, hφb⟩ := integrable_of_cutoff_integral_le hφm (measurable_fst.comp hxm) hνnn hcost hb
  have hmeasure : Q₀.restrict S = ν := Measure.restrict_congr_set hBS.symm
  have hψφ : ψ =ᵐ[Q₀.restrict S] φ := by
    rw [hmeasure]
    filter_upwards [ae_restrict_mem hBm, ae_restrict_le heq] with z hz he
    exact (he ⟨hz.2.1, hz.2.2⟩).symm
  have hφi' : Integrable φ (Q₀.restrict S) := by rw [hmeasure]; exact hφi
  have hψi : Integrable ψ (Q₀.restrict S) := hφi'.congr hψφ.symm
  have hint : ∫ z in S, ψ z ∂Q₀ = ∫ z, φ z ∂ν := by
    rw [integral_congr_ae hψφ, hmeasure]
  refine ⟨hψi, ?_, ?_⟩
  · rw [hint]
    exact integral_nonneg_of_ae hνnn
  · change (ell (H₀ : ℝ) : ℝ)⁻¹ * (∫ z in S, ψ z ∂Q₀) ≤ ∫ ω, ξ ω ∂P
    rw [hint]
    exact (inv_mul_le_iff₀ hepos).mpr hφb

end AhlbergHoffman.A2.PartF
