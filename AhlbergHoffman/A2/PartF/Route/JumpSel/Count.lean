/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Route.JumpSel.CountBin

/-!
# The jump-selected resampling count

The countable rational-bin partition replaces slope preservation under lowering.
The conclusion is conditional on the four jump-selector facts, selection-event measurability, and
the stated inputs. Each bin is null by the single-edge resampling count.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

/-- The common resampling count, using jump isolation rather than slope preservation under lowering. -/
theorem jumpSelectedCount (h1 : LoweredOneSidedBound) (h2 : JumpIsolation) (h3 : JumpOutputBorel)
    (h4 : SelectedJumpBorel) (hF530 : Stmt.F530) (hF533 : Stmt.F533)
    (hF604 : Stmt.F604) (hF605 : Stmt.F605) : JumpSelectedCount := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t δ γ hc Ms w x p A hA
    Cn hCn hlim elig helig hcap a L ha hL hcount hwit Ω hΩ hΩP hescape
  classical
  by_cases hMs : 0 ≤ Ms
  swap
  · exact count_zero_of_negative_cap P hA hCn hlim elig helig (lt_of_not_ge hMs) ha
      (fun n e ω hω => (hcap n e ω hω).2) hcount
  obtain ⟨Es, hEs, hEsP, r, hr, hsel⟩ :=
    exists_count_slope_selector hF604 hF605 P hP hμ hQ hC hJ hO w p
  obtain ⟨Eb, hEb, hEbP, hbound⟩ := h1 P hP hμ hQ hC hJ hO
  obtain ⟨Em, hEm, hEmP, hout⟩ := h3 P hP hμ hQ hC hJ hO
  obtain ⟨E4, hE4, hE4P, hselected⟩ := h4 P hP hμ hQ hC hJ hO r hr
  let V : Set (ℚ × ℚ) := {v | Chart.r J.ρl ≤ (v.1 : ℝ) ∧ v.1 < v.2 ∧
    (v.2 : ℝ) ≤ Chart.r J.ρr}
  have hex (i : V × ℕ) := hF533 P hP hμ hQ hC hJ hO w x i.2 2
    i.1.val.1 i.1.val.2 i.1.property.1 i.1.property.2.1 i.1.property.2.2
  choose E hE hEP hcard using hex
  have hEsall : ∀ᵐ ω ∂P, ∀ i : V × ℕ, ω ∈ E i := ae_all_iff.mpr hEP
  have hgood : ∀ᵐ ω ∂P, ω ∈ Es ∧ ω ∈ Eb ∧ ω ∈ Em ∧ ω ∈ E4 ∧
      (∀ i : V × ℕ, ω ∈ E i) ∧
      (jumpSet P μ J O ω ⊆ smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩
        accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J) ∧
      ∀ (a b : Vertex) (κ : ℝ), 0 < κ →
        {σ | σ ∈ slopeSet P ∩ J.int μ ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.Finite ∧
        ({σ | σ ∈ slopeSet P ∩ J.int μ ∧ κ < |O.Bp σ ω a b - O.Bm σ ω a b|}.ncard : ℝ) * κ ≤
          4 * (passageTime ω a b : ℝ) ∧
        ∀ ρ ∈ slopeSet P ∩ J.int μ, κ < |O.Bp ρ ω a b - O.Bm ρ ω a b| →
          ∃ r₁ r₂ : ℚ, Chart.r J.ρl ≤ (r₁ : ℝ) ∧ (r₁ : ℝ) < Chart.r ρ ∧
            Chart.r ρ < (r₂ : ℝ) ∧ (r₂ : ℝ) ≤ Chart.r J.ρr ∧
            ∀ σ ∈ slopeSet P ∩ J.int μ, (r₁ : ℝ) < Chart.r σ → Chart.r σ < (r₂ : ℝ) →
              κ < |O.Bp σ ω a b - O.Bm σ ω a b| → σ = ρ := by
    filter_upwards [(mem_ae_iff_prob_eq_one hEs).2 hEsP,
      (mem_ae_iff_prob_eq_one hEb).2 hEbP, (mem_ae_iff_prob_eq_one hEm).2 hEmP,
      (mem_ae_iff_prob_eq_one hE4).2 hE4P, hEsall,
      hF530 P hP hμ hQ hC hJ hO, h2 P hP hμ hQ hC hJ hO] with ω hs hb hm h4 he hc hi
    exact ⟨hs, hb, hm, h4, he, hc, hi⟩
  obtain ⟨G, hG, hGP, hg⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  have hGm : G ⊆ Em := fun ω hω => (hg ω hω).2.2.1
  let Sel : V → ℕ → Set Config := fun v k =>
    {ω | ω ∈ E4 ∧ r ω ∈ slopeSet P ∩ J.int μ ∧ (v.val.1 : ℝ) < Chart.r (r ω) ∧
      Chart.r (r ω) < (v.val.2 : ℝ) ∧
      2 * Ms + 1 / ((k : ℝ) + 1) < O.Bp (r ω) ω w x - O.Bm (r ω) ω w x}
  let Bad : V → ℕ → Set Config := fun v k =>
    {ω | ω ∈ E (v, k) ∧ (2 : ℕ∞) ≤
      {ρ | ρ ∈ slopeSet P ∩ J.int μ ∧ (v.val.1 : ℝ) < Chart.r ρ ∧
        Chart.r ρ < (v.val.2 : ℝ) ∧
        1 / ((k : ℝ) + 1) < |O.Bp ρ ω w x - O.Bm ρ ω w x|}.encard}
  let B : V → ℕ → ℕ → Set Config := fun v k m =>
    (((A ∩ G) ∩ Sel v k) ∩ {ω | (passageTime ω w x : ℝ) ≤ (m : ℝ)}) ∩ (Bad v k)ᶜ
  have hB v k m : MeasurableSet (B v k m) :=
    (((hA.inter hG).inter (hselected w x v.val.1 v.val.2 _)).inter
      (measurableSet_le (Shape.measurable_passageTime_real w x) measurable_const)).inter
      (hcard (v, k)).compl
  have hBA v k m : B v k m ⊆ A := fun ω hω => hω.1.1.1.1
  have hBG v k m : B v k m ⊆ G := fun ω hω => hω.1.1.1.2
  have hnull (v : V) (k m : ℕ) : P (B v k m) = 0 := by
    apply count_zero_in_bin P hc hMs w x p (hB v k m) (hBA v k m) (hBG v k m)
      hG hGP hΩ hΩP r (fun ω hω => hsel ω (hg ω hω).1) hwit
      (fun ω hω => (hg ω hω).2.2.2.2.2.1)
      (fun ω hω ω' hω' e s he hs σ hσ =>
        hbound ω (hg ω hω).2.1 ω' (hg ω' hω').2.1 e s he hs σ hσ w x)
      Cn hCn hlim elig helig hcap ha hL hcount v.val.1 v.val.2 k (m : ℝ)
      (Nat.cast_nonneg m)
    · intro ω hω
      exact ⟨hω.1.1.2.2.1, hω.1.1.2.2.2.1, hω.1.1.2.2.2.2.1,
        hω.1.1.2.2.2.2.2, hω.1.2⟩
    · intro ω hω σ hσ hlo hhi hj
      have hn : ¬ (2 : ℕ∞) ≤
          {ρ | ρ ∈ slopeSet P ∩ J.int μ ∧ (v.val.1 : ℝ) < Chart.r ρ ∧
            Chart.r ρ < (v.val.2 : ℝ) ∧
            1 / ((k : ℝ) + 1) < |O.Bp ρ ω w x - O.Bm ρ ω w x|}.encard :=
        fun hh => hω.2 ⟨(hg ω (hBG v k m hω)).2.2.2.2.1 (v, k), hh⟩
      apply count_eq_of_encard_lt_two hn ⟨hσ, hlo, hhi, hj⟩
      have hh := hω.1.1.2.2.2.2.2
      have hjump : 1 / ((k : ℝ) + 1) < O.Bp (r ω) ω w x - O.Bm (r ω) ω w x := by
        linarith only [hh, hMs]
      exact ⟨hω.1.1.2.2.1, hω.1.1.2.2.2.1, hω.1.1.2.2.2.2.1,
        hjump.trans_le (le_abs_self _)⟩
    · intro n
      have hh := hout w x x v.val.1 v.val.2 (1 / ((k : ℝ) + 1)) (m : ℝ) L n
        (by positivity) (Nat.cast_nonneg m) hL
      constructor
      · intro e
        have hm := hG.inter (hh.1 e)
        rwa [← inter_assoc, inter_eq_left.mpr hGm] at hm
      · intro ω hω F hF
        exact hh.2 ω (hGm hω) F hF
    · exact hescape
  have hcover : A ∩ G ⊆ ⋃ v : V, ⋃ k : ℕ, ⋃ m : ℕ, B v k m := by
    intro ω hω
    obtain ⟨ρ, hρstar, hρ, hj⟩ := hwit ω hω.1
    have hreq := hsel ω (hg ω hω.2).1 ρ hρstar
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hj)
    have hκ : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hjκ : 1 / ((k : ℝ) + 1) < O.Bp ρ ω w x - O.Bm ρ ω w x := by
      linarith only [hk, hMs]
    obtain ⟨r₁, r₂, hl, hlo, hhi, hr, hiso⟩ :=
      ((hg ω hω.2).2.2.2.2.2.2 w x _ hκ).2.2 ρ hρ (hjκ.trans_le (le_abs_self _))
    have hab : r₁ < r₂ := by
      exact_mod_cast lt_trans hlo hhi
    let v : V := ⟨(r₁, r₂), hl, hab, hr⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (passageTime ω w x : ℝ)
    refine mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, ?_⟩⟩⟩
    refine ⟨⟨⟨hω, ?_⟩, hm⟩, ?_⟩
    · change ω ∈ E4 ∧ r ω ∈ slopeSet P ∩ J.int μ ∧ _
      rw [hreq]
      refine ⟨(hg ω hω.2).2.2.2.1, hρ, hlo, hhi, ?_⟩
      linarith only [hk]
    · intro hh
      have hsmall :
          {σ | σ ∈ slopeSet P ∩ J.int μ ∧ (r₁ : ℝ) < Chart.r σ ∧ Chart.r σ < (r₂ : ℝ) ∧
            1 / ((k : ℝ) + 1) < |O.Bp σ ω w x - O.Bm σ ω w x|}.encard ≤ 1 := by
        apply Set.encard_le_one_iff.mpr
        intro σ τ hσ hτ
        exact (hiso σ hσ.1 hσ.2.1 hσ.2.2.1 hσ.2.2.2).trans
          (hiso τ hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2).symm
      have hbad : (2 : ℕ∞) ≤ 1 := hh.2.trans hsmall
      norm_num at hbad
  have hz : P (A ∩ G) = 0 := measure_mono_null hcover
    (measure_iUnion_null fun v => measure_iUnion_null fun k => measure_iUnion_null (hnull v k))
  have heq : A ∩ G =ᵐ[P] A := by
    filter_upwards [(mem_ae_iff_prob_eq_one hG).2 hGP] with ω hω
    exact propext (and_iff_left hω)
  exact (measure_congr heq).symm.trans hz

end JumpSelAux
end AhlbergHoffman.A2.PartF
