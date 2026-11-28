/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.CountSetup

/-!
# Resampling count in one rational bin

The single-edge resampling count with multiple output slopes. The two jump estimates identify any new
cylinder selector with the old one and put the lowered edge in the output.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

theorem count_zero_in_bin
    (P : Measure Config) [IsProbabilityMeasure P]
    {μ : PlaneNorm} {Q : Set Slope} {C : Canon} {J : Chart} {O : OneSided}
    {t δ γ : ℝ} (hc : IsA2Constants P t δ γ)
    {Ms : ℝ} (hMs : 0 ≤ Ms) (w x : Vertex) (p : List Vertex)
    {A B G Ω : Set Config} (hB : MeasurableSet B) (hBA : B ⊆ A) (hBG : B ⊆ G)
    (hG : MeasurableSet G) (hGP : P G = 1) (hΩ : MeasurableSet Ω) (hΩP : P Ω = 1)
    (r : Config → Slope)
    (hsel : ∀ ω ∈ G, ∀ ρ, IsRhoStar C J ω w p ρ → r ω = ρ)
    (hwit : ∀ ω ∈ A, ∃ ρ, IsRhoStar C J ω w p ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      2 * Ms < O.Bp ρ ω w x - O.Bm ρ ω w x)
    (hacc : ∀ ω ∈ G, jumpSet P μ J O ω ⊆
      smoothSlopes μ (slopeSet P) Q ∩ J.int μ ∩ accLeft μ (slopeSet P) Q J ∩
        accRight μ (slopeSet P) Q J)
    (hbound : ∀ ω ∈ G, ∀ ω' ∈ G, ∀ e s, ω' = PartD.lowerEdge ω e s → s ≤ ω e →
      ∀ σ ∈ slopeSet P ∩ J.int μ,
        (σ ∈ accRight μ (slopeSet P) Q J →
          |O.Bp σ ω' w x - O.Bp σ ω w x| ≤ (ω e : ℝ) - (s : ℝ)) ∧
        (σ ∈ accLeft μ (slopeSet P) Q J →
          |O.Bm σ ω' w x - O.Bm σ ω w x| ≤ (ω e : ℝ) - (s : ℝ)))
    (Cn : ℕ → Set Config) (hCn : ∀ n, MeasurableSet (Cn n))
    (hlim : Tendsto (fun n => P (Cn n)) atTop (𝓝 1))
    (elig : ℕ → Edge → Set Config) (helig : ∀ n e, MeasurableSet (elig n e))
    (hcap : ∀ n e, ∀ ω ∈ elig n e, t < (ω e : ℝ) ∧ (ω e : ℝ) ≤ Ms)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hcount : ∀ n, ∀ ω ∈ A ∩ Cn n, ∃ F : Finset Edge,
      (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card)
    (r₁ r₂ : ℚ) (k : ℕ) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (hbin : ∀ ω ∈ B, r ω ∈ slopeSet P ∩ J.int μ ∧
      (r₁ : ℝ) < Chart.r (r ω) ∧ Chart.r (r ω) < (r₂ : ℝ) ∧
      2 * Ms + 1 / ((k : ℝ) + 1) < O.Bp (r ω) ω w x - O.Bm (r ω) ω w x ∧
      (passageTime ω w x : ℝ) ≤ L₀)
    (hiso : ∀ ω ∈ B, ∀ σ ∈ slopeSet P ∩ J.int μ,
      (r₁ : ℝ) < Chart.r σ → Chart.r σ < (r₂ : ℝ) →
      1 / ((k : ℝ) + 1) < |O.Bp σ ω w x - O.Bm σ ω w x| → σ = r ω)
    (houtput : ∀ n,
      (∀ e, MeasurableSet (G ∩ jumpOutput P μ J O w x x r₁ r₂ (1 / ((k : ℝ) + 1)) L₀ L n e)) ∧
      ∀ ω ∈ G, ∀ F : Finset Edge,
        (∀ e ∈ F, ω ∈ jumpOutput P μ J O w x x r₁ r₂ (1 / ((k : ℝ) + 1)) L₀ L n e) →
          (F.card : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 4 * L₀ * (2 * L * n))
    (hescape : ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ Cn n ∩ elig n e,
      ∀ s : ℝ≥0, (s : ℝ) < t - δ → PartD.lowerEdge ω e s ∈ Ω →
      ∀ ρ, IsRhoStar C J ω w p ρ → ρ ∈ slopeSet P ∩ J.int μ →
        AnchoredExcessRedrawAux.outputCondition O x L n e (PartD.lowerEdge ω e s) ρ ∧
          (IsRhoStar C J (PartD.lowerEdge ω e s) w p ρ → PartD.lowerEdge ω e s ∉ A)) :
    P B = 0 := by
  classical
  let κ : ℝ := 1 / ((k : ℝ) + 1)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let R : ℕ → Edge → Set Config := fun n e =>
    (Ω ∩ (G ∩ jumpOutput P μ J O w x x r₁ r₂ κ L₀ L n e)) ∩ Bᶜ
  have hR n e : MeasurableSet (R n e) :=
    (hΩ.inter ((houtput n).1 e)).inter hB.compl
  have hRA n e : R n e ⊆ Bᶜ := inter_subset_right
  let b : ℝ := 4 * L₀ * ((k : ℝ) + 1) * (2 * L) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hsum n ω (F : Finset Edge)
      (hF : ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) : (F.card : ℝ) ≤ b * n := by
    by_cases hne : F.Nonempty
    · obtain ⟨e, he⟩ := hne
      have hh := (houtput n).2 ω (hF e he).2.1.2.1 F
        (fun f hf => (hF f hf).2.1.2.2)
      have hden : 0 < (k : ℝ) + 1 := by positivity
      have hh' : (F.card : ℝ) ≤ (4 * L₀ * (2 * L * n)) * ((k : ℝ) + 1) := by
        have hh'' : (F.card : ℝ) / ((k : ℝ) + 1) ≤ 4 * L₀ * (2 * L * n) := by
          simpa only [κ, mul_one_div] using hh
        exact (div_le_iff₀ hden).mp hh''
      dsimp [b]
      nlinarith only [hh', (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_of_lt hb) (Nat.cast_nonneg n)
  have hmap n e (hout : ¬ PartB.IsBoxEdge n e) ω
      (hω : ω ∈ B ∩ Cn n ∩ elig n e) (s : ℝ≥0) (hs : (s : ℝ) < t - δ)
      (hg' : PartD.lowerEdge ω e s ∈ G) (ho' : PartD.lowerEdge ω e s ∈ Ω) :
      PartD.lowerEdge ω e s ∈ R n e := by
    have haω := hBA hω.1.1
    have hgω := hBG hω.1.1
    obtain ⟨ρ, hrho, hρ, -⟩ := hwit ω haω
    have hreq := hsel ω hgω ρ hrho
    have hbr := hbin ω hω.1.1
    rw [hreq] at hbr
    have hjρ : 2 * Ms + κ < O.Bp ρ ω w x - O.Bm ρ ω w x := hbr.2.2.2.1
    have hsl : s ≤ ω e := by
      change (s : ℝ) ≤ (ω e : ℝ)
      linarith only [hs, (hcap n e ω hω.2).1, hc.2.1]
    have hd : (ω e : ℝ) - (s : ℝ) ≤ Ms := by
      linarith only [(hcap n e ω hω.2).2, s.coe_nonneg]
    have hρpos : 0 < O.Bp ρ ω w x - O.Bm ρ ω w x := by
      linarith only [hjρ, hMs, hκ]
    have hρacc := hacc ω hgω (mem_jumpSet_of_positive_difference hρ hρpos)
    have hρbd := hbound ω hgω _ hg' e s rfl hsl ρ hρ
    have hdiff := count_jump_difference_bounds (hρbd.1 hρacc.2) (hρbd.2 hρacc.1.2)
    have hlarge : κ < O.Bp ρ (PartD.lowerEdge ω e s) w x -
        O.Bm ρ (PartD.lowerEdge ω e s) w x := by
      linarith only [hd, hdiff.1, hjρ]
    have hroute := hescape n e hout ω ⟨⟨haω, hω.1.2⟩, hω.2⟩ s hs ho' ρ hrho hρ
    refine ⟨⟨ho', hg', ?_⟩, ?_⟩
    · refine ⟨?_, ρ, hρ, hbr.2.1, hbr.2.2.1, hlarge.trans_le (le_abs_self _), hroute.1⟩
      have hT : (passageTime (PartD.lowerEdge ω e s) w x : ℝ) ≤ passageTime ω w x :=
        by exact_mod_cast PartD.fusLow_T_le hsl w x
      exact hT.trans hbr.2.2.2.2
    · intro hb'
      obtain ⟨σ, hσstar, hσ, -⟩ := hwit _ (hBA hb')
      have hseq := hsel _ hg' σ hσstar
      have hbs := hbin _ hb'
      rw [hseq] at hbs
      have hjσ : 2 * Ms + κ < O.Bp σ (PartD.lowerEdge ω e s) w x -
          O.Bm σ (PartD.lowerEdge ω e s) w x := hbs.2.2.2.1
      have hσpos : 0 < O.Bp σ (PartD.lowerEdge ω e s) w x -
          O.Bm σ (PartD.lowerEdge ω e s) w x := by
        linarith only [hjσ, hMs, hκ]
      have hσacc := hacc _ hg' (mem_jumpSet_of_positive_difference hσ hσpos)
      have hσbd := hbound ω hgω _ hg' e s rfl hsl σ hσ
      have hdiffσ := count_jump_difference_bounds (hσbd.1 hσacc.2) (hσbd.2 hσacc.1.2)
      have hσlarge : κ < O.Bp σ ω w x - O.Bm σ ω w x := by
        linarith only [hd, hdiffσ.2, hjσ]
      have heq := hiso ω hω.1.1 σ hσ hbs.2.1 hbs.2.2.1
        (hσlarge.trans_le (le_abs_self _))
      have hσρ : σ = ρ := heq.trans hreq
      exact hroute.2 (hσρ ▸ hσstar) (hBA hb')
  have hfull : ∀ᵐ ω ∂P, ω ∈ Ω ∩ G := by
    filter_upwards [(mem_ae_iff_prob_eq_one hΩ).2 hΩP,
      (mem_ae_iff_prob_eq_one hG).2 hGP] with ω ho hg
    exact ⟨ho, hg⟩
  have hcond n e (hout : ¬ PartB.IsBoxEdge n e) :
      (fun ω => δ * P[(B ∩ Cn n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω)
        ≤ᵐ[P] P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
    have hh := PartB.condExp_indicator_le_of_lower P e (hc.2.2.2.1 e)
      ((hB.inter (hCn n)).inter (helig n e)) ((hR n e).union (hΩ.inter hG).compl)
      (fun ω hω s hs => by
        by_cases he : PartD.lowerEdge ω e s ∈ Ω ∩ G
        · exact Or.inl (hmap n e hout ω hω s hs he.2 he.1)
        · exact Or.inr he)
    filter_upwards [hh, PartB.Transfer.condExp_indicator_union_compl_ae_eq P e
      (R := R n e) hfull] with ω hω heq
    simpa only [heq] using hω
  exact PartB.measure_eq_zero_of_resampling_count P hB hCn hlim ha hb hc.2.1
    elig helig R hR hRA (fun n ω hω => hcount n ω ⟨hBA hω.1, hω.2⟩) hsum hcond

end JumpSelAux
end AhlbergHoffman.A2.PartF
