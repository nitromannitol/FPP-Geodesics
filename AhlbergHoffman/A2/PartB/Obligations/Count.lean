/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartB.CountAux
public import AhlbergHoffman.A2.Statements.OtherEdges
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The conditional single-edge resampling count

Conventions. "Conditionally redrawing the eligible edge `e` given `(ω_f)_{f ≠ e}` lands with conditional
probability at least `p` in the output set `R_e`" is used by the proof only through the inequality
`p · P(A ∩ C_n ∩ {e eligible} | 𝓕) ≤ P(R_e | 𝓕)` for `𝓕 = σ(ω_f : f ≠ e)` (a redrawn configuration has the same
conditional law given the other edges), which is the hypothesis `hcond` below (weaker than the pointwise
form). "The output selections have total edge count at most `b n`" is used only through
`∑_{e ∉ E(K_n)} 1_{R_e} ≤ b n` (hypothesis `hsum`), with `R_e ⊆ Aᶜ`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

/-- **The resampling count**: if on `A ∩ C_n` (`P(C_n) → 1`) at least `a n` edges outside
`E(K_n)` are eligible, if for each such edge `p · P(A ∩ C_n ∩ {e eligible} | σ(ω_f : f ≠ e))` is at most the
conditional probability of an output set `R_e ⊆ Aᶜ`, and if at most `b n` edges outside `E(K_n)` have their
output set occurring at any configuration, then `P(A) = 0`. -/
theorem measure_eq_zero_of_resampling_count (P : Measure Config) [IsProbabilityMeasure P]
    {A : Set Config} (hA : MeasurableSet A) {C : ℕ → Set Config} (hC : ∀ n, MeasurableSet (C n))
    (hCn : Tendsto (fun n => P (C n)) atTop (𝓝 1)) {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (elig : ℕ → Edge → Set Config) (helig : ∀ n e, MeasurableSet (elig n e))
    (R : ℕ → Edge → Set Config) (hR : ∀ n e, MeasurableSet (R n e)) (hRA : ∀ n e, R n e ⊆ Aᶜ)
    (hcount : ∀ n, ∀ ω ∈ A ∩ C n, ∃ F : Finset Edge,
      (∀ e ∈ F, ¬ IsBoxEdge n e ∧ ω ∈ elig n e) ∧ a * n ≤ F.card)
    (hsum : ∀ n ω, ∀ F : Finset Edge, (∀ e ∈ F, ¬ IsBoxEdge n e ∧ ω ∈ R n e) → (F.card : ℝ) ≤ b * n)
    (hcond : ∀ n e, ¬ IsBoxEdge n e →
      (fun ω => p * P[(A ∩ C n ∩ elig n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] ω) ≤ᵐ[P]
        P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e]) :
    P A = 0 := by
  classical
  let g : Config → ℝ := A.indicator (fun _ => 1)
  have hgMeas : Measurable g := by
    dsimp [g]
    exact measurable_const.indicator hA
  have hgIntegrable : Integrable g P := by
    dsimp [g]
    exact (integrable_const (1 : ℝ)).indicator hA
  have hgStrong : StronglyMeasurable[⨆ n, boxWeights n] g := by
    rw [iSup_boxWeights_eq]
    exact hgMeas.stronglyMeasurable
  have hgLimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => P[g | boxWeights n] ω) atTop (𝓝 (g ω)) :=
    by simpa [boxFiltration] using
      hgIntegrable.tendsto_ae_condExp (ℱ := boxFiltration) hgStrong
  let q : ℕ → Config → ℝ := fun n ω => P[g | boxWeights n] ω
  let G : ℕ → Set Config := fun n => {ω | (1 / 2 : ℝ) < q n ω}
  have hqMeas (n : ℕ) : Measurable[boxWeights n] (q n) := by
    exact stronglyMeasurable_condExp.measurable
  have hGMeas (n : ℕ) : MeasurableSet[boxWeights n] (G n) := by
    exact measurableSet_lt measurable_const (hqMeas n)
  have hGAmbient (n : ℕ) : MeasurableSet (G n) :=
    (boxWeights_le_product n) (G n) (hGMeas n)
  have hGEventually (ω : Config) (hω : ω ∈ A)
      (hωlim : Tendsto (fun n => q n ω) atTop (𝓝 (g ω))) :
      ∀ᶠ n in atTop, ω ∈ G n := by
    have hlim : Tendsto (fun n => q n ω) atTop (𝓝 (1 : ℝ)) := by
      simpa [g, Set.indicator_of_mem hω] using hωlim
    filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn
    exact hn
  have hGEventuallyNot (ω : Config) (hω : ω ∉ A)
      (hωlim : Tendsto (fun n => q n ω) atTop (𝓝 (g ω))) :
      ∀ᶠ n in atTop, ω ∉ G n := by
    have hlim : Tendsto (fun n => q n ω) atTop (𝓝 (0 : ℝ)) := by
      simpa [g, Set.indicator_of_notMem hω] using hωlim
    filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    exact not_lt_of_ge (le_of_lt hn)
  let fA : ℕ → Config → ENNReal := fun n => (A ∩ G n).indicator (fun _ => 1)
  let fAc : ℕ → Config → ENNReal := fun n => (Aᶜ ∩ G n).indicator (fun _ => 1)
  have hfALimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => fA n ω) atTop (𝓝 (A.indicator (fun _ => (1 : ENNReal)) ω)) := by
    filter_upwards [hgLimit] with ω hωlim
    by_cases hω : ω ∈ A
    · have hGω := hGEventually ω hω (by simpa [q] using hωlim)
      have hevent : ∀ᶠ n in atTop, fA n ω = 1 := by
        filter_upwards [hGω] with n hn
        simp [fA, Set.indicator_of_mem, hω, hn]
      have hconst : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 1) := tendsto_const_nhds
      have hconv := (tendsto_congr' hevent).2 hconst
      simpa [Set.indicator_of_mem hω] using hconv
    · have hGω := hGEventuallyNot ω hω (by simpa [q] using hωlim)
      have hevent : ∀ᶠ n in atTop, fA n ω = 0 := by
        filter_upwards [hGω] with n hn
        simp [fA, hω]
      have hconst : Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0) := tendsto_const_nhds
      have hconv := (tendsto_congr' hevent).2 hconst
      have hzero : A.indicator (fun _ => (1 : ENNReal)) ω = 0 :=
        Set.indicator_of_notMem hω _
      simpa [hzero] using hconv
  have hfAcLimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => fAc n ω) atTop (𝓝 (0 : ENNReal)) := by
    filter_upwards [hgLimit] with ω hωlim
    by_cases hω : ω ∈ A
    · have hevent : ∀ᶠ n in atTop, fAc n ω = 0 := by
        filter_upwards [] with n
        simp [fAc, hω]
      exact (tendsto_congr' hevent).2 tendsto_const_nhds
    · have hGω := hGEventuallyNot ω hω (by simpa [q] using hωlim)
      have hevent : ∀ᶠ n in atTop, fAc n ω = 0 := by
        filter_upwards [hGω] with n hn
        simp [fAc, hn]
      exact (tendsto_congr' hevent).2 tendsto_const_nhds
  have hfAMeas (n : ℕ) : Measurable (fA n) := by
    dsimp [fA]
    exact measurable_const.indicator (hA.inter (hGAmbient n))
  have hfAcMeas (n : ℕ) : Measurable (fAc n) := by
    dsimp [fAc]
    exact measurable_const.indicator (hA.compl.inter (hGAmbient n))
  have hfABound (n : ℕ) : fA n ≤ᵐ[P] fun _ => (1 : ENNReal) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A ∩ G n <;> simp [fA, hω]
  have hfAcBound (n : ℕ) : fAc n ≤ᵐ[P] fun _ => (1 : ENNReal) :=
    Filter.Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ Aᶜ ∩ G n <;> simp [fAc, hω]
  have hboundFinite : MeasureTheory.lintegral P (fun _ : Config => (1 : ENNReal)) ≠ ⊤ := by
    simp
  have hAIntegrals : Tendsto (fun n => P (A ∩ G n)) atTop (𝓝 (P A)) := by
    have hDCT := tendsto_lintegral_of_dominated_convergence
      (μ := P) (F := fA) (f := A.indicator (fun _ => (1 : ENNReal)))
      (bound := fun _ => (1 : ENNReal)) hfAMeas hfABound hboundFinite hfALimit
    have hseq : ∀ n, MeasureTheory.lintegral P (fA n) = P (A ∩ G n) := by
      intro n
      exact lintegral_indicator_one (hA.inter (hGAmbient n))
    have hlim : MeasureTheory.lintegral P (A.indicator (fun _ => (1 : ENNReal))) = P A :=
      lintegral_indicator_one hA
    apply (tendsto_congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)).2
    simpa [hlim] using hDCT
  have hAcIntegrals : Tendsto (fun n => P (Aᶜ ∩ G n)) atTop (𝓝 (0 : ENNReal)) := by
    have hDCT := tendsto_lintegral_of_dominated_convergence
      (μ := P) (F := fAc) (f := fun _ => (0 : ENNReal))
      (bound := fun _ => (1 : ENNReal)) hfAcMeas hfAcBound hboundFinite hfAcLimit
    have hseq : ∀ n, MeasureTheory.lintegral P (fAc n) = P (Aᶜ ∩ G n) := by
      intro n
      exact lintegral_indicator_one (hA.compl.inter (hGAmbient n))
    have hlim : MeasureTheory.lintegral P (fun _ => (0 : ENNReal)) = 0 := by simp
    apply (tendsto_congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)).2
    simpa [hlim] using hDCT
  have hCComplements : Tendsto (fun n => P (C n)ᶜ) atTop (𝓝 (0 : ENNReal)) := by
    have hsub := ENNReal.Tendsto.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 1))
      hCn (Or.inl ENNReal.one_ne_top)
    have heq : (fun n => P (C n)ᶜ) = fun n => 1 - P (C n) := by
      funext n
      rw [measure_compl (hC n) (measure_ne_top P (C n)), measure_univ]
    rw [heq]
    simpa using hsub
  let c : ℝ := b / (a * p)
  have hc : 0 < c := div_pos hb (mul_pos ha hp)
  have hratioBound (n : ℕ) (hn : 0 < n) :
      P (A ∩ G n) ≤ P (C n)ᶜ + ENNReal.ofReal c * P (Aᶜ ∩ G n) := by
    have hratio := probability_box_event_ratio (P := P) (hA := hA) (hC := hC)
      (a := a) (b := b) (p := p) ha hb hp elig helig R hR hRA hcount hsum hcond
      n hn (hGMeas n)
    have hrealE : ENNReal.ofReal (P.real (A ∩ C n ∩ G n)) = P (A ∩ C n ∩ G n) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal]
      exact measure_ne_top P _
    have hrealAc : ENNReal.ofReal (P.real (Aᶜ ∩ G n)) = P (Aᶜ ∩ G n) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal]
      exact measure_ne_top P _
    have hinside : P (A ∩ C n ∩ G n) ≤ ENNReal.ofReal c * P (Aᶜ ∩ G n) := by
      calc
        P (A ∩ C n ∩ G n) = ENNReal.ofReal (P.real (A ∩ C n ∩ G n)) := hrealE.symm
        _ ≤ ENNReal.ofReal (c * P.real (Aᶜ ∩ G n)) := ENNReal.ofReal_le_ofReal hratio
        _ = ENNReal.ofReal c * P (Aᶜ ∩ G n) := by
          rw [ENNReal.ofReal_mul (le_of_lt hc), hrealAc]
    have hcover : A ∩ G n ⊆ (A ∩ C n ∩ G n) ∪ (C n)ᶜ := by
      intro ω hω
      by_cases hωC : ω ∈ C n
      · left
        exact ⟨⟨hω.1, hωC⟩, hω.2⟩
      · exact Or.inr hωC
    calc
      P (A ∩ G n) ≤ P ((A ∩ C n ∩ G n) ∪ (C n)ᶜ) := measure_mono hcover
      _ ≤ P (A ∩ C n ∩ G n) + P (C n)ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal c * P (Aᶜ ∩ G n) + P (C n)ᶜ := add_le_add hinside le_rfl
      _ = P (C n)ᶜ + ENNReal.ofReal c * P (Aᶜ ∩ G n) := add_comm _ _
  have hRhsLimit : Tendsto
      (fun n => P (C n)ᶜ + ENNReal.ofReal c * P (Aᶜ ∩ G n)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n => ENNReal.ofReal c * P (Aᶜ ∩ G n)) atTop (𝓝 0) := by
      have hmul := ENNReal.Tendsto.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ENNReal.ofReal c) atTop
          (𝓝 (ENNReal.ofReal c)))
        (Or.inr ENNReal.zero_ne_top) hAcIntegrals
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using hmul
    simpa using hCComplements.add hmul
  have hboundEventually : ∀ᶠ n in atTop,
      P (A ∩ G n) ≤ P (C n)ᶜ + ENNReal.ofReal c * P (Aᶜ ∩ G n) := by
    filter_upwards [eventually_atTop.2 ⟨1, fun n hn =>
      hratioBound n (lt_of_lt_of_le Nat.zero_lt_one hn)⟩] with n hn
    exact hn
  by_contra hne
  have hpos : 0 < P A := lt_of_le_of_ne zero_le (Ne.symm hne)
  have hhalf : P A / 2 < P A := ENNReal.half_lt_self hne (measure_ne_top P A)
  have hhalfPos : 0 < P A / 2 := ENNReal.div_pos hne (by norm_num)
  have hleft : ∀ᶠ n in atTop, P A / 2 < P (A ∩ G n) :=
    (tendsto_order.1 hAIntegrals).1 _ hhalf
  have hright : ∀ᶠ n in atTop,
      P (C n)ᶜ + ENNReal.ofReal c * P (Aᶜ ∩ G n) < P A / 2 :=
    (tendsto_order.1 hRhsLimit).2 _ hhalfPos
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hleft, hboundEventually, hright] with n hleftN hboundN hrightN
    exact (lt_irrefl (P A / 2)) (lt_trans hleftN (lt_of_le_of_lt hboundN hrightN))
  rcases eventually_atTop.1 hfalse with ⟨N, hN⟩
  exact hN N le_rfl

end AhlbergHoffman.A2.PartB
