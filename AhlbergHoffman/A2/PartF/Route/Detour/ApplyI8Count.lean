/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartF.Route.Detour.BasicSelection
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output

/-!
# The single-edge resampling count for a detour window

Eligible heavy edges on the input arm are charged
to a short segment of the output selector. Small scales are discarded.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F421 (hF414 : Stmt.F414) (hF417 : Stmt.F417) (hF418 : Stmt.F418)
    (hF419 : Stmt.F419) (hF420 : Stmt.F420) : Stmt.F421 := by
  classical
  intro P _ _ μ _ Q _ J _ α β _ Pstar _ t₀ δ₀ γ hc M _ E₁ E₂ hE₁ hE₂
    L hL C hCmeas hCtend hCgeo hCheavy Ωm A B₂ qs qo hΩm hΩm1 hA hB₂ hqs hqo
    hAdef hB₂def hqsE hqoE
  let C' : ℕ → Set Config := fun n => if Pstar.length < n then C n else ∅
  have hC' (n : ℕ) : MeasurableSet (C' n) := by
    dsimp [C']; split <;> simp_all
  have hC'tend : Tendsto (fun n => P (C' n)) atTop (𝓝 1) := by
    apply hCtend.congr'
    filter_upwards [eventually_gt_atTop Pstar.length] with n hn
    simp only [C', ite_eq_left hn]
  let elig : ℕ → Edge → Set Config := fun n e => {ω |
    (∃ j : ℕ, n ≤ j ∧ s(qs ω j, qs ω (j + 1)) = (e : Sym2 Vertex)) ∧
      t₀ < (ω e : ℝ) ∧ PartB.IsBoxEdge (2 * n) e}
  have helig (n : ℕ) (e : Edge) : MeasurableSet (elig n e) := by
    have hj (j : ℕ) : MeasurableSet {ω | s(qs ω j, qs ω (j + 1)) = (e : Sym2 Vertex)} := by
      simpa only [Nat.cast_add, Nat.cast_one] using DetourAux.measurable_edge_test hqs (j : ℤ) e
    dsimp [elig]
    simp only [ofPred_and, ofPred_exists]
    exact (MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter (hj j)).inter
      ((measurableSet_lt measurable_const ((measurable_pi_apply e).coe_nnreal_real)).inter
        (MeasurableSet.const _))
  let S : ℕ → Edge → Set Config := fun n e => {ω' | ω' ∈ Ωm ∧ ω' ∈ B₂ ∧ ∃ a b : ℤ,
    (max |(qo ω' a).1| |(qo ω' a).2| ≤ ((2 * n : ℕ) : ℤ) ∧
      ∀ i < a, ((2 * n : ℕ) : ℤ) < max |(qo ω' i).1| |(qo ω' i).2|) ∧
    (max |(qo ω' b).1| |(qo ω' b).2| ≤ ((2 * n : ℕ) : ℤ) ∧
      ∀ i, b < i → ((2 * n : ℕ) : ℤ) < max |(qo ω' i).1| |(qo ω' i).2|) ∧
    ((b - a : ℤ) : ℝ) ≤ 4 * L * n + 1 ∧
    ∃ i : ℤ, a ≤ i ∧ i < b ∧ s(qo ω' i, qo ω' (i + 1)) = (e : Sym2 Vertex)}
  obtain ⟨hS, hScount⟩ := hF420 hL hΩm hB₂ hqo S (fun _ _ => rfl)
  let R : ℕ → Edge → Set Config := fun n e =>
    if Pstar.length < n then S n e ∩ Aᶜ else ∅
  have hR (n : ℕ) (e : Edge) : MeasurableSet (R n e) := by
    dsimp [R]; split
    · exact (hS n e).inter hA.compl
    · exact MeasurableSet.empty
  have hRA (n : ℕ) (e : Edge) : R n e ⊆ Aᶜ := by
    dsimp [R]; split
    · exact inter_subset_right
    · exact empty_subset _
  have hcount (n : ℕ) (ω : Config) (hω : ω ∈ A ∩ C' n) :
      ∃ F : Finset Edge, (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧
        γ * n ≤ F.card := by
    have hn : Pstar.length < n := by
      by_contra hh
      simpa only [C', ite_eq_right hh, mem_empty_iff_false] using hω.2
    have hωC : ω ∈ C n := by simpa only [C', ite_eq_left hn] using hω.2
    have hq := hqsE ω hω.1
    rw [hE₁] at hq
    obtain ⟨hq, -⟩ := hq
    obtain ⟨F, hcard, hF⟩ := hF414 ω n (by omega) (hCheavy n ω hωC) hq
    refine ⟨F, ?_, hcard.le⟩
    intro e he
    obtain ⟨hout, hin, hheavy, j, hj, hedge⟩ := hF e he
    exact ⟨hout, ⟨j, hj, hedge⟩, hheavy, hin⟩
  have hsum (n : ℕ) (ω : Config) (F : Finset Edge)
      (hF : ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ R n e) :
      (F.card : ℝ) ≤ (4 * L + 1) * n := by
    by_cases hn : Pstar.length < n
    · have hb := hScount n ω F (fun e he => by
        have hh := (hF e he).2
        exact (show ω ∈ S n e ∩ Aᶜ by simpa only [R, ite_eq_left hn] using hh).1)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    · have hFe : F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro e he
        have hh := (hF e he).2
        simp only [R, ite_eq_right hn, mem_empty_iff_false] at hh
      rw [hFe, Finset.card_empty, Nat.cast_zero]
      positivity
  have hfull : ∀ᵐ ω ∂P, ω ∈ Ωm := (mem_ae_iff_prob_eq_one hΩm).2 hΩm1
  have hmap (n : ℕ) (e : Edge) (ω : Config) (hω : ω ∈ A ∩ C' n ∩ elig n e)
      (s : ℝ≥0) (hs : (s : ℝ) < t₀ - δ₀) (hm : PartD.lowerEdge ω e s ∈ Ωm) :
      PartD.lowerEdge ω e s ∈ R n e := by
    have hn : Pstar.length < n := by
      by_contra hh
      simpa only [C', ite_eq_right hh, mem_empty_iff_false] using hω.1.2
    have hωC : ω ∈ C n := by simpa only [C', ite_eq_left hn] using hω.1.2
    obtain ⟨⟨j, hj, hedge⟩, hheavy, hin⟩ := hω.2
    have hlt : s < ω e := by
      change (s : ℝ) < (ω e : ℝ)
      linarith [hc.2.1]
    have hdrop : δ₀ < (ω e : ℝ) - (s : ℝ) := by linarith
    obtain ⟨hEout, -, hnotraw⟩ := hF417 hc.2.1 E₁ E₂ hE₁ hE₂ ω (qs ω)
      (hqsE ω hω.1.1) e s hlt hdrop (by omega) hedge
    have hnotA : PartD.lowerEdge ω e s ∉ A := by
      rw [hAdef]
      exact fun hh => hnotraw hh.2
    have hB : PartD.lowerEdge ω e s ∈ B₂ :=
      (hB₂def _ hm).2 ⟨(PartD.lowerEdge ω e s, qs ω), hEout, rfl⟩
    have hqoout := hqoE _ ⟨hm, hB⟩
    rw [hE₂] at hqoout
    obtain ⟨hq, hdet⟩ := hqoout
    have hmax : detourMax ω 0 (J.openBin μ α β) Pstar <
        (((M + δ₀ / 4 : ℝ)) : EReal) := by
      have hh := hω.1.1
      rw [hAdef] at hh
      exact hh.2.2
    have huses := hF418 ω e s hlt.le hmax hq hdet.1 hdet.2
    obtain ⟨a, b, ha, hb, hlen, hi⟩ := hF419 hL ω n (hCgeo n ω hωC)
      e s hlt.le hin hq.2.1 (Qbi.isBigeodesic hq) huses
    exact (show R n e = S n e ∩ Aᶜ by simp only [R, ite_eq_left hn]) ▸
      ⟨⟨hm, hB, a, b, ha, hb, hlen, hi⟩, hnotA⟩
  have hcond (n : ℕ) (e : Edge) (_ : ¬ PartB.IsBoxEdge n e) :
      (fun ω => δ₀ * P[(A ∩ C' n ∩ elig n e).indicator (fun _ => (1 : ℝ)) |
        otherEdges e] ω) ≤ᵐ[P] P[(R n e).indicator (fun _ => (1 : ℝ)) | otherEdges e] := by
    have hh := PartB.condExp_indicator_le_of_lower P e (hc.2.2.2.1 e)
      ((hA.inter (hC' n)).inter (helig n e)) ((hR n e).union hΩm.compl)
      (fun ω hω s hs => by
        by_cases hm : PartD.lowerEdge ω e s ∈ Ωm
        · exact Or.inl (hmap n e ω hω s hs hm)
        · exact Or.inr hm)
    filter_upwards [hh, PartB.Transfer.condExp_indicator_union_compl_ae_eq P e
      (R := R n e) hfull] with ω hω heq
    simpa only [heq] using hω
  exact PartB.measure_eq_zero_of_resampling_count P hA hC' hC'tend hc.2.2.1
    (by positivity) hc.2.1 elig helig R hR hRA hcount hsum hcond

end AhlbergHoffman.A2.PartF
