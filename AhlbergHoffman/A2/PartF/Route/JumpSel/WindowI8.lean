/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.I8ZeroCount
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharing
public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartB.TransferAux.Heavy

/-!
# Jump-selected resampling count for anchored events

The common count for the window arguments, with a Borel input event and a
proved escape implication. The jump-selected count supplies slope recovery;
the output ray is preserved by a separate statement. The Borel output set is used only for input measurability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

open AnchoredExcessRedrawAux

/-- The resampling count for anchored events for which every sufficiently far eligible lowering escapes. -/
theorem measure_zero_of_anchored_lowering_jump (hJ : JumpSelectedCount)
    (hF609 : Stmt.F609) (hF610 : Stmt.F610)
    (hF616 : Stmt.F616) (hF635 : Stmt.F635) (hF219 : Stmt.F219)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hchart : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t δ γ : ℝ} (hc : IsA2Constants P t δ γ)
    (A₀ Ms : ℝ) (hMs : Ms = Mstar A₀ t γ hc.2.2.1)
    (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) (w : Vertex) (p : List Vertex)
    (A Ω : Set Config) (hA : MeasurableSet A) (hΩ : MeasurableSet Ω) (hΩP : P Ω = 1)
    (H : Config → Slope → Prop) (hAH : ∀ ω ∈ A, ∃ ρ, H ω ρ)
    (hH : ∀ ω ρ, H ω ρ → IsRhoStar C J ω w p ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      PartD.pathPrefix (O.Gm ρ ω w) p.length = p ∧
      p ≠ PartD.pathPrefix (O.Gp ρ ω w) p.length ∧
      p ≠ PartD.pathPrefix (C.G J.ρl ω w) p.length ∧
      2 * Ms < O.Bp ρ ω w 0 - O.Bm ρ ω w 0)
    (N : ℕ) (hN : max |w.1| |w.2| + (p.length : ℤ) ≤ (N : ℤ))
    (hescape : ∀ ω ∈ Ω, ∀ ρ, H ω ρ → ∀ n : ℕ, N < n → ∀ e s,
      PartD.lowerEdge ω e s ∈ Ω → IsRhoStar C J (PartD.lowerEdge ω e s) w p ρ →
      PartD.RayUsesEdge (O.Gp ρ ω 0) e →
      ¬ PartB.IsBoxEdge n e → s ≤ ω e → δ < (ω e : ℝ) - (s : ℝ) →
      (ω e : ℝ) - (s : ℝ) ≤ Ms → PartD.lowerEdge ω e s ∉ A) : P A = 0 := by
  classical
  obtain ⟨L, C0, hL, hC0, hC0lim, hC0good⟩ := hF609 P hP hμ hc A₀ hA₀
  let S : Vertex → Vertex → List Vertex → ℝ → ℕ → Edge → Set Config :=
    fun x w p L n e => {ω | ∃ ρ, IsRhoStar C J ω w p ρ ∧
      ρ ∈ slopeSet P ∩ J.int μ ∧ outputCondition O x L n e ω ρ}
  obtain ⟨M, hM, hMP, hS⟩ := hF635 P hP hμ hQ hC hchart hO S (fun _ _ _ _ _ _ => rfl)
  obtain ⟨E16, hE16, hE16P, hstable⟩ := hF616 P hP hμ hQ hC hchart hO hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, ω ∈ Ω ∧ ω ∈ M ∧ ω ∈ E16 ∧ IsMetricConfig ω ∧
      ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x, O.Gp ρ ω x ∈ rays ω x := by
    filter_upwards [(mem_ae_iff_prob_eq_one hΩ).2 hΩP, (mem_ae_iff_prob_eq_one hM).2 hMP,
      (mem_ae_iff_prob_eq_one hE16).2 hE16P,
      ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hchart hO] with ω ho hm h16 hmet hcal
    refine ⟨ho, hm, h16, hmet, fun ρ hρ => ?_⟩
    exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω)
      (by simp only [mem_insert_iff, mem_singleton_iff, true_or])).2.2.1
  obtain ⟨E, hE, hEP, hgE⟩ := exists_borel_full_predicate hgood
  let B := E ∩ A
  have hB : MeasurableSet B := hE.inter hA
  let C' : ℕ → Set Config := fun n => if N < n then C0 n else ∅
  have hC' (n : ℕ) : MeasurableSet (C' n) := by
    dsimp [C']; split
    · exact hC0 n
    · exact MeasurableSet.empty
  have hC'lim : Tendsto (fun n => P (C' n)) atTop (𝓝 1) := by
    apply hC0lim.congr'
    filter_upwards [eventually_gt_atTop N] with n hn
    simp only [C', ite_eq_left hn]
  let elig : ℕ → Edge → Set Config := fun n e => (M ∩ S 0 w p L n e) ∩
    {ω | t < (ω e : ℝ) ∧ (ω e : ℝ) ≤ Ms ∧ PartB.IsBoxEdge (2 * n) e}
  have helig (n : ℕ) (e : Edge) : MeasurableSet (elig n e) := by
    exact ((hS 0 w p L n hL).1 e).inter
      ((measurableSet_lt measurable_const ((measurable_pi_apply e).coe_nnreal_real)).inter
        ((measurableSet_le ((measurable_pi_apply e).coe_nnreal_real) measurable_const).inter
          (MeasurableSet.const _)))
  have hApos : 0 < A₀ := lt_of_le_of_lt (by positivity) hA₀
  have hcount (n : ℕ) (ω : Config) (hω : ω ∈ B ∩ C' n) :
      ∃ F : Finset Edge, (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧
        (γ / 2) * n ≤ F.card := by
    have hn : N < n := by
      by_contra hh
      simpa only [C', ite_eq_right hh, mem_empty_iff_false] using hω.2
    have hωC : ω ∈ C0 n := by simpa only [C', ite_eq_left hn] using hω.2
    obtain ⟨ρ, hρH⟩ := hAH ω hω.1.2
    obtain ⟨hr, hρ, -, -, -, -⟩ := hH ω ρ hρH
    have hmet := (hgE ω hω.1.1).2.2.2.1
    have hg := (hgE ω hω.1.1).2.2.2.2 ρ hρ 0
    have hn0 : (0 : ℤ) < n := by omega
    obtain ⟨F, hcard, hFe⟩ := hF610 ω hmet hc.1 hc.2.2.1 hApos Ms hMs n
      (hC0good n ω hωC).2.1 (hC0good n ω hωC).2.2 (by simpa using hn0) hg
    refine ⟨F, ?_, by linarith only [hcard]⟩
    intro e he
    obtain ⟨hout, hin, ht, hcap, huse⟩ := hFe e he
    have hidx (j : ℕ) (hj : max |(O.Gp ρ ω 0 j).1| |(O.Gp ρ ω 0 j).2| ≤ ((2 * n : ℕ) : ℤ)) :
        (j : ℝ) ≤ 2 * L * n := by
      obtain ⟨π, hπ, hlen, -⟩ := R418.Trap.exists_walk_of_ray hg j
      have hh := (hC0good n ω hωC).1 _ _ (by simp) hj π
        (Glue.isPath_of_isGeodesic hmet.1 hπ) hπ
      rw [hlen] at hh
      convert hh using 1
      push_cast
      ring
    exact ⟨hout, ⟨(hgE ω hω.1.1).2.1, ρ, hr, hρ,
      outputCondition_of_index_bound hmet hg huse hin hidx⟩, ht, hcap, hin⟩
  have hmap (n : ℕ) (e : Edge) (hout : ¬ PartB.IsBoxEdge n e)
      (ω : Config) (hω : ω ∈ B ∩ C' n ∩ elig n e) (s : ℝ≥0)
      (hs : (s : ℝ) < t - δ) (heE : PartD.lowerEdge ω e s ∈ E) :
      ∀ ρ, IsRhoStar C J ω w p ρ → ρ ∈ slopeSet P ∩ J.int μ →
        outputCondition O 0 L n e (PartD.lowerEdge ω e s) ρ ∧
          (IsRhoStar C J (PartD.lowerEdge ω e s) w p ρ → PartD.lowerEdge ω e s ∉ B) := by
    intro ρ hr hρ
    have hn : N < n := by
      by_contra hh
      simpa only [C', ite_eq_right hh, mem_empty_iff_false] using hω.1.2
    obtain ⟨τ, hτH⟩ := hAH ω hω.1.1.2
    have hτρ : τ = ρ := rhoStar_unique (hH ω τ hτH).1 hr
    subst τ
    obtain ⟨-, -, hp, hne, hl, hjump⟩ := hH ω ρ hτH
    obtain ⟨σ, hσ, -, j, hj, hjlen, i, hij, hie⟩ := hω.2.1.2
    have hσρ : σ = ρ := rhoStar_unique hσ hr
    subst σ
    have huse : PartD.RayUsesEdge (O.Gp ρ ω 0) e := ⟨i, hie⟩
    have hsl : s ≤ ω e := by change (s : ℝ) ≤ (ω e : ℝ); linarith only [hs, hω.2.2.1, hc.2.1]
    have hδ : δ < (ω e : ℝ) - (s : ℝ) := by linarith only [hs, hω.2.2.1]
    have hcap : (ω e : ℝ) - (s : ℝ) ≤ Ms := by linarith only [hω.2.2.2.1, s.coe_nonneg]
    have hthreshold : max |(0 : Vertex).1| |(0 : Vertex).2| + max |w.1| |w.2| +
        (p.length : ℤ) < (n : ℤ) := by simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, max_self, zero_add]; omega
    have hG := (hstable ω (hgE ω hω.1.1.1).2.2.1 _ (hgE _ heE).2.2.1
      0 w p ρ n e s hρ hr.1 hp hne hl hr.2.1 hjump hthreshold rfl huse hout hsl hcap).1
    refine ⟨?_, ?_⟩
    · exact ⟨j, by simpa only [hG] using hj, hjlen, i, hij, by simpa only [hG] using hie⟩
    · intro hr' hmem
      exact hescape ω (hgE ω hω.1.1.1).1 ρ hτH n hn e s
        (hgE _ heE).1 hr' huse hout hsl hδ hcap hmem.2
  have hfull : ∀ᵐ ω ∂P, ω ∈ E := (mem_ae_iff_prob_eq_one hE).2 hEP
  have hzero : P B = 0 := hJ P hP hμ hQ hC hchart hO hc Ms w 0 p B hB
    C' hC' hC'lim elig helig (fun n e ω hω => ⟨hω.2.1, hω.2.2.1⟩)
    (γ / 2) L (by linarith only [hc.2.2.1]) hL hcount
    (fun ω hω => by
      obtain ⟨ρ, hh⟩ := hAH ω hω.2
      obtain ⟨hr, hρ, -, -, -, hjump⟩ := hH ω ρ hh
      exact ⟨ρ, hr, hρ, hjump⟩) E hE hEP hmap
  have heq : B =ᵐ[P] A := by
    filter_upwards [hfull] with ω hω
    exact propext (and_iff_right hω)
  exact (measure_congr heq).symm.trans hzero

end JumpSelAux
end AhlbergHoffman.A2.PartF
