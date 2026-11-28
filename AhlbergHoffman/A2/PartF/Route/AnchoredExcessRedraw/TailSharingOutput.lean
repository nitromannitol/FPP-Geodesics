/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingEvents

/-!
# The Borel output segment and its pointwise size

Substitute the measurable slope
selector; last-visit and edge events are countable coordinate events. The
pointwise count uses deterministic uniqueness of the slope and last visit.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

/-- The coordinate formula for a last-visit output segment. -/
def outputCondition (O : OneSided) (x : Vertex) (L : ℝ) (n : ℕ) (e : Edge)
    (ω : Config) (ρ : Slope) : Prop :=
  ∃ j : ℕ,
      (max |(O.Gp ρ ω x j).1| |(O.Gp ρ ω x j).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ k : ℕ, j < k → ((2 * n : ℕ) : ℤ) < max |(O.Gp ρ ω x k).1| |(O.Gp ρ ω x k).2|) ∧
      (j : ℝ) ≤ 2 * L * n ∧
      ∃ i : ℕ, i < j ∧ s(O.Gp ρ ω x i, O.Gp ρ ω x (i + 1)) = (e : Sym2 Vertex)

/-- The last-visit output event is jointly Borel. -/
theorem measurableSet_output_coordinates {M : Set Config} {I : Set Slope} {O : OneSided}
    (x : Vertex) (hG : Measurable (fun v : M × I => O.Gp v.2 v.1 x))
    (L : ℝ) (n : ℕ) (e : Edge) :
    MeasurableSet {v : M × I | outputCondition O x L n e v.1 v.2} := by
  unfold outputCondition
  have hcoord k := (measurable_pi_apply k).comp hG
  have hnorm k : Measurable (fun v : M × I => max |(O.Gp v.2 v.1 x k).1| |(O.Gp v.2 v.1 x k).2|) :=
    (measurable_of_countable (fun a : Vertex => max |a.1| |a.2|)).comp (hcoord k)
  simp only [ofPred_exists, ofPred_and, ofPred_forall]
  apply MeasurableSet.iUnion
  intro j
  refine ((measurableSet_le (hnorm j) measurable_const).inter ?_).inter
    ((MeasurableSet.const _).inter ?_)
  · exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hnorm k)
  · refine MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter ?_
    exact ((Set.to_countable {a : Vertex × Vertex | s(a.1, a.2) = (e : Sym2 Vertex)}).measurableSet).preimage
      ((hcoord i).prodMk (hcoord (i + 1)))

/-- Uniqueness of the last visit makes all selected edges belong to one prefix. -/
theorem output_card_bound {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {x w : Vertex} {p : List Vertex} {I : Set Slope} {L : ℝ} {n : ℕ} (hL : 0 ≤ L)
    (F : Finset Edge)
    (hF : ∀ e ∈ F, ∃ ρ : Slope, IsRhoStar C J ω w p ρ ∧ ρ ∈ I ∧ ∃ j : ℕ,
      (max |(O.Gp ρ ω x j).1| |(O.Gp ρ ω x j).2| ≤ ((2 * n : ℕ) : ℤ) ∧
        ∀ k : ℕ, j < k → ((2 * n : ℕ) : ℤ) < max |(O.Gp ρ ω x k).1| |(O.Gp ρ ω x k).2|) ∧
      (j : ℝ) ≤ 2 * L * n ∧
      ∃ i : ℕ, i < j ∧ s(O.Gp ρ ω x i, O.Gp ρ ω x (i + 1)) = (e : Sym2 Vertex)) :
    (F.card : ℝ) ≤ 2 * L * n := by
  by_cases hne : F.Nonempty
  · obtain ⟨e, he⟩ := hne
    obtain ⟨ρ, hρ, _, j, hj, hjL, _⟩ := hF e he
    have hprefix : ∀ f ∈ F, ω ∈ PartB.Transfer.prefixEdgeEvent (fun _ => O.Gp ρ ω x) j f := by
      intro f hf
      obtain ⟨σ, hσ, _, k, hk, _, i, hik, hi⟩ := hF f hf
      obtain rfl := rhoStar_unique hσ hρ
      have hkj : k = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (not_lt_of_ge hj.1) (hk.2 j hlt)
        · exact (not_lt_of_ge hk.1) (hj.2 k hgt)
      subst k
      exact ⟨i, hik, hi⟩
    have hc := PartB.Transfer.card_le_of_prefixEdgeEvent (fun _ => O.Gp ρ ω x) j ω F hprefix
    exact (by exact_mod_cast hc : (F.card : ℝ) ≤ j).trans hjL
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

end AnchoredExcessRedrawAux

theorem Route.F635 (hF605 : Stmt.F605) (hF604 : Stmt.F604)
    (hF214 : Stmt.F214) (hF222 : Stmt.F222) (hF213 : Stmt.F213) : Stmt.F635 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO S hS
  classical
  have hI := AnchoredExcessRedrawAux.measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  have hsel (a : Vertex × List Vertex) :=
    AnchoredExcessRedrawAux.exists_measurable_selection_on_domain hF604 hF605 P hP hμ hQ hC hJ hO a.1 a.2
  choose E hE hPE D hD hDE hdom r hr hmr using hsel
  obtain ⟨M, hM, hPM, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  let Ω := M ∩ ⋂ a, E a
  have hΩ : MeasurableSet Ω := hM.inter (MeasurableSet.iInter hE)
  have hfull : P Ω = 1 := (mem_ae_iff_prob_eq_one hΩ).1 (by
    have hEs : ∀ᵐ ω ∂P, ∀ a, ω ∈ E a := ae_all_iff.mpr fun a => (mem_ae_iff_prob_eq_one (hE a)).2 (hPE a)
    have hMs : ∀ᵐ ω ∂P, ω ∈ M := ae_iff.2 hPM
    filter_upwards [hMs, hEs] with ω hm he
    exact ⟨hm, mem_iInter.mpr he⟩)
  refine ⟨Ω, hΩ, hfull, ?_⟩
  intro x w p L n hL
  constructor
  · intro e
    have hf := AnchoredExcessRedrawAux.measurableSet_output_coordinates x (hjoint x x).1 L n e
    have hm := AnchoredExcessRedrawAux.measurableSet_selected_event (hD (w, p)) hM hI
      (hdom (w, p)) (hr (w, p)) (hmr (w, p))
      (f := AnchoredExcessRedrawAux.outputCondition O x L n e) hf
    have heq : Ω ∩ S x w p L n e = Ω ∩ (E (w, p) ∩ M ∩ S x w p L n e) := by
      ext ω
      constructor
      · rintro ⟨hω, hs⟩
        exact ⟨hω, ⟨mem_iInter.mp hω.2 (w, p), hω.1⟩, hs⟩
      · rintro ⟨hω, _, hs⟩
        exact ⟨hω, hs⟩
    rw [heq, hS]
    exact hΩ.inter hm
  · intro ω F hF
    apply AnchoredExcessRedrawAux.output_card_bound hL F
    intro e he
    have hh := hF e he
    rw [hS] at hh
    exact hh

end AhlbergHoffman.A2.PartF
