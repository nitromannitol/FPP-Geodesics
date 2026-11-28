/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.SI.Coupling

/-! # Distinct eligible edges and the saving from one successful replacement -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.SI

def pathEdgeList {x y : ℤ × ℤ} (path : grid.Walk x y) : List Edge :=
  path.darts.map fun d => ⟨d.edge, d.edge_mem⟩

theorem pathEdgeList_nodup {x y : ℤ × ℤ} {path : grid.Walk x y} (hp : path.IsPath) :
    (pathEdgeList path).Nodup := by
  apply List.Nodup.of_map (f := Subtype.val)
  simpa only [pathEdgeList, List.map_map, SimpleGraph.Walk.edges, Function.comp_def]
    using hp.isTrail.edges_nodup

def eligibleEdges (bHi : ℝ≥0) (ω : Config) (E : Finset Edge) {x y : ℤ × ℤ}
    (path : grid.Walk x y) : Finset ↥E :=
  (((pathEdgeList path).filter fun e => bHi < ω e).toFinset).subtype (fun e => e ∈ E)

theorem mem_eligibleEdges {bHi : ℝ≥0} {ω : Config} {E : Finset Edge}
    {x y : ℤ × ℤ} {path : grid.Walk x y} (e : ↥E) :
    e ∈ eligibleEdges bHi ω E path ↔ e.val.val ∈ path.edges ∧ bHi < ω e := by
  rw [eligibleEdges, Finset.mem_subtype, List.mem_toFinset, List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨he, hh⟩
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 he
    exact ⟨List.mem_map.2 ⟨d, hd, congrArg Subtype.val hde⟩, hh⟩
  · rintro ⟨he, hh⟩
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 he
    exact ⟨List.mem_map.2 ⟨d, hd, Subtype.ext hde⟩, hh⟩

theorem card_eligibleEdges (bHi : ℝ≥0) (ω : Config) (E : Finset Edge)
    {x y : ℤ × ℤ} {path : grid.Walk x y} (hp : path.IsPath)
    (hE : ∀ d ∈ path.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) :
    (eligibleEdges bHi ω E path).card = siHighEdgeCount bHi ω path := by
  have hsub : ∀ e ∈ ((pathEdgeList path).filter fun e => bHi < ω e).toFinset, e ∈ E := by
    intro e he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he.1
    exact hE d hd
  rw [eligibleEdges, Finset.card_subtype, Finset.filter_eq_self.mpr hsub,
    List.toFinset_card_of_nodup ((pathEdgeList_nodup hp).filter _)]
  simp only [pathEdgeList, List.filter_map, List.length_map, siHighEdgeCount, Function.comp_def]

theorem sum_gap {A : Type*} (f g : A → ℝ) (hmono : ∀ a, g a ≤ f a)
    {l : List A} {a : A} (ha : a ∈ l) {δ : ℝ} (hgap : δ ≤ f a - g a) :
    (l.map g).sum ≤ (l.map f).sum - δ := by
  induction l with
  | nil => simp only [List.not_mem_nil] at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with h | h
    · subst b
      have hrest := List.sum_le_sum (l := l) (fun a _ => hmono a)
      linarith only [hgap, hrest]
    · have hrest := ih h
      linarith only [hrest, hmono b]

theorem walkCost_real {x y : ℤ × ℤ} (path : grid.Walk x y) (ω : Config) :
    (walkCost ω path : ℝ) = (path.darts.map fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ)).sum := by
  simp only [walkCost, NNReal.coe_list_sum, List.map_map, Function.comp_def]

theorem saving_of_success {U : Type*} {aLo bHi : ℝ≥0} (hab : aLo < bHi)
    {E : Finset Edge} (o : Config × U) (a : SIAuxiliary E)
    (ha : ∀ e : ↥E, (a e).2 ≤ aLo) {x y : ℤ × ℤ} (path : grid.Walk x y)
    {e : ↥E} (he : e ∈ eligibleEdges bHi o.1 E path) (hc : (a e).1 = true) :
    (walkCost (siLowered bHi E (o, a)) path : ℝ) ≤
      (walkCost o.1 path : ℝ) - siGap bHi aLo := by
  obtain ⟨hepath, hhigh⟩ := (mem_eligibleEdges e).1 he
  obtain ⟨d, hd, hde⟩ := List.mem_map.1 hepath
  have hedge : (⟨d.edge, d.edge_mem⟩ : Edge) = e.val := Subtype.ext hde
  have hnew : siLowered bHi E (o, a) e = (a e).2 := by
    simp only [siLowered, dite_eq_left e.property, hc, hhigh, and_self, ite_true]
  have hgap : siGap bHi aLo ≤ (o.1 ⟨d.edge, d.edge_mem⟩ : ℝ) -
      (siLowered bHi E (o, a) ⟨d.edge, d.edge_mem⟩ : ℝ) := by
    rw [hedge, hnew]
    exact sub_le_sub (by exact_mod_cast hhigh.le) (by exact_mod_cast ha e)
  rw [walkCost_real, walkCost_real]
  exact sum_gap _ _ (fun d => by exact_mod_cast lowered_le hab o a ha ⟨d.edge, d.edge_mem⟩)
    hd hgap

end AhlbergHoffman.Strict.SI
