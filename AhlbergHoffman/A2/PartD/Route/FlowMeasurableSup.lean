/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.FlowMeasurableBorel

/-!
# The flow value is the supremum of the countable family
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

theorem flowB_prefix_eq {g h : ℕ → ℤ × ℤ} {L : ℕ} (hgh : pathPrefix g L = pathPrefix h L) {i : ℕ}
    (hi1 : 1 ≤ i) (hiL : i ≤ L) : g i = h i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have := congrArg (fun l => l[j]?) hgh
  simpa [pathPrefix, List.getElem?_range (show j < L by omega)] using this

open Classical in
theorem flowB_W_none (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (N : ℕ) (U v : ℤ × ℤ) (e : DirEdge)
    (gmax : List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (ω : Config) :
    flowB_W M Gm N U v e gmax none ω =
      if Gm ω v ∈ raysThrough ω v e then flowB_cm M Gm N U v (fun ω => Gm ω v) ω else 0 := rfl

open Classical in
theorem flowB_W_some (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (N : ℕ) (U v : ℤ × ℤ) (e : DirEdge)
    (gmax : List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) :
    flowB_W M Gm N U v e gmax (some Q) ω =
      if gmax Q ω ∈ cyl ω v Q ∧ Q ≠ pathPrefix (Gm ω v) Q.length ∧ flowB_edge v e Q then
        flowB_cm M Gm N U v (gmax Q) ω else 0 := rfl

theorem flowB_W_mem_Icc {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {N : ℕ} {U v : ℤ × ℤ} {e : DirEdge}
    {gmax : List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ} {ω : Config} (hω : IsMetricConfig ω)
    (i : Option (List (ℤ × ℤ))) : flowB_W M Gm N U v e gmax i ω ∈ Icc (0 : ℝ) 1 := by
  classical
  have hcm : ∀ g : Config → ℕ → ℤ × ℤ, flowB_cm M Gm N U v g ω ∈ Icc (0 : ℝ) 1 := fun g => by
    unfold flowB_cm
    rw [ite_eq_left hω]
    exact cellMass_mem_Icc _ _ _ _ _ _ _
  cases i with
  | none =>
    rw [flowB_W_none]
    split_ifs
    · exact hcm _
    · exact ⟨le_rfl, zero_le_one⟩
  | some Q =>
    rw [flowB_W_some]
    split_ifs
    · exact hcm _
    · exact ⟨le_rfl, zero_le_one⟩

/-- On a good configuration the flow value is the supremum of the countable family `flowB_W`. -/
theorem flowB_sSup_eq {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {N : ℕ} {U v : ℤ × ℤ} {e : DirEdge}
    {gmax : List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ} {ω : Config} (hω : IsMetricConfig ω)
    (hE : ∀ x, Gm ω x ∈ rays ω x) (hco : ∀ x y, Coalesce (Gm ω x) (Gm ω y))
    (hgm : ∀ Q : List (ℤ × ℤ), (cyl ω v Q).Nonempty → Q ≠ pathPrefix (Gm ω v) Q.length →
      gmax Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax Q ω)) :
    sSup {x | ∃ g' ∈ raysThrough ω v e, x = cellMass M (Gm ω 0) N ω U v g'} =
      ⨆ i, flowB_W M Gm N U v e gmax i ω := by
  classical
  set T : Set ℝ := {x | ∃ g' ∈ raysThrough ω v e, x = cellMass M (Gm ω 0) N ω U v g'} with hT
  have hcm : ∀ g : Config → ℕ → ℤ × ℤ, flowB_cm M Gm N U v g ω = cellMass M (Gm ω 0) N ω U v (g ω) :=
    fun g => by unfold flowB_cm; rw [ite_eq_left hω]
  have hTb : BddAbove T := ⟨1, by
    rintro x ⟨g', -, rfl⟩
    exact (cellMass_mem_Icc _ _ _ _ _ _ _).2⟩
  have hWb : BddAbove (range fun i => flowB_W M Gm N U v e gmax i ω) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (flowB_W_mem_Icc hω i).2⟩
  -- every value is zero or realised
  have hb : ∀ i, flowB_W M Gm N U v e gmax i ω = 0 ∨ flowB_W M Gm N U v e gmax i ω ∈ T := by
    intro i
    cases i with
    | none =>
      by_cases h : Gm ω v ∈ raysThrough ω v e
      · right
        refine ⟨Gm ω v, h, ?_⟩
        rw [flowB_W_none, ite_eq_left h, hcm]
      · left; rw [flowB_W_none, ite_eq_right h]
    | some Q =>
      by_cases h : gmax Q ω ∈ cyl ω v Q ∧ Q ≠ pathPrefix (Gm ω v) Q.length ∧ flowB_edge v e Q
      · right
        refine ⟨gmax Q ω, flowB_mem_raysThrough h.1 h.2.2, ?_⟩
        rw [flowB_W_some, ite_eq_left h, hcm]
      · left; rw [flowB_W_some, ite_eq_right h]
  -- every realised value is dominated
  have ha : ∀ x ∈ T, ∃ i, x ≤ flowB_W M Gm N U v e gmax i ω := by
    rintro x ⟨g', hg', rfl⟩
    obtain ⟨hgr, n, h1, h2⟩ := hg'
    have hg'T : g' ∈ raysThrough ω v e := ⟨hgr, n, h1, h2⟩
    by_cases hgE : g' = Gm ω v
    · refine ⟨none, le_of_eq ?_⟩
      rw [flowB_W_none, ite_eq_left (hgE ▸ hg'T), hcm]
      simp [hgE]
    · obtain ⟨m, hm⟩ : ∃ m, g' m ≠ Gm ω v m := by
        by_contra hcon
        push Not at hcon
        exact hgE (funext hcon)
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · exact absurd (by rw [hgr.1, (hE v).1]) hm
        · exact h
      set L := max m (n + 1) with hL
      have hcyl : g' ∈ cyl ω v (pathPrefix g' L) := mem_cyl_pathPrefix hgr L
      have hne : pathPrefix g' L ≠ pathPrefix (Gm ω v) (pathPrefix g' L).length := by
        intro h
        rw [length_pathPrefix] at h
        exact hm (flowB_prefix_eq h hm1 (le_max_left _ _))
      obtain ⟨hmem, hle⟩ := hgm _ ⟨g', hcyl⟩ hne
      have hedge := flowB_edge_pathPrefix hg'T (L := L) ⟨n, h1, h2, le_max_right _ _⟩
      refine ⟨some (pathPrefix g' L), ?_⟩
      rw [flowB_W_some, ite_eq_left ⟨hmem, hne, hedge⟩, hcm]
      exact flowOrd_cellMass_mono (flowOrd_endsLE_cut (hco v 0) (hle g' hcyl))
  rcases T.eq_empty_or_nonempty with hT0 | hTn
  · rw [hT0, Real.sSup_empty]
    refine (le_antisymm ?_ (le_ciSup_of_le hWb none (flowB_W_mem_Icc hω none).1)).symm
    refine ciSup_le fun i => ?_
    rcases hb i with h | h
    · exact h.le
    · rw [hT0] at h; exact absurd h (Set.notMem_empty _)
  · refine le_antisymm (csSup_le hTn fun x hx => ?_) (ciSup_le fun i => ?_)
    · obtain ⟨i, hi⟩ := ha x hx
      exact hi.trans (le_ciSup hWb i)
    · rcases hb i with h | h
      · rw [h]
        obtain ⟨x, hx⟩ := hTn
        have h0 : 0 ≤ x := by
          obtain ⟨g', -, rfl⟩ := hx
          exact (cellMass_mem_Icc M (Gm ω 0) N ω U v g').1
        exact h0.trans (le_csSup hTb hx)
      · exact le_csSup hTb h

end AhlbergHoffman.A2.PartD
