/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differences.ChordSeparationAuxLine

/-! # Sides of the line after replacing a segment by a chord -/

public section

open SimpleGraph Set

namespace AhlbergHoffman.Ordinary.ChordSeparation

/-- A first contact, keeping both contact vertices on the original walk. -/
theorem first_contact {V : Type*} {G : SimpleGraph V} {T : Set V} {z x : V}
    (Q : G.Walk z x) (hz : z ∉ T) (hx : x ∈ T) :
    ∃ y b, y ∈ Q.support ∧ b ∈ Q.support ∧ y ∉ T ∧ b ∈ T ∧ G.Adj y b ∧
      ∃ p : G.Walk z y, ∀ v ∈ p.support, v ∉ T := by
  induction Q with
  | nil => exact (hz hx).elim
  | @cons a b c hab Q ih =>
    by_cases hb : b ∈ T
    · refine ⟨a, b, Walk.start_mem_support _, ?_, hz, hb, hab, Walk.nil, ?_⟩
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support Q)
      · intro v hv
        simp only [Walk.support_nil, List.mem_singleton] at hv
        subst v; exact hz
    · obtain ⟨y, b', hyQ, hbQ, hy, hb', hyb, p, hp⟩ := ih hb hx
      refine ⟨y, b', List.mem_cons_of_mem _ hyQ, List.mem_cons_of_mem _ hbQ,
        hy, hb', hyb, Walk.cons hab p, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · exact hp v hv

variable {ℓ : ℤ → ℤ × ℤ} {m m' : ℤ}
variable (S : Planar.squareLattice.Walk (ℓ m) (ℓ m'))

theorem length_gt_one (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hchord : ∀ a b, Planar.squareLattice.Adj (ℓ a) (ℓ b) → b = a + 1 ∨ a = b + 1)
    (hgap : m + 1 < m') : 1 < S.length := by
  have hp : 0 < S.length := by
    by_contra hn
    have he := hℓ.injective (Walk.eq_of_length_eq_zero (p := S) (by omega))
    omega
  by_contra hn
  have he : S.length = 1 := by omega
  have ha := S.adj_getVert_succ (i := 0) hp
  have hend : S.getVert 1 = ℓ m' := he ▸ S.getVert_length
  rw [Walk.getVert_zero, hend] at ha
  rcases hchord m m' ha with h | h <;> omega

/-- The removed open wall interval is on the right of the spliced line. -/
theorem wall_isRightOf_splice (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ a b, Planar.squareLattice.Adj (ℓ a) (ℓ b) → b = a + 1 ∨ a = b + 1)
    (hS : S.IsPath)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m')
    (hSleft : ∀ v ∈ S.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v)
    {j : ℤ} (hj : m < j ∧ j < m') :
    Planar.IsRightOf (splice ℓ m m' S) (ℓ j) := by
  have hlen := length_gt_one S hℓ hchord (by omega)
  have hyoff := path_interior_notMem S hS hSint (by omega : 0 < 1) hlen
  have hyadj : Planar.squareLattice.Adj (ℓ m) (S.getVert 1) := by
    simpa only [Walk.getVert_zero] using S.adj_getVert_succ (i := 0) (by omega)
  have hyleft : Planar.IsLeftOf ℓ (S.getVert 1) :=
    (hSleft _ (S.getVert_mem_support 1)).resolve_left hyoff
  have hturn := (Planar.isLeftOf_iff hℓ hc hyadj hyoff).mp hyleft
  have hfirst : Planar.IsRightNeighbor (splice ℓ m m' S) m (ℓ (m + 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [splice_left S le_rfl]; exact hℓ.adj m
    · rw [wall_mem_range_splice_iff S hℓ hSint]
      omega
    · rw [splice_left S (show m - 1 ≤ m by omega), splice_left S le_rfl,
        splice_middle S (show m ≤ m + 1 by omega) (by omega)]
      have he : (m + 1 - m).toNat = 1 := by omega
      rw [he]
      exact sbtw_cyclic_right hturn
  let f : ℕ → ℤ × ℤ := fun n => ℓ (m + 1 + n)
  have hf : ∀ n, Planar.squareLattice.Adj (f n) (f (n + 1)) := by
    intro n
    dsimp [f]
    convert hℓ.adj (m + 1 + n) using 2
    omega
  let p : Planar.squareLattice.Walk (ℓ (m + 1)) (ℓ j) :=
    (Planar.seqWalk f hf 0 (j - (m + 1)).toNat).copy
      (by dsimp [f]; congr 1; omega) (by dsimp [f]; congr 1; omega)
  apply hfirst.isRightOf.of_walk p
  intro v hv
  rw [Walk.support_copy, Planar.mem_support_seqWalk_iff] at hv
  obtain ⟨k, hk, rfl⟩ := hv
  dsimp [f]
  rw [wall_mem_range_splice_iff S hℓ hSint]
  omega

/-- At a vertex strictly outside the replaced interval the oriented germ is unchanged. -/
theorem splice_germ {n : ℤ} (hn : n < m ∨ m' < n) :
    ∃ k, splice ℓ m m' S k = ℓ n ∧
      splice ℓ m m' S (k - 1) = ℓ (n - 1) ∧
      splice ℓ m m' S (k + 1) = ℓ (n + 1) := by
  rcases hn with hn | hn
  · exact ⟨n, splice_left S (by omega), splice_left S (by omega),
      splice_left S (by omega)⟩
  · refine ⟨n + S.length - m' + m, ?_, ?_, ?_⟩
    all_goals
      rw [splice_right S (by omega)]
      congr 1; omega

/-- A left neighbour at an unchanged germ is still on the left after splicing. -/
theorem isLeftOf_splice_of_outside (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hc : Planar.ColumnFinite ℓ) {n : ℤ} (hn : n < m ∨ m' < n) {y : ℤ × ℤ}
    (hyadj : Planar.squareLattice.Adj (ℓ n) y)
    (hyoff : y ∉ Set.range (splice ℓ m m' S)) (hy : Planar.IsLeftOf ℓ y) :
    Planar.IsLeftOf (splice ℓ m m' S) y := by
  obtain ⟨k, hk, hkprev, hknext⟩ := splice_germ S hn
  apply Planar.IsLeftNeighbor.isLeftOf (n := k)
  refine ⟨?_, hyoff, ?_⟩
  · rwa [hk]
  · rw [hk, hkprev, hknext]
    exact (Planar.isLeftOf_iff hℓ hc hyadj hy.notMem_range).mp hy

/-- A walk in the closed left side from the open wall interval to its exterior meets the chord. -/
theorem separation_from_inside (hℓ : Planar.IsLine Planar.squareLattice ℓ)
    (hc : Planar.ColumnFinite ℓ)
    (hchord : ∀ a b, Planar.squareLattice.Adj (ℓ a) (ℓ b) → b = a + 1 ∨ a = b + 1)
    (hmm' : m < m') (hS : S.IsPath)
    (hSint : ∀ v ∈ S.support, v ∈ Set.range ℓ → v = ℓ m ∨ v = ℓ m')
    (hSleft : ∀ v ∈ S.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v)
    {j l : ℤ} (hj : m < j ∧ j < m') (hl : ¬ (m < l ∧ l < m'))
    (Q : Planar.squareLattice.Walk (ℓ j) (ℓ l))
    (hQ : ∀ v ∈ Q.support, v ∈ Set.range ℓ ∨ Planar.IsLeftOf ℓ v) :
    ∃ v, v ∈ S.support ∧ v ∈ Q.support := by
  by_contra hmeet
  have havoid : ∀ v ∈ Q.support, v ∉ S.support := by
    intro v hv hvs
    exact hmeet ⟨v, hvs, hv⟩
  have hnew := splice_isLine S hℓ hmm' hS hSint
  have hcnew := splice_columnFinite S hc
  have hright := wall_isRightOf_splice S hℓ hc hchord hS hSint hSleft hj
  have hlnew : ℓ l ∈ Set.range (splice ℓ m m' S) := by
    rw [wall_mem_range_splice_iff S hℓ hSint]
    omega
  obtain ⟨y, b, hyQ, hbQ, hynew, hbnew, hyb, p, hp⟩ :=
    first_contact Q hright.notMem_range hlnew
  rcases (mem_range_splice_iff S).mp hbnew with hbS | ⟨n, hn, hnval⟩
  · exact havoid b hbQ hbS
  · have hnstrict : n < m ∨ m' < n := by
      have hbm : b ≠ ℓ m := by
        intro he; exact havoid b hbQ (he ▸ S.start_mem_support)
      have hbm' : b ≠ ℓ m' := by
        intro he; exact havoid b hbQ (he ▸ S.end_mem_support)
      have hnm : n ≠ m := by intro he; exact hbm (hnval.symm.trans (congrArg ℓ he))
      have hnm' : n ≠ m' := by intro he; exact hbm' (hnval.symm.trans (congrArg ℓ he))
      omega
    have hyold : y ∉ Set.range ℓ := by
      rintro ⟨i, rfl⟩
      have hi : ¬ (i ≤ m ∨ m' ≤ i) := by
        rwa [wall_mem_range_splice_iff S hℓ hSint] at hynew
      rw [← hnval] at hyb
      rcases hchord i n hyb with h | h <;> omega
    have hyleft := (hQ y hyQ).resolve_left hyold
    have hyleftnew := isLeftOf_splice_of_outside S hℓ hc hnstrict
      (by rw [hnval]; exact hyb.symm) hynew hyleft
    exact Planar.not_isLeftOf_and_isRightOf hnew hcnew y ⟨hyleftnew, hright.of_walk p hp⟩

end AhlbergHoffman.Ordinary.ChordSeparation
