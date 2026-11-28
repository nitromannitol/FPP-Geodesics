/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.SideTestAux
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides

public section

open Filter Set

namespace AhlbergHoffman.A2.Prescribed

open Planar PartA PartC

private theorem sideTest_isRightOf_iff_local_turn {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hne : a ≠ b) (hline : IsLine squareLattice (lineOfRays a b)) {n : ℤ} {y : ℤ × ℤ}
    (hy : squareLattice.Adj (lineOfRays a b n) y)
    (hyline : y ∉ Set.range (lineOfRays a b)) :
    IsRightOf (lineOfRays a b) y ↔
      CcwSBtw (lineOfRays a b (n - 1) - lineOfRays a b n) (y - lineOfRays a b n)
        (lineOfRays a b (n + 1) - lineOfRays a b n) := by
  constructor
  · intro hright
    rcases isLeftNeighbor_or_isRightNeighbor hline hy hyline with hleft | hright'
    · exact False.elim (not_isLeftOf_and_isRightOf_lineOfRays hω ha hb hne y
        ⟨hleft.isLeftOf, hright⟩)
    · exact hright'.2.2
  · intro hturn
    exact IsRightNeighbor.isRightOf ⟨hy, hyline, hturn⟩

/-- The proof of `PartC.treeSBtw_iff_isRightOf_lineOfRays` only needs the third
ray to be a simple lattice ray compatible with the two rooted branches. Geodesicity
is used for the bounding branches and for their Jordan separation. -/
theorem sideTest_treeSBtw_iff_isRightOf {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp g : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hgRay : Planar.IsRay squareLattice g) (hg0 : g 0 = Rm 0)
    (hRmGTree : TreeLike Rm g) (hGRpTree : TreeLike g Rp)
    (hne : Rm ≠ Rp) {n : ℕ} (hn : g n ∉ Set.range Rm ∪ Set.range Rp) :
    TreeSBtw Rm g Rp ↔ IsRightOf (lineOfRays Rm Rp) (g n) := by
  have hRmRay := Glue.isRay_planar hω.1 hRm.2
  have hRpRay := Glue.isRay_planar hω.1 hRp.2
  have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hRmRpTree := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
  have hline : IsLine squareLattice (lineOfRays Rm Rp) :=
    isLine_lineOfRays hRmRay hRpRay h0 hRmRpTree hne
  have hna : g n ∉ Set.range Rm := fun hz => hn (Or.inl hz)
  have hnb : g n ∉ Set.range Rp := fun hz => hn (Or.inr hz)
  have hag : Rm ≠ g := fun e => hna ⟨n, by rw [e]⟩
  have hgb : g ≠ Rp := fun e => hnb ⟨n, by rw [e]⟩
  have sag := splitIndex_spec hg0.symm hag
  have sgb := splitIndex_spec (hg0.trans h0) hgb
  have hnag : splitIndex Rm g < n := by
    by_contra h
    simp only [not_lt] at h
    exact hna ⟨n, sag.1 n h⟩
  have hngb : splitIndex g Rp < n := by
    by_contra h
    simp only [not_lt] at h
    exact hnb ⟨n, (sgb.1 n h).symm⟩
  have hnegative : ∀ m : ℕ, lineOfRays Rm Rp (-(m : ℤ)) =
      Rm (splitIndex Rm Rp + m) := lineOfRays_neg' h0 hne
  have hpositive : ∀ m : ℕ, lineOfRays Rm Rp (m : ℤ) =
      Rp (splitIndex Rm Rp + m) := lineOfRays_natCast Rm Rp
  have hstem : ∀ k, k < splitIndex Rm Rp → Rm k ∉ Set.range (lineOfRays Rm Rp) := by
    intro k hk hz
    rcases mem_range_lineOfRays hz with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · have : k = i := (Glue.isRay_planar hω.1 hRm.2).injective he
      omega
    · obtain ⟨e, hpref⟩ := hRmRpTree k i he
      omega
  have hoff : ∀ k, splitIndex Rm g < k → splitIndex g Rp < k → k ≤ n →
      g k ∉ Set.range (lineOfRays Rm Rp) := by
    intro k hkg hkp hkn hz
    rcases mem_range_lineOfRays hz with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · obtain ⟨rfl, hpre⟩ := hRmGTree i k he.symm
      have hsplit := (splitIndex_spec hg0.symm hag).2
      exact hsplit (hpre (splitIndex Rm g + 1) (by omega))
    · obtain ⟨rfl, hpre⟩ := hGRpTree k i he
      have hsplit := (splitIndex_spec (hg0.trans h0) hgb).2
      exact hsplit (hpre (splitIndex g Rp + 1) (by omega))
  refine treeSBtw_iff_of_turns hRmRay hgRay hRpRay hg0 h0.symm hne
    hag hgb
    (IsRightOf (lineOfRays Rm Rp)) (Set.range (lineOfRays Rm Rp))
    (fun u v p hp => isRightOf_iff_of_walk p hp) (K := n) ?_ ?_ ?_ hstem
    hnag.le hngb.le hnag hngb hoff
  · intro k hk hkK y hy hyline
    let j := k - splitIndex Rm Rp
    have hj : 1 ≤ j := by dsimp [j]; omega
    have e0 : lineOfRays Rm Rp (-(j : ℤ)) = Rm k := by
      rw [hnegative]; dsimp [j]; congr 1; omega
    have eprev : lineOfRays Rm Rp (-(j : ℤ) + 1) = Rm (k - 1) := by
      have ej : (-(j : ℤ) + 1) = -((j - 1 : ℕ) : ℤ) := by dsimp [j]; omega
      rw [ej, hnegative]
      dsimp [j]
      congr 1; omega
    have enext : lineOfRays Rm Rp (-(j : ℤ) - 1) = Rm (k + 1) := by
      have ej : (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := by dsimp [j]; omega
      rw [ej, hnegative]
      dsimp [j]
      congr 1; omega
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (sideTest_isRightOf_iff_local_turn hω hRm hRp hne hline hy hyline)
  · intro k hk hkK y hy hyline
    let j := k - splitIndex Rm Rp
    have e0 : lineOfRays Rm Rp (j : ℤ) = Rp k := by
      rw [hpositive]; dsimp [j]; congr 1; omega
    have eprev : lineOfRays Rm Rp ((j : ℤ) - 1) = Rp (k - 1) := by
      have ej : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by dsimp [j]; omega
      rw [ej, hpositive]
      apply congrArg Rp
      dsimp [j]
      omega
    have enext : lineOfRays Rm Rp ((j : ℤ) + 1) = Rp (k + 1) := by
      have ej : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
      rw [ej, hpositive]
      apply congrArg Rp
      dsimp [j]
      omega
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (sideTest_isRightOf_iff_local_turn hω hRm hRp hne hline hy hyline)
  · intro y hy hyline
    have e0 : lineOfRays Rm Rp 0 = Rm (splitIndex Rm Rp) := by
      simpa using hnegative 0
    have eprev : lineOfRays Rm Rp (0 - 1) = Rm (splitIndex Rm Rp + 1) := by
      simpa using hnegative 1
    have enext : lineOfRays Rm Rp (0 + 1) = Rp (splitIndex Rm Rp + 1) := by
      simpa using hpositive 1
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (sideTest_isRightOf_iff_local_turn hω hRm hRp hne hline hy hyline)

end AhlbergHoffman.A2.Prescribed
