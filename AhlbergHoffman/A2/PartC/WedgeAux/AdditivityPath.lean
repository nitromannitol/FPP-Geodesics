/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.AdditivityTurns

/-! # Sides of a wedge tested by finite geodesics -/

@[expose] public section

open SimpleGraph AhlbergHoffman.Planar Set

namespace AhlbergHoffman.A2.PartC

/-- A finite walk followed, after its endpoint, by horizontal steps. This is
only an adjacent sequence; no geodesic or simplicity assertion is made about its tail. -/
def walkExtension {x z : ℤ × ℤ} (q : grid.Walk x z) (n : ℕ) : ℤ × ℤ :=
  if n ≤ q.length then q.getVert n else (z.1 + (n - q.length : ℕ), z.2)

theorem walkExtension_eq {x z : ℤ × ℤ} (q : grid.Walk x z) {n : ℕ}
    (hn : n ≤ q.length) : walkExtension q n = q.getVert n := ite_eq_left hn

theorem walkExtension_eq_of_ge {x z : ℤ × ℤ} (q : grid.Walk x z) {n : ℕ}
    (hn : q.length ≤ n) : walkExtension q n = (z.1 + (n - q.length : ℕ), z.2) := by
  by_cases heq : n = q.length
  · subst n
    simp only [walkExtension_eq q le_rfl, Walk.getVert_length, Nat.sub_self,
      Nat.cast_zero, add_zero, Prod.eta]
  · exact ite_eq_right (by omega)

theorem walkExtension_adj {x z : ℤ × ℤ} (q : grid.Walk x z) (n : ℕ) :
    squareLattice.Adj (walkExtension q n) (walkExtension q (n + 1)) := by
  by_cases hn : n < q.length
  · rw [walkExtension_eq q hn.le, walkExtension_eq q (by omega)]
    exact Glue.grid_eq_squareLattice ▸ q.adj_getVert_succ hn
  · rw [walkExtension_eq_of_ge q (by omega), walkExtension_eq_of_ge q (by omega)]
    apply squareLattice_adj_iff.mpr
    left
    constructor
    · change z.1 + (n + 1 - q.length : ℕ) = z.1 + (n - q.length : ℕ) + 1
      rw [show n + 1 - q.length = n - q.length + 1 by omega, Nat.cast_add, Nat.cast_one]
      omega
    · rfl

theorem isRightOf_lineOfRays_iff_local_turn {ω : Config} (hω : IsMetricConfig ω)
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

theorem treeSBtw_iff_isRightOf_finite {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp g : ℕ → ℤ × ℤ} {n : ℕ}
    (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hg : ∀ k, squareLattice.Adj (g k) (g (k + 1)))
    (hginj : ∀ i j, i ≤ n → j ≤ n → g i = g j → i = j)
    (hgroot : g 0 = x)
    (hRmGTree : ∀ i j, j ≤ n → Rm i = g j → i = j ∧ ∀ k ≤ i, Rm k = g k)
    (hGRpTree : ∀ i j, i ≤ n → g i = Rp j → i = j ∧ ∀ k ≤ i, g k = Rp k)
    (hne : Rm ≠ Rp) (hn : g n ∉ Set.range Rm ∪ Set.range Rp) :
    TreeSBtw Rm g Rp ↔ IsRightOf (lineOfRays Rm Rp) (g n) := by
  have hRmRay := Glue.isRay_planar hω.1 hRm.2
  have hRpRay := Glue.isRay_planar hω.1 hRp.2
  have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hg0 : g 0 = Rm 0 := hgroot.trans hRm.1.symm
  have hRmRpTree := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
  have hline : IsLine squareLattice (lineOfRays Rm Rp) :=
    isLine_lineOfRays hRmRay hRpRay h0 hRmRpTree hne
  have hna : g n ∉ Set.range Rm := fun hz => hn (Or.inl hz)
  have hnb : g n ∉ Set.range Rp := fun hz => hn (Or.inr hz)
  have hag : Rm ≠ g := fun e => hna ⟨n, by rw [e]⟩
  have hgb : g ≠ Rp := fun e => hnb ⟨n, by rw [e]⟩
  have sag := splitIndex_spec (hRm.1.trans hgroot.symm) hag
  have sgb := splitIndex_spec (hgroot.trans hRp.1.symm) hgb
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
    · obtain ⟨rfl, hpre⟩ := hRmGTree i k hkn he.symm
      have hsplit := (splitIndex_spec (hRm.1.trans hgroot.symm) hag).2
      exact hsplit (hpre (splitIndex Rm g + 1) (by omega))
    · obtain ⟨rfl, hpre⟩ := hGRpTree k i hkn he
      have hsplit := (splitIndex_spec (hgroot.trans hRp.1.symm) hgb).2
      exact hsplit (hpre (splitIndex g Rp + 1) (by omega))
  refine treeSBtw_iff_of_turns_finite hRmRay hg hginj hRpRay hg0 h0.symm hne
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
      (isRightOf_lineOfRays_iff_local_turn hω hRm hRp hne hline hy hyline)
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
      (isRightOf_lineOfRays_iff_local_turn hω hRm hRp hne hline hy hyline)
  · intro y hy hyline
    have e0 : lineOfRays Rm Rp 0 = Rm (splitIndex Rm Rp) := by
      simpa using hnegative 0
    have eprev : lineOfRays Rm Rp (0 - 1) = Rm (splitIndex Rm Rp + 1) := by
      simpa using hnegative 1
    have enext : lineOfRays Rm Rp (0 + 1) = Rp (splitIndex Rm Rp + 1) := by
      simpa using hpositive 1
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (isRightOf_lineOfRays_iff_local_turn hω hRm hRp hne hline hy hyline)


/-- The circular position of a finite geodesic is detected at its endpoint,
provided that endpoint is off both boundary rays. -/
theorem treeSBtw_iff_isRightOf_walkExtension {ω : Config} (hω : IsMetricConfig ω)
    {x z : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hne : a ≠ b) (q : grid.Walk x z) (hq : IsGeodesic ω q)
    (hz : z ∉ range a ∪ range b) :
    TreeSBtw a (walkExtension q) b ↔ IsRightOf (lineOfRays a b) z := by
  have hend : walkExtension q q.length = z := by
    rw [walkExtension_eq q le_rfl, Walk.getVert_length]
  have hz' : walkExtension q q.length ∉ range a ∪ range b := by simpa only [hend] using hz
  suffices hs : TreeSBtw a (walkExtension q) b ↔
      IsRightOf (lineOfRays a b) (walkExtension q q.length) by
    simpa only [hend] using hs
  refine treeSBtw_iff_isRightOf_finite hω ha hb (walkExtension_adj q) ?_ ?_ ?_ ?_ hne hz'
  · intro i j hi hj heq
    rw [walkExtension_eq q hi, walkExtension_eq q hj] at heq
    exact (Glue.isPath_of_isGeodesic hω.1 hq).getVert_injOn hi hj heq
  · rw [walkExtension_eq q (Nat.zero_le _), Walk.getVert_zero]
  · intro i j hj heq
    have hhit : q.getVert j = a i := by rw [← walkExtension_eq q hj]; exact heq.symm
    obtain ⟨hji, hprefix⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq ha hj hhit
    refine ⟨hji.symm, fun k hk => ?_⟩
    rw [walkExtension_eq q (by omega)]
    exact (hprefix k (by omega)).symm
  · intro i j hi heq
    have hhit : q.getVert i = b j := by rw [← walkExtension_eq q hi]; exact heq
    obtain ⟨hij, hprefix⟩ := R418.Trap.walk_eq_ray_of_getVert_eq hω.2.2 hq hb hi hhit
    refine ⟨hij, fun k hk => ?_⟩
    rw [walkExtension_eq q (by omega)]
    exact hprefix k hk

end AhlbergHoffman.A2.PartC
