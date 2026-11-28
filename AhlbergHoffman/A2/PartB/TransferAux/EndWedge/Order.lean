/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Tails
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Splice
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides

/-!
# Cross-root circular order and the lattice sides of a boundary line

The polygon separation theorem replaces column finiteness in the rooted
side criterion. Splicing to a late tail then allows the third ray to have
an arbitrary root. These are lattice side statements; no plane-component
identification is assumed.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

/-- If the two sides are disjoint, a neighbor off the line belongs to its
right side exactly when the local turn places it there. -/
theorem isRightOf_iff_of_disjoint_sides {ℓ : ℤ → ℤ × ℤ}
    (hℓ : IsLine squareLattice ℓ)
    (hsep : ∀ z, ¬ (IsLeftOf ℓ z ∧ IsRightOf ℓ z))
    {n : ℤ} {y : ℤ × ℤ} (hy : squareLattice.Adj (ℓ n) y) (hyO : y ∉ range ℓ) :
    IsRightOf ℓ y ↔ CcwSBtw (ℓ (n - 1) - ℓ n) (y - ℓ n) (ℓ (n + 1) - ℓ n) := by
  constructor
  · intro hright
    rcases isLeftNeighbor_or_isRightNeighbor hℓ hy hyO with hleft | hright'
    · exact False.elim (hsep y ⟨hleft.isLeftOf, hright⟩)
    · exact hright'.2.2
  · intro hturn
    exact (show IsRightNeighbor ℓ n y from ⟨hy, hyO, hturn⟩).isRightOf

/-- The rooted side criterion with disjoint sides in place of the
column-finiteness premise of the original lattice API. -/
theorem treeSBtw_iff_isRightOf_of_disjoint_sides {a g b : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (hg : Planar.IsRay squareLattice g) (hb : Planar.IsRay squareLattice b) (hga : g 0 = a 0) (hba : b 0 = a 0)
    (hag : TreeLike a g) (hgb : TreeLike g b) (hab : TreeLike a b) (hne : a ≠ b)
    (hsep : ∀ z, ¬ (IsLeftOf (lineOfRays a b) z ∧ IsRightOf (lineOfRays a b) z)) {n : ℕ} (hn : g n ∉ Set.range a ∪ Set.range b) :
    TreeSBtw a g b ↔ IsRightOf (lineOfRays a b) (g n) := by
  have hL := isLine_lineOfRays ha hb hba.symm hab hne
  have hna : g n ∉ Set.range a := fun h => hn (Or.inl h)
  have hnb : g n ∉ Set.range b := fun h => hn (Or.inr h)
  have hag' : a ≠ g := fun e => hna ⟨n, by rw [e]⟩
  have hgb' : g ≠ b := fun e => hnb ⟨n, by rw [e]⟩
  have sag := splitIndex_spec hga.symm hag'
  have sgb := splitIndex_spec (hga.trans hba.symm) hgb'
  have hneg : ∀ m : ℕ, lineOfRays a b (-(m : ℤ)) = a (splitIndex a b + m) :=
    lineOfRays_neg' hba.symm hne
  have hpos : ∀ m : ℕ, lineOfRays a b (m : ℤ) = b (splitIndex a b + m) := lineOfRays_natCast a b
  have hnag : splitIndex a g < n := by
    by_contra h; simp only [not_lt] at h; exact hna ⟨n, sag.1 n h⟩
  have hngb : splitIndex g b < n := by
    by_contra h; simp only [not_lt] at h; exact hnb ⟨n, (sgb.1 n h).symm⟩
  refine treeSBtw_iff_of_turns ha hg hb hga hba hne hag' hgb'
    (IsRightOf (lineOfRays a b)) (Set.range (lineOfRays a b))
    (fun u v p hp => isRightOf_iff_of_walk p hp) (K := n) ?_ ?_ ?_ ?_ hnag.le hngb.le hnag hngb ?_
  · intro k hk _ y hy hyO
    have e0 : lineOfRays a b (-((k - splitIndex a b : ℕ) : ℤ)) = a k := by
      rw [hneg]; congr 1; omega
    have e1 : lineOfRays a b (-((k - splitIndex a b : ℕ) : ℤ) - 1) = a (k + 1) := by
      rw [show -((k - splitIndex a b : ℕ) : ℤ) - 1 = -((k - splitIndex a b + 1 : ℕ) : ℤ) by
        push_cast; ring, hneg]; congr 1; omega
    have e2 : lineOfRays a b (-((k - splitIndex a b : ℕ) : ℤ) + 1) = a (k - 1) := by
      rw [show -((k - splitIndex a b : ℕ) : ℤ) + 1 = -((k - splitIndex a b - 1 : ℕ) : ℤ) by
        omega, hneg]; congr 1; omega
    rw [← e0] at hy
    rw [isRightOf_iff_of_disjoint_sides hL hsep hy hyO, e0, e1, e2]
  · intro k hk _ y hy hyO
    have e0 : lineOfRays a b ((k - splitIndex a b : ℕ) : ℤ) = b k := by
      rw [hpos]; congr 1; omega
    have e1 : lineOfRays a b (((k - splitIndex a b : ℕ) : ℤ) - 1) = b (k - 1) := by
      rw [show ((k - splitIndex a b : ℕ) : ℤ) - 1 = ((k - splitIndex a b - 1 : ℕ) : ℤ) by omega,
        hpos]; congr 1; omega
    have e2 : lineOfRays a b (((k - splitIndex a b : ℕ) : ℤ) + 1) = b (k + 1) := by
      rw [show ((k - splitIndex a b : ℕ) : ℤ) + 1 = ((k - splitIndex a b + 1 : ℕ) : ℤ) by
        push_cast; ring, hpos]; congr 1; omega
    rw [← e0] at hy
    rw [isRightOf_iff_of_disjoint_sides hL hsep hy hyO, e0, e1, e2]
  · intro y hy hyO
    have e0 : lineOfRays a b 0 = a (splitIndex a b) := by
      have := hneg 0; simpa using this
    have e1 : lineOfRays a b (0 - 1) = a (splitIndex a b + 1) := by
      have := hneg 1; simpa using this
    have e2 : lineOfRays a b (0 + 1) = b (splitIndex a b + 1) := by
      have := hpos 1; simpa using this
    rw [← e0] at hy
    rw [isRightOf_iff_of_disjoint_sides hL hsep hy hyO, e0, e1, e2]
  · intro k hk hmem
    rcases mem_range_lineOfRays hmem with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · have := ha.injective e; omega
    · have := (hab k i e).1; omega
  · intro k h1 h2 _ hk
    rcases mem_range_lineOfRays hk with ⟨i, -, e⟩ | ⟨i, -, e⟩
    · exact hag.ne_of_lt_right hga.symm hag' (i := i) h1 e.symm
    · exact hgb.ne_of_lt_left (hga.trans hba.symm) hgb' (j := i) h2 e


/-- For a ray rooted anywhere, strict end order between two geodesic
boundaries is equivalent to eventual membership in the right lattice side
of their line. -/
theorem endsCCW_iff_eventually_isRightOf_lineOfRays {ω : Config}
    (hω : IsMetricConfig ω) {v x : ℤ × ℤ} {a h k : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω v) (hh : h ∈ rays ω v) (hne : a ≠ h)
    (hk : k ∈ rays ω x) (hnca : ¬ Coalesce k a) (hnch : ¬ Coalesce k h) :
    EndsCCW a k h ↔ ∀ᶠ j in atTop, IsRightOf (lineOfRays a h) (k j) := by
  have hap := Glue.isRay_planar hω.1 ha.2
  have hhp := Glue.isRay_planar hω.1 hh.2
  have hkp := Glue.isRay_planar hω.1 hk.2
  have hroot : a 0 = h 0 := ha.1.trans hh.1.symm
  have hat := Glue.treeLike_of_mem_rays hω.2.2 ha hh
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_notMem_range_of_not_coalesce hω ha hk hnca).and
      (eventually_notMem_range_of_not_coalesce hω hh hk hnch))
  let b : ℕ → ℤ × ℤ := fun n => k (N + n)
  have hbp : Planar.IsRay squareLattice b := PartC.isRay_shift hkp N
  have hbdisj : ∀ (c : ℕ → ℤ × ℤ), (c = a ∨ c = h) → Disjoint (range b) (range c) := by
    intro c hc
    refine Set.disjoint_left.2 ?_
    rintro z ⟨n, rfl⟩ hz
    rcases hc with rfl | rfl
    · exact (hN (N + n) (by omega)).1 hz
    · exact (hN (N + n) (by omega)).2 hz
  obtain ⟨p, hp, -⟩ := hω.2.2 v (b 0)
  have havoid : ∀ j ≤ 0, p.getVert j ∉ range b := by
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0, SimpleGraph.Walk.getVert_zero]
    intro hv
    exact Set.disjoint_left.1 (hbdisj a (Or.inl rfl)) hv ⟨0, ha.1⟩
  obtain ⟨q, I, J, -, hI, hq0, hqp, hpre, htail⟩ :=
    exists_planar_ray_of_walk_to_ray p (Glue.isPath_of_isGeodesic hω.1 hp) hbp
      ⟨0, rfl⟩ 0 havoid
  have hcqk : Coalesce q k := by
    refine ⟨I, N + J, fun n => ?_⟩
    rw [htail]
    change k (N + (J + n)) = k (N + J + n)
    rw [Nat.add_assoc]
  have hqa : q ≠ a := by
    intro he
    exact hnca (PartA.coalesce_symmetric (he ▸ hcqk))
  have hqh : q ≠ h := by
    intro he
    exact hnch (PartA.coalesce_symmetric (he ▸ hcqk))
  have hqat := treeLike_of_geodesic_splice hω hp ha hI hpre htail (hbdisj a (Or.inl rfl))
  have hqht := treeLike_of_geodesic_splice hω hp hh hI hpre htail (hbdisj h (Or.inr rfl))
  have hqa0 : q 0 = a 0 := hq0.trans ha.1.symm
  have hqh0 : h 0 = a 0 := hroot.symm
  have hends : EndsCCW a k h ↔ TreeSBtw a q h := by
    constructor
    · intro ho
      have hoq : EndsCCW a q h :=
        ((PartA.endsCCW_congr_coalesce_aux hcqk).2 ho.rotate).rotate.rotate
      exact PartA.treeSBtw_of_endsCCW hap hqp hhp hqa0 hqh0
        (PartC.treeLike_symm hqat) hqht hat hne hqa.symm hqh hoq
    · intro ht
      have hoq := PartC.endsCCW_of_treeSBtw hap hqp hhp hqa0 hqh0
        (PartC.treeLike_symm hqat) hqht hat hne hqa.symm hqh ht
      exact ((PartA.endsCCW_congr_coalesce_aux hcqk).1 hoq.rotate).rotate.rotate
  have hqI : q I = k (N + J) := by
    simpa only [Nat.add_zero] using htail 0
  have hqoff : q I ∉ range a ∪ range h := by
    rw [hqI]
    exact fun hc => hc.elim (hN (N + J) (by omega)).1 (hN (N + J) (by omega)).2
  have hside : TreeSBtw a q h ↔ IsRightOf (lineOfRays a h) (k (N + J)) := by
    rw [← hqI]
    exact treeSBtw_iff_isRightOf_of_disjoint_sides hap hqp hhp hqa0 hqh0
      (PartC.treeLike_symm hqat) hqht hat hne
      (PartC.not_isLeftOf_and_isRightOf_lineOfRays hω ha hh hne) hqoff
  have hconstant : ∀ j ≥ N, IsRightOf (lineOfRays a h) (k (N + J)) ↔
      IsRightOf (lineOfRays a h) (k j) := by
    intro j hj
    have hoff : ∀ l ≥ N, k l ∉ range (lineOfRays a h) := by
      intro l hl hc
      have hc' := range_lineOfRays_subset a h hc
      exact hc'.elim (hN l hl).1 (hN l hl).2
    rcases le_total (N + J) j with hle | hle
    · exact isRightOf_iff_of_seq hkp.adj hle (fun l hl _ => hoff l (by omega))
    · exact (isRightOf_iff_of_seq hkp.adj hle (fun l hl _ => hoff l (by omega))).symm
  refine hends.trans (hside.trans ⟨?_, ?_⟩)
  · intro hs
    exact eventually_atTop.2 ⟨N, fun j hj => (hconstant j hj).1 hs⟩
  · intro hs
    obtain ⟨j, hj, hNj⟩ := (hs.and (eventually_ge_atTop N)).exists
    exact (hconstant j hNj).2 hj

end AhlbergHoffman.A2.PartB.Transfer
