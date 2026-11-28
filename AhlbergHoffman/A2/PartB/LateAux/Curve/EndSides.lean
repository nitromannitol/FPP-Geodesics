/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Curve.LatticeSides
public import AhlbergHoffman.A2.PartB.LateAux.Curve.Splice
public import AhlbergHoffman.A2.PartB.TransferAux.EndWedge.Order

/-!
# Circular order and sides for simple lattice rays

The boundary rays and the cross-root ray need not be geodesics. The third
ray is assumed disjoint from both boundaries.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman.Planar

/-- Cross-root strict end order is the right lattice side, without a metric
or geodesicity assumption. -/
theorem endsCCW_iff_isRightOf_of_disjoint
    {a b g : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (hb : Planar.IsRay squareLattice b) (hg : Planar.IsRay squareLattice g)
    (hroot : b 0 = a 0) (hab : TreeLike a b) (hne : a ≠ b)
    (hga : Disjoint (range g) (range a)) (hgb : Disjoint (range g) (range b)) :
    EndsCCW a g b ↔ IsRightOf (lineOfRays a b) (g 0) := by
  obtain ⟨q, hq, hq0, haq, hqb, hqg⟩ :=
    exists_rooted_ray_treeLike_of_disjoint ha hb hg hroot hab hga hgb
  obtain ⟨I, J, htail⟩ := hqg
  have hmeet : q I = g J := by simpa only [Nat.add_zero] using htail 0
  have hneqaq : a ≠ q := by
    intro he
    exact disjoint_left.mp hga ⟨J, rfl⟩ ⟨I, he.symm ▸ hmeet⟩
  have hneqqb : q ≠ b := by
    intro he
    exact disjoint_left.mp hgb ⟨J, rfl⟩ ⟨I, he ▸ hmeet⟩
  have hqg' : Coalesce q g := ⟨I, J, htail⟩
  have hends : EndsCCW a g b ↔ EndsCCW a q b := by
    constructor
    · intro ho
      exact ((PartA.endsCCW_congr_coalesce_aux hqg').mpr ho.rotate).rotate.rotate
    · intro ho
      exact ((PartA.endsCCW_congr_coalesce_aux hqg').mp ho.rotate).rotate.rotate
  have htree : EndsCCW a q b ↔ TreeSBtw a q b :=
    PartA.endsCCW_iff_treeSBtw ha hq hb hq0 hroot haq hqb hab hne hneqaq hneqqb
  have hgoff : ∀ n, g n ∉ range a ∪ range b := by
    rintro n (hn | hn)
    · exact disjoint_left.mp hga ⟨n, rfl⟩ hn
    · exact disjoint_left.mp hgb ⟨n, rfl⟩ hn
  have hqoff : q I ∉ range a ∪ range b := hmeet ▸ hgoff J
  have hside : TreeSBtw a q b ↔ IsRightOf (lineOfRays a b) (g J) := by
    rw [← hmeet]
    exact Transfer.treeSBtw_iff_isRightOf_of_disjoint_sides ha hq hb hq0 hroot
      haq hqb hab hne
      (not_isLeftOf_and_isRightOf_lineOfRays_of_treeLike ha hb hroot.symm hab hne) hqoff
  have hconstant : IsRightOf (lineOfRays a b) (g 0) ↔
      IsRightOf (lineOfRays a b) (g J) :=
    isRightOf_iff_of_seq hg.adj (Nat.zero_le J) (fun n _ _ hn =>
      hgoff n (range_lineOfRays_subset a b hn))
  exact hends.trans (htree.trans (hside.trans hconstant.symm))

/-- Once a ray avoids both boundaries, its strict end order is its eventual
right lattice side. The finite prefixes may intersect either boundary. -/
theorem endsCCW_iff_eventually_isRightOf_of_eventually_disjoint
    {a b g : ℕ → ℤ × ℤ} (ha : Planar.IsRay squareLattice a)
    (hb : Planar.IsRay squareLattice b) (hg : Planar.IsRay squareLattice g)
    (hroot : b 0 = a 0) (hab : TreeLike a b) (hne : a ≠ b)
    (hoff : ∀ᶠ n in atTop, g n ∉ range a ∪ range b) :
    EndsCCW a g b ↔ ∀ᶠ n in atTop, IsRightOf (lineOfRays a b) (g n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hoff
  let k : ℕ → ℤ × ℤ := fun n => g (N + n)
  have hk : Planar.IsRay squareLattice k :=
    ⟨fun n => by simpa only [k, Nat.add_assoc] using hg.adj (N + n),
      fun _ _ he => Nat.add_left_cancel (hg.injective he)⟩
  have hka : Disjoint (range k) (range a) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨n, rfl⟩ hz
    exact hN _ (by omega) (Or.inl hz)
  have hkb : Disjoint (range k) (range b) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨n, rfl⟩ hz
    exact hN _ (by omega) (Or.inr hz)
  have hkg : Coalesce k g := ⟨0, N, fun n => by simp only [Nat.zero_add, k]⟩
  have he : EndsCCW a g b ↔ EndsCCW a k b := by
    constructor
    · intro ho
      exact ((PartA.endsCCW_congr_coalesce_aux hkg).mpr ho.rotate).rotate.rotate
    · intro ho
      exact ((PartA.endsCCW_congr_coalesce_aux hkg).mp ho.rotate).rotate.rotate
  have hs : EndsCCW a k b ↔ IsRightOf (lineOfRays a b) (g N) :=
    endsCCW_iff_isRightOf_of_disjoint ha hb hk hroot hab hne hka hkb
  have hconstant : ∀ n ≥ N, IsRightOf (lineOfRays a b) (g N) ↔
      IsRightOf (lineOfRays a b) (g n) := by
    intro n hn
    exact isRightOf_iff_of_seq hg.adj hn (fun j hj _ hm =>
      hN j hj (range_lineOfRays_subset a b hm))
  refine he.trans (hs.trans ⟨?_, ?_⟩)
  · intro hside
    exact eventually_atTop.mpr ⟨N, fun n hn => (hconstant n hn).mp hside⟩
  · intro hside
    obtain ⟨n, hn, hNn⟩ := (hside.and (eventually_ge_atTop N)).exists
    exact (hconstant n hNn).mpr hn

end AhlbergHoffman.A2.PartB.Late
