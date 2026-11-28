/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Polygon

/-! # Comparing the two sides of the closing arc with the sides of the line -/

@[expose] public section

open Set SimpleGraph AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.OuterConeArcs

theorem adj_of_mem_darts {u a b : ℤ × ℤ} {c : squareLattice.Walk u u}
    (h : (a, b) ∈ c.darts.map (·.toProd)) : squareLattice.Adj a b := by
  obtain ⟨d, hd, he⟩ := List.mem_map.mp h
  have hh := d.adj
  rwa [show d.fst = a from congrArg Prod.fst he,
    show d.snd = b from congrArg Prod.snd he] at hh

theorem winding_leftFaces_eq {u a b a' b' : ℤ × ℤ} {c : squareLattice.Walk u u}
    (hc : c.IsCycle) (h : (a, b) ∈ c.darts.map (·.toProd))
    (h' : (a', b') ∈ c.darts.map (·.toProd)) :
    winding c (leftFace a b) = winding c (leftFace a' b') := by
  obtain ⟨d, hd, he⟩ := List.mem_map.mp h
  obtain ⟨d', hd', he'⟩ := List.mem_map.mp h'
  have hh : winding c (leftFace d.fst d.snd) = winding c (leftFace d'.fst d'.snd) := by
    refine isChain_forall_eq (f := fun d : squareLattice.Dart =>
      winding c (leftFace d.fst d.snd)) (Walk.isChain_dartAdj_darts c) ?_ d hd d' hd'
    intro e he f hf hef
    have heprod : (e.fst, e.snd) ∈ c.darts.map (·.toProd) := List.mem_map.mpr ⟨e, he, rfl⟩
    have hfprod : (e.snd, f.snd) ∈ c.darts.map (·.toProd) := by
      rw [show e.snd = f.fst from hef]
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    exact (IsCycle.winding_leftFace_eq hc heprod hfprod).trans
      (by rw [show e.snd = f.fst from hef])
  simpa only [show d.fst = a from congrArg Prod.fst he,
    show d.snd = b from congrArg Prod.snd he,
    show d'.fst = a' from congrArg Prod.fst he',
    show d'.snd = b' from congrArg Prod.snd he'] using hh

theorem winding_rightFace_eq {u a b : ℤ × ℤ} {c : squareLattice.Walk u u}
    (hc : c.IsCycle) (h : (a, b) ∈ c.darts.map (·.toProd)) :
    winding c (rightFace a b) = winding c (leftFace a b) - 1 := by
  have hrev : (b, a) ∉ c.darts.map (·.toProd) := fun hh =>
    (IsCycle.ne_of_mem hc h hh) rfl
  have hnet : walkNet c a b = 1 := by
    rw [IsCycle.walkNet_eq hc, ite_eq_left h, ite_eq_right hrev, sub_zero]
  have hp := (isWindingPair_winding c).face_step a (dirIndex (b - a))
  rw [unitVec_dirIndex_sub (adj_of_mem_darts h), add_sub_cancel, hnet] at hp
  change winding c (face a (dirIndex (b - a) - 1)) =
    winding c (face a (dirIndex (b - a))) - 1
  omega

theorem winding_left_neighbor {u a b d y : ℤ × ℤ} {c : squareLattice.Walk u u}
    (hc : c.IsCycle) (hab : (a, b) ∈ c.darts.map (·.toProd))
    (hbd : (b, d) ∈ c.darts.map (·.toProd))
    (hby : squareLattice.Adj b y) (hy : y ∉ c.support)
    (hturn : CcwSBtw (d - b) (y - b) (a - b)) :
    winding c y = winding c (leftFace b d) := by
  have hne : dirIndex (a - b) ≠ dirIndex (d - b) := fun he =>
    IsCycle.ne_of_mem hc hab hbd
      (eq_of_dirIndex_sub_eq (adj_of_mem_darts hab).symm (adj_of_mem_darts hbd) he)
  have hy' : y = b + unitVec (dirIndex (y - b)) := by
    rw [unitVec_dirIndex_sub hby]
    exact (add_sub_cancel b y).symm
  have hP := isWindingPair_winding c
  have hval : winding c y = winding c (face b (dirIndex (y - b))) := by
    conv_lhs => rw [hy']
    apply hP.eq_face_of_untouched
    intro i
    rw [← hy']
    exact walkNet_eq_zero_of_notMem hy _
  rw [hval, hP.face_eq_of_turn hne (IsCycle.walkNet_unitVec hc hab hbd),
    ite_eq_left (Or.inr (show sbtw (dirIndex (d - b)) (dirIndex (y - b))
      (dirIndex (a - b)) from hturn)), sub_zero]
  rfl

end AhlbergHoffman.A2.PartC.OuterConeArcs
