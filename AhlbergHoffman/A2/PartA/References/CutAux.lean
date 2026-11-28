/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.Infra.Planar.Lattice

/-!
# Periodic minimal cuts for the eight axial and diagonal normals
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

private def stairCut (m j : ℤ) : ℤ × ℤ := (-(j / 2), m + j / 2 + j % 2)

private lemma remBounds (z : ℤ) : 0 ≤ z % 2 ∧ z % 2 < 2 := by
  constructor
  · exact Int.emod_nonneg z (by norm_num)
  · simpa using (Int.emod_lt_abs z (by norm_num : (2 : ℤ) ≠ 0))

private lemma remCases (z : ℤ) : z % 2 = 0 ∨ z % 2 = 1 := by
  have hb := remBounds z
  omega

private lemma stairStepDataEven (j : ℤ) (h : j % 2 = 0) :
    (j + 1) / 2 = j / 2 ∧ (j + 1) % 2 = 1 := by
  have hd := Int.emod_add_mul_ediv j 2
  have hd1 := Int.emod_add_mul_ediv (j + 1) 2
  have hr1 := remCases (j + 1)
  constructor
  · have hj : j + 1 = 1 + 2 * (j / 2) := by omega
    rw [hj, Int.add_mul_ediv_left 1 (j / 2) (by norm_num : (2 : ℤ) ≠ 0)]
    omega
  · omega

private lemma stairStepDataOdd (j : ℤ) (h : j % 2 = 1) :
    (j + 1) / 2 = j / 2 + 1 ∧ (j + 1) % 2 = 0 := by
  have hd := Int.emod_add_mul_ediv j 2
  have hd1 := Int.emod_add_mul_ediv (j + 1) 2
  have hr1 := remCases (j + 1)
  constructor
  · have hj : j + 1 = 2 + 2 * (j / 2) := by omega
    rw [hj, Int.add_mul_ediv_left 2 (j / 2) (by norm_num : (2 : ℤ) ≠ 0)]
    omega
  · omega

private theorem stairCut_step (m j : ℤ) :
    stairCut m (j + 1) = stairCut m j + (if j % 2 = 0 then (0, 1) else (-1, 0)) := by
  rcases remCases j with h | h
  · have hs := stairStepDataEven j h
    simp [stairCut, h, hs.1, hs.2]
  · have hs := stairStepDataOdd j h
    simp [stairCut, h, hs.1, hs.2, add_comm, add_left_comm]

private lemma stairShiftData (j : ℤ) : (j + 2) / 2 = j / 2 + 1 ∧ (j + 2) % 2 = j % 2 := by
  have hd := Int.emod_add_mul_ediv j 2
  have hd2 := Int.emod_add_mul_ediv (j + 2) 2
  have hr := remCases j
  have hr2 := remCases (j + 2)
  constructor
  · rcases hr with h | h
    · have heq : j + 2 = 2 + 2 * (j / 2) := by omega
      rw [heq, Int.add_mul_ediv_left 2 (j / 2) (by norm_num : (2 : ℤ) ≠ 0)]
      omega
    · have heq : j + 2 = 3 + 2 * (j / 2) := by omega
      rw [heq, Int.add_mul_ediv_left 3 (j / 2) (by norm_num : (2 : ℤ) ≠ 0)]
      omega
  · omega

private theorem stairCut_period (m j : ℤ) :
    stairCut m (j + 2) = stairCut m j + (-1, 1) := by
  have hs := stairShiftData j
  simp [stairCut, hs.1, hs.2, add_assoc, add_comm, add_left_comm]

private theorem stairCut_distance (m : ℤ) (i j : ℤ) (h : i ≤ j) :
    |(stairCut m j).1 - (stairCut m i).1| +
      |(stairCut m j).2 - (stairCut m i).2| = j - i := by
  have hi := Int.emod_add_mul_ediv i 2
  have hj := Int.emod_add_mul_ediv j 2
  have hq : i / 2 ≤ j / 2 := by
    rcases remCases i with hi0 | hi1 <;> rcases remCases j with hj0 | hj1 <;> omega
  rcases remCases i with hi0 | hi1 <;> rcases remCases j with hj0 | hj1
  all_goals
    simp only [stairCut]
    have hy : 0 ≤ (j / 2 + j % 2) - (i / 2 + i % 2) := by omega
    rw [abs_of_nonpos (show -(j / 2) - -(i / 2) ≤ 0 by linarith)]
    rw [abs_of_nonneg (show 0 ≤ (m + j / 2 + j % 2) - (m + i / 2 + i % 2) by linarith)]
    omega

private theorem stairCut_range (m : ℤ) :
    Set.range (stairCut m) = {z | m ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ m + 1} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    rcases remCases j with h | h
    · simp [stairCut, h]
    · simp only [stairCut, h]
      constructor <;> linarith
  · intro hz
    change m ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ m + 1 at hz
    have hsum : z.1 + z.2 = m ∨ z.1 + z.2 = m + 1 := by omega
    rcases hsum with hsum | hsum
    · let j : ℤ := 2 * (z.2 - m)
      have hj : j / 2 = z.2 - m ∧ j % 2 = 0 := by
        dsimp [j]
        have hd := Int.emod_add_mul_ediv (2 * (z.2 - m)) 2
        rcases remCases (2 * (z.2 - m)) with h | h <;> omega
      refine ⟨j, ?_⟩
      simp only [stairCut]
      rw [hj.1, hj.2]
      apply Prod.ext <;> simp
      omega
    · let j : ℤ := 2 * (z.2 - m) - 1
      have hj : j / 2 = z.2 - m - 1 ∧ j % 2 = 1 := by
        dsimp [j]
        have hd := Int.emod_add_mul_ediv (2 * (z.2 - m) - 1) 2
        rcases remCases (2 * (z.2 - m) - 1) with h | h <;> omega
      refine ⟨j, ?_⟩
      simp only [stairCut]
      rw [hj.1, hj.2]
      apply Prod.ext <;> simp <;> omega

private theorem stairCut_isLine (m : ℤ) : Planar.IsLine Planar.squareLattice (stairCut m) := by
  refine ⟨?_, ?_⟩
  · intro j
    have hs := stairCut_step m j
    rw [Planar.squareLattice_adj]
    by_cases h : j % 2 = 0
    · rw [ite_eq_left h] at hs
      rw [hs]
      simp
    · rw [ite_eq_right h] at hs
      rw [hs]
      simp
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdist := stairCut_distance m i j (le_of_lt hlt)
      rw [hij] at hdist
      simp at hdist
      omega
    · have hdist := stairCut_distance m j i (le_of_lt hgt)
      rw [hij] at hdist
      simp at hdist
      omega

private theorem stairCut_reverse_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice (fun j => stairCut m (-j)) := by
  refine ⟨?_, ?_⟩
  · intro j
    have h := (stairCut_isLine m).adj (-j - 1)
    rw [show (-j - 1) + 1 = -j by omega] at h
    rw [show -(j + 1) = -j - 1 by omega]
    exact h.symm
  · intro i j hij
    have h : stairCut m (-i) = stairCut m (-j) := hij
    exact neg_injective ((stairCut_isLine m).injective h)

private theorem line_negFirst {f : ℤ → ℤ × ℤ}
    (hf : Planar.IsLine Planar.squareLattice f) :
    Planar.IsLine Planar.squareLattice (fun j => (- (f j).1, (f j).2)) := by
  refine ⟨?_, ?_⟩
  · intro j
    have hAdj := hf.adj j
    rw [Planar.squareLattice_adj] at hAdj ⊢
    have hx : -(f j).1 - -(f (j + 1)).1 = -((f j).1 - (f (j + 1)).1) := by ring
    rw [hx, abs_neg]
    exact hAdj
  · intro i j hij
    have h1 : -(f i).1 = -(f j).1 := by simpa using congrArg Prod.fst hij
    have h2 : (f i).2 = (f j).2 := by simpa using congrArg Prod.snd hij
    apply hf.injective
    exact Prod.ext (neg_injective h1) h2

private theorem line_negSecond {f : ℤ → ℤ × ℤ}
    (hf : Planar.IsLine Planar.squareLattice f) :
    Planar.IsLine Planar.squareLattice (fun j => ((f j).1, - (f j).2)) := by
  refine ⟨?_, ?_⟩
  · intro j
    have hAdj := hf.adj j
    rw [Planar.squareLattice_adj] at hAdj ⊢
    have hy : -(f j).2 - -(f (j + 1)).2 = -((f j).2 - (f (j + 1)).2) := by ring
    rw [hy, abs_neg]
    exact hAdj
  · intro i j hij
    have h1 : (f i).1 = (f j).1 := by simpa using congrArg Prod.fst hij
    have h2 : -(f i).2 = -(f j).2 := by simpa using congrArg Prod.snd hij
    apply hf.injective
    exact Prod.ext h1 (neg_injective h2)

private theorem line_negBoth {f : ℤ → ℤ × ℤ}
    (hf : Planar.IsLine Planar.squareLattice f) :
    Planar.IsLine Planar.squareLattice (fun j => (- (f j).1, - (f j).2)) := by
  refine ⟨?_, ?_⟩
  · intro j
    have hAdj := hf.adj j
    rw [Planar.squareLattice_adj] at hAdj ⊢
    have hx : -(f j).1 - -(f (j + 1)).1 = -((f j).1 - (f (j + 1)).1) := by ring
    have hy : -(f j).2 - -(f (j + 1)).2 = -((f j).2 - (f (j + 1)).2) := by ring
    rw [hx, hy, abs_neg, abs_neg]
    exact hAdj
  · intro i j hij
    have h1 : -(f i).1 = -(f j).1 := by simpa using congrArg Prod.fst hij
    have h2 : -(f i).2 = -(f j).2 := by simpa using congrArg Prod.snd hij
    apply hf.injective
    exact Prod.ext (neg_injective h1) (neg_injective h2)

private theorem stairCut_negBoth_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice (fun j => (- (stairCut m j).1, - (stairCut m j).2)) :=
  line_negBoth (stairCut_isLine m)

private theorem stairCut_flipSecond_reverse_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice
      (fun j => ((stairCut m (-j)).1, - (stairCut m (-j)).2)) :=
  line_negSecond (stairCut_reverse_isLine m)

private theorem stairCut_negFirst_reverse_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice
      (fun j => (- (stairCut m (-j)).1, (stairCut m (-j)).2)) :=
  line_negFirst (stairCut_reverse_isLine m)

private theorem stairCut_mem_iff (m : ℤ) (z : ℤ × ℤ) :
    z ∈ Set.range (stairCut m) ↔ m ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ m + 1 := by
  rw [stairCut_range]
  simp only [Set.mem_ofPred_eq]

private theorem stairCut_reverse_period (m j : ℤ) :
    stairCut m (-j - 2) = stairCut m (-j) + (1, -1) := by
  have h := stairCut_period m (-j - 2)
  rw [show -j - 2 + 2 = -j by omega] at h
  apply Prod.ext
  · have hfst := congrArg Prod.fst h
    change (stairCut m (-j)).1 = (stairCut m (-j - 2)).1 - 1 at hfst
    change (stairCut m (-j - 2)).1 = (stairCut m (-j)).1 + 1
    omega
  · have hsnd := congrArg Prod.snd h
    change (stairCut m (-j)).2 = (stairCut m (-j - 2)).2 + 1 at hsnd
    change (stairCut m (-j - 2)).2 = (stairCut m (-j)).2 - 1
    omega

private theorem stairCut_reverse_distance (m : ℤ) (i j : ℤ) (h : i ≤ j) :
    |(stairCut m (-j)).1 - (stairCut m (-i)).1| +
      |(stairCut m (-j)).2 - (stairCut m (-i)).2| = j - i := by
  have hbase := stairCut_distance m (-j) (-i) (by omega)
  have hcoords :
      |(stairCut m (-j)).1 - (stairCut m (-i)).1| +
        |(stairCut m (-j)).2 - (stairCut m (-i)).2| = (-i) - (-j) := by
    simpa only [abs_sub_comm] using hbase
  calc
    _ = (-i) - (-j) := hcoords
    _ = j - i := by omega

private theorem stairCut_negBoth_range (m : ℤ) :
    Set.range (fun j => (- (stairCut m j).1, - (stairCut m j).2)) =
      {z | m ≤ -z.1 - z.2 ∧ -z.1 - z.2 ≤ m + 1} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    have hb := (stairCut_mem_iff m (stairCut m j)).1 ⟨j, rfl⟩
    simpa using hb
  · intro hz
    change m ≤ (-z.1) + (-z.2) ∧ (-z.1) + (-z.2) ≤ m + 1 at hz
    have hb := hz
    have hrange : (-z.1, -z.2) ∈ Set.range (stairCut m) :=
      (stairCut_mem_iff m (-z.1, -z.2)).2 hb
    rcases hrange with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have h := congrArg (fun w : ℤ × ℤ => (-w.1, -w.2)) hj
    simpa using h

private theorem stairCut_flipSecond_reverse_range (m : ℤ) :
    Set.range (fun j => ((stairCut m (-j)).1, - (stairCut m (-j)).2)) =
      {z | m ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ m + 1} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    have hb := (stairCut_mem_iff m (stairCut m (-j))).1 ⟨-j, rfl⟩
    simpa using hb
  · intro hz
    change m ≤ z.1 + (-z.2) ∧ z.1 + (-z.2) ≤ m + 1 at hz
    have hb := hz
    have hrange : (z.1, -z.2) ∈ Set.range (stairCut m) :=
      (stairCut_mem_iff m (z.1, -z.2)).2 hb
    rcases hrange with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := congrArg (fun w : ℤ × ℤ => (w.1, -w.2)) hk
    simpa using h

private theorem stairCut_negFirst_reverse_range (m : ℤ) :
    Set.range (fun j => (- (stairCut m (-j)).1, (stairCut m (-j)).2)) =
      {z | m ≤ -z.1 + z.2 ∧ -z.1 + z.2 ≤ m + 1} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    have hb := (stairCut_mem_iff m (stairCut m (-j))).1 ⟨-j, rfl⟩
    simpa using hb
  · intro hz
    change m ≤ (-z.1) + z.2 ∧ (-z.1) + z.2 ≤ m + 1 at hz
    have hb := hz
    have hrange : (-z.1, z.2) ∈ Set.range (stairCut m) :=
      (stairCut_mem_iff m (-z.1, z.2)).2 hb
    rcases hrange with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := congrArg (fun w : ℤ × ℤ => (-w.1, w.2)) hk
    simpa using h

private theorem stairCut_negBoth_period (m j : ℤ) :
    (- (stairCut m (j + 2)).1, - (stairCut m (j + 2)).2) =
      (- (stairCut m j).1, - (stairCut m j).2) + (1, -1) := by
  have h := stairCut_period m j
  apply Prod.ext
  · have hfst := congrArg Prod.fst h
    change (stairCut m (j + 2)).1 = (stairCut m j).1 - 1 at hfst
    change -(stairCut m (j + 2)).1 = -(stairCut m j).1 + 1
    omega
  · have hsnd := congrArg Prod.snd h
    change (stairCut m (j + 2)).2 = (stairCut m j).2 + 1 at hsnd
    change -(stairCut m (j + 2)).2 = -(stairCut m j).2 - 1
    omega

private theorem stairCut_flipSecond_reverse_period (m j : ℤ) :
    ((stairCut m (-(j + 2))).1, - (stairCut m (-(j + 2))).2) =
      ((stairCut m (-j)).1, - (stairCut m (-j)).2) + (1, 1) := by
  have h := stairCut_reverse_period m j
  rw [show -(j + 2) = -j - 2 by omega]
  apply Prod.ext
  · have hfst := congrArg Prod.fst h
    change (stairCut m (-j - 2)).1 = (stairCut m (-j)).1 + 1 at hfst
    change (stairCut m (-j - 2)).1 = (stairCut m (-j)).1 + 1
    exact hfst
  · have hsnd := congrArg Prod.snd h
    change (stairCut m (-j - 2)).2 = (stairCut m (-j)).2 - 1 at hsnd
    change -(stairCut m (-j - 2)).2 = -(stairCut m (-j)).2 + 1
    omega

private theorem stairCut_negFirst_reverse_period (m j : ℤ) :
    (- (stairCut m (-(j + 2))).1, (stairCut m (-(j + 2))).2) =
      (- (stairCut m (-j)).1, (stairCut m (-j)).2) + (-1, -1) := by
  have h := stairCut_reverse_period m j
  rw [show -(j + 2) = -j - 2 by omega]
  apply Prod.ext
  · have hfst := congrArg Prod.fst h
    change (stairCut m (-j - 2)).1 = (stairCut m (-j)).1 + 1 at hfst
    change -(stairCut m (-j - 2)).1 = -(stairCut m (-j)).1 - 1
    omega
  · have hsnd := congrArg Prod.snd h
    change (stairCut m (-j - 2)).2 = (stairCut m (-j)).2 - 1 at hsnd
    change (stairCut m (-j - 2)).2 = (stairCut m (-j)).2 - 1
    exact hsnd

private theorem stairCut_negBoth_distance (m : ℤ) (i j : ℤ) (h : i ≤ j) :
    |-(stairCut m j).1 - (-(stairCut m i).1)| +
      |-(stairCut m j).2 - (-(stairCut m i).2)| = j - i := by
  have hbase := stairCut_distance m i j h
  simpa only [show -(stairCut m j).1 - (-(stairCut m i).1) =
      -((stairCut m j).1 - (stairCut m i).1) by ring,
    show -(stairCut m j).2 - (-(stairCut m i).2) =
      -((stairCut m j).2 - (stairCut m i).2) by ring, abs_neg] using hbase

private theorem stairCut_flipSecond_reverse_distance (m : ℤ) (i j : ℤ) (h : i ≤ j) :
    |(stairCut m (-j)).1 - (stairCut m (-i)).1| +
      |-(stairCut m (-j)).2 - (-(stairCut m (-i)).2)| = j - i := by
  have hbase := stairCut_reverse_distance m i j h
  simpa only [show -(stairCut m (-j)).2 - (-(stairCut m (-i)).2) =
      -((stairCut m (-j)).2 - (stairCut m (-i)).2) by ring, abs_neg] using hbase

private theorem stairCut_negFirst_reverse_distance (m : ℤ) (i j : ℤ) (h : i ≤ j) :
    |-(stairCut m (-j)).1 - (-(stairCut m (-i)).1)| +
      |(stairCut m (-j)).2 - (stairCut m (-i)).2| = j - i := by
  have hbase := stairCut_reverse_distance m i j h
  simpa only [show -(stairCut m (-j)).1 - (-(stairCut m (-i)).1) =
      -((stairCut m (-j)).1 - (stairCut m (-i)).1) by ring, abs_neg] using hbase

private def verticalCut (m j : ℤ) : ℤ × ℤ := (m, j)

private def negativeVerticalCut (m j : ℤ) : ℤ × ℤ := (-m, -j)

private def horizontalCut (m j : ℤ) : ℤ × ℤ := (-j, m)

private def negativeHorizontalCut (m j : ℤ) : ℤ × ℤ := (j, -m)

private theorem verticalCut_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice (verticalCut m) := by
  refine ⟨?_, ?_⟩
  · intro j
    rw [Planar.squareLattice_adj_iff]
    simp [verticalCut]
  · intro i j hij
    simpa [verticalCut] using congrArg Prod.snd hij

private theorem horizontalCut_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice (horizontalCut m) := by
  refine ⟨?_, ?_⟩
  · intro j
    rw [Planar.squareLattice_adj_iff]
    simp [horizontalCut]
    omega
  · intro i j hij
    apply neg_injective
    simpa [horizontalCut] using congrArg Prod.fst hij

private theorem negativeVerticalCut_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice (negativeVerticalCut m) := by
  change Planar.IsLine Planar.squareLattice (fun j => (-m, -j))
  simpa [verticalCut] using line_negBoth (verticalCut_isLine m)

private theorem negativeHorizontalCut_isLine (m : ℤ) :
    Planar.IsLine Planar.squareLattice (negativeHorizontalCut m) := by
  change Planar.IsLine Planar.squareLattice (fun j => (j, -m))
  simpa [horizontalCut] using line_negBoth (horizontalCut_isLine m)

private theorem verticalCut_range (m : ℤ) :
    Set.range (verticalCut m) = {z | z.1 = m} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro hz
    change z.1 = m at hz
    refine ⟨z.2, ?_⟩
    apply Prod.ext
    · exact hz.symm
    · rfl

private theorem negativeVerticalCut_range (m : ℤ) :
    Set.range (negativeVerticalCut m) = {z | z.1 = -m} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro hz
    change z.1 = -m at hz
    refine ⟨-z.2, ?_⟩
    apply Prod.ext
    · exact hz.symm
    · change -(-z.2) = z.2
      omega

private theorem horizontalCut_range (m : ℤ) :
    Set.range (horizontalCut m) = {z | z.2 = m} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro hz
    change z.2 = m at hz
    refine ⟨-z.1, ?_⟩
    apply Prod.ext
    · change -(-z.1) = z.1
      omega
    · exact hz.symm

private theorem negativeHorizontalCut_range (m : ℤ) :
    Set.range (negativeHorizontalCut m) = {z | z.2 = -m} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro hz
    change z.2 = -m at hz
    refine ⟨z.1, ?_⟩
    apply Prod.ext
    · rfl
    · exact hz.symm

private theorem verticalCut_distance (m i j : ℤ) (h : i ≤ j) :
    |(verticalCut m j).1 - (verticalCut m i).1| +
      |(verticalCut m j).2 - (verticalCut m i).2| = j - i := by
  simp [verticalCut, abs_of_nonneg (show 0 ≤ j - i by omega)]

private theorem negativeVerticalCut_distance (m i j : ℤ) (h : i ≤ j) :
    |(negativeVerticalCut m j).1 - (negativeVerticalCut m i).1| +
      |(negativeVerticalCut m j).2 - (negativeVerticalCut m i).2| = j - i := by
  change |(-m) - (-m)| + |(-j) - (-i)| = j - i
  rw [show (-j) - (-i) = i - j by omega]
  rw [abs_of_nonpos (show i - j ≤ 0 by omega)]
  simp

private theorem horizontalCut_distance (m i j : ℤ) (h : i ≤ j) :
    |(horizontalCut m j).1 - (horizontalCut m i).1| +
      |(horizontalCut m j).2 - (horizontalCut m i).2| = j - i := by
  change |(-j) - (-i)| + |m - m| = j - i
  rw [show (-j) - (-i) = i - j by omega]
  rw [abs_of_nonpos (show i - j ≤ 0 by omega)]
  simp

private theorem negativeHorizontalCut_distance (m i j : ℤ) (h : i ≤ j) :
    |(negativeHorizontalCut m j).1 - (negativeHorizontalCut m i).1| +
      |(negativeHorizontalCut m j).2 - (negativeHorizontalCut m i).2| = j - i := by
  change |j - i| + |(-m) - (-m)| = j - i
  simp [abs_of_nonneg (show 0 ≤ j - i by omega)]

theorem exists_periodic_minimal_cut (n : ℤ × ℤ) (hn : n ∈ eightNormals) :
    ∃ (c : ℤ → ℤ → ℤ × ℤ) (ℓ : ℤ), 1 ≤ ℓ ∧ ℓ ≤ 2 ∧ c 0 0 = 0 ∧
      (∀ m, Planar.IsLine Planar.squareLattice (c m)) ∧
      (∀ m, Set.range (c m) =
        {z | m ≤ normalCoord n z ∧ normalCoord n z ≤ m + cutThickness n}) ∧
      (∀ m j, c m (j + ℓ) = c m j + (-n.2, n.1)) ∧
      ∀ m i j, i ≤ j →
        |(c m j).1 - (c m i).1| + |(c m j).2 - (c m i).2| = j - i := by
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨verticalCut, 1, by norm_num, by norm_num, ?_, verticalCut_isLine, ?_, ?_, ?_⟩
    · simp [verticalCut]
    · intro m
      rw [verticalCut_range]
      ext z
      simp [normalCoord, cutThickness]
      omega
    · intro m j
      apply Prod.ext <;> simp [verticalCut]
    · exact verticalCut_distance
  · refine ⟨horizontalCut, 1, by norm_num, by norm_num, ?_, horizontalCut_isLine, ?_, ?_, ?_⟩
    · simp [horizontalCut]
    · intro m
      rw [horizontalCut_range]
      ext z
      simp [normalCoord, cutThickness]
      omega
    · intro m j
      apply Prod.ext <;> simp [horizontalCut]
      omega
    · exact horizontalCut_distance
  · refine ⟨negativeVerticalCut, 1, by norm_num, by norm_num, ?_, negativeVerticalCut_isLine, ?_, ?_, ?_⟩
    · simp [negativeVerticalCut]
    · intro m
      rw [negativeVerticalCut_range]
      ext z
      simp [normalCoord, cutThickness]
      omega
    · intro m j
      apply Prod.ext <;> simp [negativeVerticalCut]
      omega
    · exact negativeVerticalCut_distance
  · refine ⟨negativeHorizontalCut, 1, by norm_num, by norm_num, ?_, negativeHorizontalCut_isLine, ?_, ?_, ?_⟩
    · simp [negativeHorizontalCut]
    · intro m
      rw [negativeHorizontalCut_range]
      ext z
      simp [normalCoord, cutThickness]
      omega
    · intro m j
      apply Prod.ext <;> simp [negativeHorizontalCut]
    · exact negativeHorizontalCut_distance
  · refine ⟨stairCut, 2, by norm_num, by norm_num, ?_, stairCut_isLine, ?_, ?_, ?_⟩
    · simp [stairCut]
    · intro m
      rw [stairCut_range]
      ext z
      simp [normalCoord, cutThickness]
    · exact stairCut_period
    · exact stairCut_distance
  · refine ⟨fun m j => ((stairCut m (-j)).1, -(stairCut m (-j)).2),
      2, by norm_num, by norm_num, ?_, stairCut_flipSecond_reverse_isLine, ?_, ?_, ?_⟩
    · simp [stairCut]
    · intro m
      rw [stairCut_flipSecond_reverse_range]
      ext z
      simp [normalCoord, cutThickness]
      omega
    · exact stairCut_flipSecond_reverse_period
    · exact stairCut_flipSecond_reverse_distance
  · refine ⟨fun m j => (-(stairCut m (-j)).1, (stairCut m (-j)).2),
      2, by norm_num, by norm_num, ?_, stairCut_negFirst_reverse_isLine, ?_, ?_, ?_⟩
    · simp [stairCut]
    · intro m
      rw [stairCut_negFirst_reverse_range]
      ext z
      simp [normalCoord, cutThickness]
    · exact stairCut_negFirst_reverse_period
    · exact stairCut_negFirst_reverse_distance
  · refine ⟨fun m j => (-(stairCut m j).1, -(stairCut m j).2),
      2, by norm_num, by norm_num, ?_, stairCut_negBoth_isLine, ?_, ?_, ?_⟩
    · simp [stairCut]
    · intro m
      rw [stairCut_negBoth_range]
      ext z
      simp [normalCoord, cutThickness]
      omega
    · exact stairCut_negBoth_period
    · exact stairCut_negBoth_distance

end AhlbergHoffman.A2.PartA
