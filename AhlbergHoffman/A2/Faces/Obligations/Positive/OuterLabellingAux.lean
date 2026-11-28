/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Obligations.Order.CcwInsert
public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints
public import AhlbergHoffman.Infra.Planar.Lattice
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Helpers for the outer labelling

Straight lattice half-lines along the first axis, their finite meeting with a ray whose directions
lie in a closed set at positive distance from the axis direction, and the combinatorics of
inserting the half-line into a counterclockwise list of three ends.
-/

public section

open Filter Set

namespace AhlbergHoffman.A2.Faces

/-- The straight lattice half-line `k ↦ (s k, 0)` for `s = ±1` is a planar ray. -/
theorem outerLabelling_axisRay (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Planar.IsRay Planar.squareLattice (fun k : ℕ => (s * (k : ℤ), (0 : ℤ))) := by
  refine ⟨fun n => ?_, fun a b hab => ?_⟩
  · rw [Planar.squareLattice_adj_iff]
    rcases hs with rfl | rfl
    · exact Or.inl ⟨by push_cast; ring, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by push_cast; ring, rfl⟩))
  · have h1 : s * (a : ℤ) = s * (b : ℤ) := congrArg Prod.fst hab
    rcases hs with rfl | rfl <;> omega

/-- Far along the straight half-line the normalized points are constant. -/
theorem outerLabelling_unitDir_axis (s : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    unitDir (s * (k : ℤ), (0 : ℤ)) = unitDir (s, (0 : ℤ)) := by
  have hz : toPlane (s * (k : ℤ), (0 : ℤ)) = (k : ℝ) • toPlane (s, (0 : ℤ)) := by
    ext i
    fin_cases i <;> (simp [toPlane]; try ring)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold unitDir
  rw [hz, norm_smul, Real.norm_of_nonneg hk'.le, smul_smul]
  by_cases h0 : ‖toPlane (s, (0 : ℤ))‖ = 0
  · have : toPlane (s, (0 : ℤ)) = 0 := norm_eq_zero.mp h0
    simp [this]
  · congr 1
    field_simp

/-- One of the two axis directions has nonpositive inner product with `w`. -/
theorem outerLabelling_exists_axis (w : Plane) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ inner ℝ (unitDir (s, (0 : ℤ))) w ≤ 0 := by
  have hn : ∀ s : ℤ, (s = 1 ∨ s = -1) → unitDir (s, (0 : ℤ)) = (s : ℝ) • toPlane (1, (0 : ℤ)) := by
    intro s hs
    have h1 : toPlane (s, (0 : ℤ)) = (s : ℝ) • toPlane (1, (0 : ℤ)) := by
      ext i
      fin_cases i <;> simp [toPlane]
    have h2 : ‖toPlane (s, (0 : ℤ))‖ = 1 := by
      rcases hs with rfl | rfl <;> simp [EuclideanSpace.norm_eq, toPlane]
    unfold unitDir
    rw [h2, inv_one, one_smul, h1]
  rcases le_total (inner ℝ (toPlane (1, (0 : ℤ))) w) 0 with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hn 1 (Or.inl rfl)]
    simpa [inner_smul_left] using h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hn (-1) (Or.inr rfl)]
    simp only [Int.cast_neg, Int.cast_one, inner_smul_left, conj_trivial]
    linarith

/-- A ray whose limit directions lie in `S`, and a path whose points after the first have constant
normalization `e` at positive distance from `S`, meet in finitely many points. -/
theorem outerLabelling_finite_inter {g h : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    {S : Set Plane} {e : Plane} (hdir : dir g ⊆ S) (hε : 0 < Metric.infDist e S)
    (hh : ∀ k : ℕ, 1 ≤ k → unitDir (h k) = e) :
    (range g ∩ range h).Finite := by
  have hopen : IsOpen {u : Plane | Metric.infDist u S < Metric.infDist e S} :=
    isOpen_lt (Metric.continuous_infDist_pt S) continuous_const
  have hev := PartB.Late.eventually_unitDir_mem_of_dir_subset hg hopen (fun u hu => by
    change Metric.infDist u S < Metric.infDist e S
    rw [Metric.infDist_zero_of_mem (hdir hu)]
    exact hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine (((finite_Iio N).image g).union (Set.finite_singleton (h 0))).subset ?_
  rintro z ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
  by_cases hkN : k < N
  · exact Or.inl ⟨k, hkN, rfl⟩
  · right
    by_cases hm0 : m = 0
    · subst hm0
      exact hm.symm
    · exfalso
      have h1 := hN k (not_lt.mp hkN)
      change Metric.infDist (unitDir (g k)) S < Metric.infDist e S at h1
      rw [← hm, hh m (Nat.one_le_iff_ne_zero.mpr hm0)] at h1
      exact lt_irrefl _ h1

/-- An injective ray meeting `h` finitely often does not coalesce with it. -/
theorem outerLabelling_not_coalesce {g h : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (hfin : (range g ∩ range h).Finite) : ¬ Coalesce g h := by
  rintro ⟨i, j, hij⟩
  have hsub : range (fun k => g (i + k)) ⊆ range g ∩ range h := by
    rintro z ⟨k, rfl⟩
    exact ⟨⟨i + k, rfl⟩, ⟨j + k, (hij k).symm⟩⟩
  have hinj : Function.Injective (fun k => g (i + k)) := fun a b hab =>
    Nat.add_left_cancel (hg hab)
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

/-- Three rays with pairwise distinct ends in counterclockwise order form a counterclockwise list. -/
theorem outerLabelling_isCCWEndList_triple {a b c : ℕ → ℤ × ℤ} (hab : ¬ Coalesce a b)
    (hac : ¬ Coalesce a c) (hbc : ¬ Coalesce b c) (h : EndsCCW a b c) :
    IsCCWEndList [a, b, c] := by
  refine ⟨by simp [hab, hac, hbc], fun i j k hij hjk hk => ?_⟩
  have hk3 : k < 3 := by simpa using hk
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  have hk2 : k = 2 := by omega
  subst hi hj hk2
  exact h

/-- Cutting at the inserted ray: after inserting `h` into a counterclockwise list `[a, b, c]` at a
position `j` with `1 ≤ j ≤ 3`, either `a, b, c` and `a, b, h`, or `b, c, a` and `b, c, h`, are
counterclockwise. -/
theorem outerLabelling_cases {a b c h : ℕ → ℤ × ℤ} (hL : IsCCWEndList [a, b, c]) {j : ℕ}
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (hins : IsCCWEndList ([a, b, c].insertIdx j h)) :
    (EndsCCW a b c ∧ EndsCCW a b h) ∨ (EndsCCW b c a ∧ EndsCCW b c h) := by
  have habc : EndsCCW a b c := hL.endsCCW (i := 0) (j := 1) (k := 2) (by omega) (by omega)
    (by simp)
  interval_cases j
  · right
    simp only [List.insertIdx_succ_cons, List.insertIdx_zero] at hins
    have h1 := hins.endsCCW (i := 1) (j := 2) (k := 3) (by omega) (by omega) (by simp)
    exact ⟨habc.rotate, h1.rotate⟩
  · left
    simp only [List.insertIdx_succ_cons, List.insertIdx_zero] at hins
    have h1 := hins.endsCCW (i := 0) (j := 1) (k := 2) (by omega) (by omega) (by simp)
    exact ⟨habc, h1⟩
  · left
    simp only [List.insertIdx_succ_cons, List.insertIdx_zero] at hins
    have h1 := hins.endsCCW (i := 0) (j := 1) (k := 3) (by omega) (by omega) (by simp)
    exact ⟨habc, h1⟩

/-- Inserting a straight ray `h` that meets three non-coalescing rays finitely often into their
counterclockwise order, and cutting there, gives a labelling with `a, b, c` and `a, b, h`
counterclockwise, up to a rotation. -/
theorem outerLabelling_insert_cases {a b c h : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay Planar.squareLattice a) (hb : Planar.IsRay Planar.squareLattice b)
    (hc : Planar.IsRay Planar.squareLattice c) (hh : Planar.IsRay Planar.squareLattice h)
    (hab : ¬ Coalesce a b) (hac : ¬ Coalesce a c) (hbc : ¬ Coalesce b c)
    (hab' : (range a ∩ range b).Finite) (hac' : (range a ∩ range c).Finite)
    (hbc' : (range b ∩ range c).Finite)
    (hha : (range h ∩ range a).Finite) (hhb : (range h ∩ range b).Finite)
    (hhc : (range h ∩ range c).Finite)
    (hnha : ¬ Coalesce h a) (hnhb : ¬ Coalesce h b) (hnhc : ¬ Coalesce h c)
    (hccw : EndsCCW a b c) :
    (EndsCCW a b c ∧ EndsCCW a b h) ∨ (EndsCCW b c a ∧ EndsCCW b c h) := by
  have hL : IsCCWEndList [a, b, c] := outerLabelling_isCCWEndList_triple hab hac hbc hccw
  obtain ⟨j, hj3, hj1, hins⟩ := exists_insertIdx_isCCWEndList [a, b, c] h
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    hh (by simp [List.pairwise_cons, hab', hac', hbc'])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hha
        · exact hhb
        · exact hhc)
    hL (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl | rfl <;> assumption)
  exact outerLabelling_cases hL (hj1.resolve_left (by simp))
    (by simpa using hj3) hins

end AhlbergHoffman.A2.Faces
