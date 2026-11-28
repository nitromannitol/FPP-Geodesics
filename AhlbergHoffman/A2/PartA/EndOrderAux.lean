/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.R418.Trap.Shift
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite intersections and last visits for the circular order of ends

The statements in this file are pathwise. Unique finite geodesics imply that two
non-coalescing rays have finite intersection, even when their roots differ.
Injectivity supplies last visits to finite boxes, and adjacency puts each last
visit on the boundary of the box.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

/-- Two non-coalescing geodesic rays on the metric event have finite vertex intersection. -/
theorem finite_range_inter_of_not_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0)) (hh : h ∈ rays ω (h 0))
    (hnc : ¬ Coalesce g h) : (range g ∩ range h).Finite := by
  classical
  by_cases hmeet : ∃ i j, g i = h j
  · obtain ⟨i, j, hij⟩ := hmeet
    have hg' := R418.Trap.mem_rays_suffix hg i
    have hh' := R418.Trap.mem_rays_suffix hh j
    rw [← hij] at hh'
    have ht := Glue.treeLike_of_mem_rays hω.2.2 hg' hh'
    obtain ⟨d, hd⟩ : ∃ d, g (i + d) ≠ h (j + d) :=
      not_forall.mp (fun he => hnc ⟨i, j, he⟩)
    refine (((finite_Iio (i + d)).image g).union ((finite_Iio j).image h)).subset ?_
    rintro z ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
    by_cases hlj : l < j
    · exact Or.inr ⟨l, hlj, hl⟩
    left
    refine ⟨k, ?_, rfl⟩
    change k < i + d
    by_contra hki
    have hi : i ≤ k := by omega
    have hj : j ≤ l := by omega
    have he : g (i + (k - i)) = h (j + (l - j)) := by
      rw [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj, hl]
    have hp := (ht (k - i) (l - j) he).2 d (by omega)
    exact hd hp
  · have he : range g ∩ range h = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      exact hmeet ⟨i, j, hj.symm⟩
    rw [he]
    exact finite_empty

/-- A finite set of lattice points is contained in the interior of a sufficiently large box. -/
theorem exists_box_bound_of_finite {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    ∃ N : ℕ, ∀ z ∈ S, max |z.1| |z.2| < (N : ℤ) := by
  obtain ⟨M, hM⟩ := (hS.image (fun z => max |z.1| |z.2|)).bddAbove
  refine ⟨M.toNat + 1, fun z hz => ?_⟩
  have hm := hM (mem_image_of_mem (fun z => max |z.1| |z.2|) hz)
  have hle : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  omega

/-- A closed lattice box is finite. -/
theorem finite_box (n : ℕ) : {z : ℤ × ℤ | max |z.1| |z.2| ≤ (n : ℤ)}.Finite := by
  refine ((finite_Icc (-(n : ℤ)) n).prod (finite_Icc (-(n : ℤ)) n)).subset ?_
  intro z hz
  change max |z.1| |z.2| ≤ (n : ℤ) at hz
  have hx := abs_le.mp (le_trans (le_max_left _ _) hz)
  have hy := abs_le.mp (le_trans (le_max_right _ _) hz)
  exact ⟨hx, hy⟩

/-- An injective path starting in a box has a last visit to that box. -/
theorem exists_isLastVisit_of_injective {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    {n : ℕ} (h0 : max |(g 0).1| |(g 0).2| ≤ (n : ℤ)) :
    ∃ k, IsLastVisit g n k := by
  classical
  let S := {k : ℕ | max |(g k).1| |(g k).2| ≤ (n : ℤ)}
  have hS : S.Finite := (finite_box n).preimage (f := g) hg.injOn
  have hne : S.Nonempty := ⟨0, h0⟩
  have hk : sSup S ∈ S := hne.csSup_mem hS
  refine ⟨sSup S, hk, fun j hj => ?_⟩
  by_contra h
  have hjS : j ∈ S := not_lt.mp h
  have := le_csSup hS.bddAbove hjS
  omega

/-- An injective path has last visits to every sufficiently large box. -/
theorem eventually_exists_isLastVisit_of_injective {g : ℕ → ℤ × ℤ}
    (hg : Function.Injective g) : ∀ᶠ n : ℕ in atTop, ∃ k, IsLastVisit g n k := by
  refine eventually_atTop.mpr ⟨(max |(g 0).1| |(g 0).2|).toNat, fun n hn => ?_⟩
  apply exists_isLastVisit_of_injective hg
  have := Int.self_le_toNat (max |(g 0).1| |(g 0).2|)
  omega

/-- A last visit of a nearest-neighbour path lies on the boundary of the box. -/
theorem _root_.AhlbergHoffman.A2.IsLastVisit.max_abs_eq {g : ℕ → ℤ × ℤ} {n k : ℕ} (hk : IsLastVisit g n k)
    (hadj : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) :
    max |(g k).1| |(g k).2| = (n : ℤ) := by
  have hnext := hk.2 (k + 1) (by omega)
  have hstep := hadj k
  rw [Planar.squareLattice_adj_iff] at hstep
  have hx := abs_le.mp (le_trans (le_max_left _ _) hk.1)
  have hy := abs_le.mp (le_trans (le_max_right _ _) hk.1)
  apply le_antisymm hk.1
  by_contra hn
  have hx' : |(g k).1| < (n : ℤ) := lt_of_le_of_lt (le_max_left _ _) (not_le.mp hn)
  have hy' : |(g k).2| < (n : ℤ) := lt_of_le_of_lt (le_max_right _ _) (not_le.mp hn)
  have hx'' := abs_lt.mp hx'
  have hy'' := abs_lt.mp hy'
  have hb : max |(g (k + 1)).1| |(g (k + 1)).2| ≤ (n : ℤ) := by
    rw [max_le_iff, abs_le, abs_le]
    omega
  omega

/-- Last-visit indices are monotone in the radius. -/
theorem _root_.AhlbergHoffman.A2.IsLastVisit.le_of_radius_le {g : ℕ → ℤ × ℤ} {n m k l : ℕ}
    (hk : IsLastVisit g n k) (hl : IsLastVisit g m l) (hnm : n ≤ m) : k ≤ l := by
  by_contra h
  have hafter := hl.2 k (by omega)
  have hinside := hk.1
  omega

theorem _root_.AhlbergHoffman.A2.IsLastVisit.radius_le_max_abs {g : ℕ → ℤ × ℤ} {n k i : ℕ} (hk : IsLastVisit g n k)
    (hadj : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (hi : k ≤ i) :
    (n : ℤ) ≤ max |(g i).1| |(g i).2| := by
  rcases eq_or_lt_of_le hi with rfl | hi
  · exact le_of_eq (hk.max_abs_eq hadj).symm
  · exact (hk.2 i hi).le

theorem _root_.AhlbergHoffman.A2.IsLastVisit.ne_zero {g : ℕ → ℤ × ℤ} {n k : ℕ} (hk : IsLastVisit g n k)
    (hadj : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (hn : 0 < n) : g k ≠ 0 := by
  intro hz
  have he := hk.max_abs_eq hadj
  rw [hz] at he
  simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, max_self] at he
  omega

/-- A box containing every common vertex separates the tails after last visits. -/
theorem disjoint_tails_of_box_containing_intersection {g h : ℕ → ℤ × ℤ}
    (hg : Planar.IsRay Planar.squareLattice g) {B n k l : ℕ}
    (hB : ∀ z ∈ range g ∩ range h, max |z.1| |z.2| < (B : ℤ)) (hBn : B ≤ n)
    (hk : IsLastVisit g n k) :
    ∀ i j, k ≤ i → l ≤ j → g i ≠ h j := by
  intro i j hi _ he
  have hlow := hk.radius_le_max_abs hg.adj hi
  have hupp := hB (g i) ⟨⟨i, rfl⟩, ⟨j, he.symm⟩⟩
  omega

/-- A last visit eventually occurs after any prescribed finite prefix. -/
theorem eventually_le_isLastVisit (g : ℕ → ℤ × ℤ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, IsLastVisit g n k → K ≤ k := by
  refine eventually_atTop.mpr ⟨(max |(g K).1| |(g K).2|).toNat, fun n hn k hk => ?_⟩
  by_contra h
  have hafter := hk.2 K (by omega)
  have := Int.self_le_toNat (max |(g K).1| |(g K).2|)
  omega

end AhlbergHoffman.A2.PartA
