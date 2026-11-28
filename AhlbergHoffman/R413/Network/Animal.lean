/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Network.Bad
public import CurvatureVariance.Infra.Kesten.Walks
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Int.Interval

/-!
# Star animals and large bad components

The *star graph* joins vertices at sup distance one. A *star animal* of `u` is the vertex set of
a walk of the star graph from `u`.

* `mem_animals`: a star animal of `u` with `m` vertices is the vertex set of a walk from `u` of
  length at most `2m - 2` (a depth-first traversal), so it lies in the finite family
  `animals u m`;
* `card_animals_le`: `#(animals u m) ≤ 8 · 64^m` (the animal count; walks of length `k` in a
  graph of degree `8` number at most `8^k`);
* `measure_bigBadComponent_le`: if `4 F(M, ∞) ≤ θ^9`, the probability that the bad
  star component of `u` has at least `h` vertices is at most `∑_{m ≥ h} 8 (64θ)^m`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

/-- The star graph: distinct vertices at sup distance one. -/
def starGraph : SimpleGraph (ℤ × ℤ) where
  Adj v w := v ≠ w ∧ |v.1 - w.1| ≤ 1 ∧ |v.2 - w.2| ≤ 1
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

instance : DecidableRel starGraph.Adj := fun v w =>
  inferInstanceAs (Decidable (v ≠ w ∧ |v.1 - w.1| ≤ 1 ∧ |v.2 - w.2| ≤ 1))

/-- The star neighbourhood of a vertex. -/
def starNbhd (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (v.1 - 1) (v.1 + 1) ×ˢ Finset.Icc (v.2 - 1) (v.2 + 1)).erase v

theorem mem_starNbhd {v w : ℤ × ℤ} : w ∈ starNbhd v ↔ starGraph.Adj v w := by
  simp only [starNbhd, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, starGraph, abs_le]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨Ne.symm h1, ⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨Ne.symm h1, ⟨by omega, by omega⟩, by omega, by omega⟩

instance : starGraph.LocallyFinite := fun v =>
  Fintype.ofFinset (starNbhd v) fun _ => mem_starNbhd

theorem card_starNbhd_le (v : ℤ × ℤ) : (starNbhd v).card ≤ 8 := by
  rw [starNbhd, Finset.card_erase_of_mem (by simp), Finset.card_product, Int.card_Icc,
    Int.card_Icc]
  have e1 : v.1 + 1 + 1 - (v.1 - 1) = 3 := by ring
  have e2 : v.2 + 1 + 1 - (v.2 - 1) = 3 := by ring
  rw [e1, e2]
  rfl

theorem starGraph_degree_le (v : ℤ × ℤ) : starGraph.degree v ≤ 8 := by
  have : starGraph.neighborFinset v = starNbhd v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, mem_starNbhd]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this]
  exact card_starNbhd_le v

/-! ### Star animals -/

/-- The sup-box of radius `k` about `u`. -/
def supBox (u : ℤ × ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (u.1 - k, u.2 - k) (u.1 + k, u.2 + k)

/-- A star walk of length `k` ends in the sup-box of radius `k`. -/
theorem mem_supBox_of_walk {u w : ℤ × ℤ} (p : starGraph.Walk u w) :
    w ∈ supBox u p.length := by
  induction p with
  | nil => simp [supBox]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := abs_le.1 h.2.1
    have h3 := abs_le.1 h.2.2
    simp only [supBox, Finset.mem_Icc, Prod.le_def] at ih ⊢
    push_cast
    omega

/-- The star animals of `u` with at most `m` vertices are among these sets. -/
noncomputable def animals (u : ℤ × ℤ) (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range (2 * m + 1)).biUnion fun k =>
    (supBox u k).biUnion fun v =>
      (starGraph.finsetWalkLength k u v).image fun p => p.support.toFinset

theorem mem_animals {u w : ℤ × ℤ} (γ : starGraph.Walk u w) :
    γ.support.toFinset ∈ animals u γ.support.toFinset.card := by
  obtain ⟨v, Γ, hΓ, hlen⟩ := CurvatureVariance.Infra.Kesten.exists_walk_support_eq_image
    (G := starGraph) (H := starGraph) id (fun x y h => Or.inr h) γ
  simp only [Finset.image_id] at hΓ hlen
  simp only [animals, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨Γ.length, by omega, v, ?_, Γ, ?_, hΓ⟩
  · simpa using mem_supBox_of_walk Γ
  · exact SimpleGraph.mem_finsetWalkLength_iff.2 rfl

theorem geom_eight_le (n : ℕ) : ∑ k ∈ Finset.range n, 8 ^ k ≤ 8 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- **The animal count.** -/
theorem card_animals_le (u : ℤ × ℤ) (m : ℕ) : (animals u m).card ≤ 8 * 64 ^ m := by
  calc (animals u m).card
      ≤ ∑ k ∈ Finset.range (2 * m + 1), ((supBox u k).biUnion fun v =>
          (starGraph.finsetWalkLength k u v).image fun p => p.support.toFinset).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (2 * m + 1), ∑ v ∈ supBox u k,
          (starGraph.finsetWalkLength k u v).card :=
        Finset.sum_le_sum fun k _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun v _ => Finset.card_image_le)
    _ ≤ ∑ k ∈ Finset.range (2 * m + 1), 8 ^ k :=
        Finset.sum_le_sum fun k _ =>
          CurvatureVariance.Infra.Kesten.sum_card_finsetWalkLength_le starGraph_degree_le k u _
    _ ≤ 8 ^ (2 * m + 1) := geom_eight_le _
    _ = 8 * 64 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring

/-! ### Large bad components (2.3) -/

/-- The bad star component of `u` has at least `h` vertices: some star walk from `u` through bad
vertices visits at least `h` vertices. -/
def BigBadComponent (M : ℝ≥0) (h : ℕ) (u : ℤ × ℤ) : Set Config :=
  {ω | ∃ (w : ℤ × ℤ) (γ : starGraph.Walk u w), (∀ x ∈ γ.support, IsBad M ω x) ∧
    h ≤ γ.support.toFinset.card}

/-- **Large bad components are unlikely**: if `4 F(M, ∞) ≤ θ^9`, the bad star component of `u` has at least `h`
vertices with probability at most `∑_{m ≥ h} 8 (64θ)^m`. -/
theorem measure_bigBadComponent_le {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {M : ℝ≥0} {θ : ℝ≥0∞} (hθ : θ ≤ 1)
    (hM : 4 * F (Ioi M) ≤ θ ^ 9) (h : ℕ) (u : ℤ × ℤ) :
    P (BigBadComponent M h u) ≤ ∑' m : ℕ, 8 * (64 * θ) ^ (h + m) := by
  classical
  have hsub : BigBadComponent M h u ⊆ ⋃ m : ℕ, ⋃ A ∈ (animals u (h + m)).filter
      (fun A => A.card = h + m), {ω : Config | ∀ v ∈ A, IsBad M ω v} := by
    rintro ω ⟨w, γ, hbad, hcard⟩
    refine mem_iUnion.2 ⟨γ.support.toFinset.card - h, mem_iUnion₂.2 ⟨γ.support.toFinset, ?_, ?_⟩⟩
    · rw [Finset.mem_filter, show h + (γ.support.toFinset.card - h) = γ.support.toFinset.card by
        omega]
      exact ⟨mem_animals γ, rfl⟩
    · intro v hv
      exact hbad v (List.mem_toFinset.1 hv)
  calc P (BigBadComponent M h u)
      ≤ ∑' m : ℕ, P (⋃ A ∈ (animals u (h + m)).filter (fun A => A.card = h + m),
          {ω : Config | ∀ v ∈ A, IsBad M ω v}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' m : ℕ, 8 * (64 * θ) ^ (h + m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        calc P (⋃ A ∈ (animals u (h + m)).filter (fun A => A.card = h + m),
              {ω : Config | ∀ v ∈ A, IsBad M ω v})
            ≤ ∑ A ∈ (animals u (h + m)).filter (fun A => A.card = h + m),
                P {ω : Config | ∀ v ∈ A, IsBad M ω v} := measure_biUnion_finset_le _ _
          _ ≤ ∑ _A ∈ (animals u (h + m)).filter (fun A => A.card = h + m), θ ^ (h + m) := by
              refine Finset.sum_le_sum fun A hA => ?_
              rw [← (Finset.mem_filter.1 hA).2]
              exact measure_allBad_le hP hθ hM A
          _ ≤ (animals u (h + m)).card * θ ^ (h + m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact Finset.filter_subset _ _
          _ ≤ (8 * 64 ^ (h + m) : ℕ) * θ ^ (h + m) := by
              gcongr
              exact_mod_cast card_animals_le u (h + m)
          _ = 8 * (64 * θ) ^ (h + m) := by push_cast; rw [mul_pow]; ring

end AhlbergHoffman.R413
