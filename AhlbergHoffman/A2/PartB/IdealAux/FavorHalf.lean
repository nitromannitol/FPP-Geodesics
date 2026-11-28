/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.FavorMeasurable
public import AhlbergHoffman.A2.PartB.IdealAux.Favorable
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Laws
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain
public import AhlbergHoffman.A2.PartA.EndCongrAux

/-!
# The favorable relation is covariant and total

For a covariant ray family `G` whose ends never coalesce with the canonical exterior family `FE`,
the favorable relation is almost surely covariant and total (three non-coalescing rays are cyclically
ordered). The square average of favorable probabilities is then at least one half.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.A2.PartB.Ideal

theorem coalesce_sub_iff {a b : ℕ → ℤ × ℤ} (z : ℤ × ℤ) :
    Coalesce (fun k => a k - z) (fun k => b k - z) ↔ Coalesce a b := by
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, fun k => sub_left_injective (h k)⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i, j, fun k => by simp only [h k]⟩

theorem mem_rays_root_self {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (h : g ∈ rays ω x) :
    g ∈ rays ω (g 0) := by
  rwa [h.1]

/-- Covariance of the favorable relation under lattice shifts. -/
theorem favorableRel_shift_iff (β : Bool) {FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} (z : ℤ × ℤ) (hmz : IsMetricConfig (latticeShift z ω))
    (hGz : ∀ x, G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hFEz : FE (latticeShift z ω) 0 = fun k => FE ω z k - z)
    (hGr : ∀ x, G ω x ∈ rays ω x) (hFEr : ∀ x, FE ω x ∈ rays ω x)
    (hFEco : Coalesce (FE ω 0) (FE ω z)) (x y : ℤ × ℤ) :
    FavorableRel β FE G (latticeShift z ω) x y ↔ FavorableRel β FE G ω (x + z) (y + z) := by
  have hray : ∀ x, G (latticeShift z ω) x ∈ rays (latticeShift z ω) (G (latticeShift z ω) x 0) := by
    intro x
    apply mem_rays_root_self (x := x)
    rw [mem_rays_latticeShift_iff, hGz x]
    simpa only [sub_add_cancel] using hGr (x + z)
  have hrayE : FE (latticeShift z ω) 0 ∈ rays (latticeShift z ω)
      (FE (latticeShift z ω) 0 0) := by
    apply mem_rays_root_self (x := 0)
    rw [mem_rays_latticeShift_iff, hFEz]
    simpa only [sub_add_cancel, zero_add] using hFEr z
  have hadd : ∀ x, (fun k => G (latticeShift z ω) x k + z) = G ω (x + z) := by
    intro x
    rw [hGz x]
    funext k
    exact sub_add_cancel _ _
  have hEadd : (fun k => FE (latticeShift z ω) 0 k + z) = FE ω z := by
    rw [hFEz]
    funext k
    exact sub_add_cancel _ _
  have hccw : ∀ a b : ℤ × ℤ, EndsCCW (FE (latticeShift z ω) 0) (G (latticeShift z ω) a)
      (G (latticeShift z ω) b) ↔ EndsCCW (FE ω 0) (G ω (a + z)) (G ω (b + z)) := by
    intro a b
    rw [← PartB.B10.endsCCW_shift_iff hmz hrayE (hray a) (hray b), hadd a, hadd b, hEadd]
    exact (PartA.endsCCW_congr_coalesce_aux hFEco).symm
  have hcoal : ∀ a b : ℤ × ℤ, Coalesce (G (latticeShift z ω) a) (G (latticeShift z ω) b) ↔
      Coalesce (G ω (a + z)) (G ω (b + z)) := by
    intro a b
    rw [hGz a, hGz b]
    exact coalesce_sub_iff z
  cases β
  · simp only [FavorableRel, Bool.false_eq_true, ite_false]
    rw [hcoal y x, hccw x y]
  · simp only [FavorableRel, ite_true]
    rw [hcoal y x, hccw y x]

/-- Totality of the favorable relation. -/
theorem favorableRel_total (β : Bool) {FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hω : IsMetricConfig ω) (hGr : ∀ x, G ω x ∈ rays ω x) (hFEr : ∀ x, FE ω x ∈ rays ω x)
    (hFEco : ∀ x, Coalesce (FE ω 0) (FE ω x))
    (hnc : ∀ x, ¬ Coalesce (FE ω x) (G ω x)) (x y : ℤ × ℤ) :
    FavorableRel β FE G ω x y ∨ FavorableRel β FE G ω y x := by
  have hncx : ∀ x, ¬ Coalesce (FE ω 0) (G ω x) := fun x h =>
    hnc x (PartA.coalesce_trans (PartA.coalesce_symmetric (hFEco x)) h)
  by_cases hxy : Coalesce (G ω x) (G ω y)
  · cases β <;> simp only [FavorableRel, Bool.false_eq_true, ite_false, ite_true] <;>
      exact Or.inl (Or.inl (PartA.coalesce_symmetric hxy))
  have hyx : ¬ Coalesce (G ω y) (G ω x) := fun h => hxy (PartA.coalesce_symmetric h)
  have h := PartA.endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 (mem_rays_root_self (hFEr 0)).2)
    (Glue.isRay_planar hω.1 (mem_rays_root_self (hGr y)).2)
    (Glue.isRay_planar hω.1 (mem_rays_root_self (hGr x)).2)
    (PartA.finite_range_inter_of_not_coalesce hω (mem_rays_root_self (hFEr 0))
      (mem_rays_root_self (hGr y)) (hncx y))
    (PartA.finite_range_inter_of_not_coalesce hω (mem_rays_root_self (hGr y))
      (mem_rays_root_self (hGr x)) hyx)
    (PartA.finite_range_inter_of_not_coalesce hω (mem_rays_root_self (hFEr 0))
      (mem_rays_root_self (hGr x)) (hncx x))
  cases β
  · simp only [FavorableRel, Bool.false_eq_true, ite_false]
    rcases h with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  · simp only [FavorableRel, ite_true]
    rcases h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- The square averages of favorable probabilities are at least one half. -/
theorem favorableRel_half (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (β : Bool) {FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hFE : IsCoalescingFamily P FE) (hG : Measurable G)
    (hGr : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hGcov : ∀ᵐ ω ∂P, ∀ z x, G (latticeShift z ω) x = fun k => G ω (x + z) k - z)
    (hnc : ∀ᵐ ω ∂P, ∀ x, ¬ Coalesce (FE ω x) (G ω x)) (n : ℕ) :
    (1 / 2 : ℝ) ≤ (∑ z ∈ weakSquare n, P.real {ω | FavorableRel β FE G ω z 0}) /
      ((weakSquare n).card : ℝ) := by
  obtain ⟨hFEm, hFEr, hFEcov, hFEco⟩ := hFE
  have hmet : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ ∀ z, IsMetricConfig (latticeShift z ω) := by
    have h1 := ae_isMetricConfig P hP
    have h2 : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) := by
      simp only [ae_all_iff]
      intro z
      exact (hP.ergodic.1 z).quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2] with ω a b using ⟨a, b⟩
  have hFEcov' : ∀ᵐ ω ∂P, ∀ z, FE (latticeShift z ω) 0 = fun k => FE ω z k - z := by
    filter_upwards [hFEcov] with ω h z
    simpa only [zero_add] using h 0 z
  have hcov : ∀ᵐ ω ∂P, ∀ z x y, FavorableRel β FE G (latticeShift z ω) x y ↔
      FavorableRel β FE G ω (x + z) (y + z) := by
    filter_upwards [hmet, hGr, hGcov, hFEr, hFEcov', hFEco] with ω hm hg hgc hfr hfc hco z x y
    exact favorableRel_shift_iff β z (hm.2 z) (fun x => hgc z x) (hfc z) hg hfr (hco 0 z) x y
  have htotal : ∀ᵐ ω ∂P, ∀ x y, FavorableRel β FE G ω x y ∨ FavorableRel β FE G ω y x := by
    filter_upwards [hmet, hGr, hFEr, hFEco, hnc] with ω hm hg hfr hco hn x y
    exact favorableRel_total β hm.1 hg hfr (hco 0) hn x y
  exact half_le_average_comparison_probability P hP.ergodic.1
    (fun x y => measurableSet_favorableRel β hFEm hG x y) hcov htotal (weakSquare n)
    (weakSquare_nonempty n) (fun d hd => by
      simp only [weakSquare, Finset.mem_product, Finset.mem_Icc] at hd ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> omega)

end AhlbergHoffman.A2.PartB.Ideal
