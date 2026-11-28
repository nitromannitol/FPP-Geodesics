/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.CompareAux
public import AhlbergHoffman.R418.Exist.Projection
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Measurable events for environmental arrow fields

Ray, coalescence, and fixed-slope events are Borel events in the environment and
the countable arrow field. These facts allow their transfer through disintegration.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem measurableSet_arrow_rays {Ω : Type*} [MeasurableSpace Ω]
    {π : Ω → Config} (hπ : Measurable π) {d : Ω → Z2 → Z2}
    (hd : ∀ x, Measurable fun w => d w x) :
    MeasurableSet {w | ∀ x, arrowPath (d w) x ∈ rays (π w) x} := by
  have hT (x : Z2) (i j : ℕ) : Measurable fun w =>
      (passageTime (π w) (arrowPath (d w) x i) (arrowPath (d w) x j) : ℝ) := by
    have h : Measurable fun p : Config × (Z2 × Z2) =>
        (passageTime p.1 p.2.1 p.2.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real v.1 v.2
    exact h.comp (hπ.prodMk ((measurable_arrowPath hd x i).prodMk
      (measurable_arrowPath hd x j)))
  have hwt (x : Z2) (i j : ℕ) : Measurable fun w =>
      R418.Exist.wt (π w) (arrowPath (d w) x i) (arrowPath (d w) x j) := by
    have h : Measurable fun p : Config × (Z2 × Z2) =>
        R418.Exist.wt p.1 p.2.1 p.2.2 := by
      refine measurable_from_prod_countable_left fun v => ?_
      by_cases hv : grid.Adj v.1 v.2
      · simp only [R418.Exist.wt, hv, dite_true]
        exact (measurable_pi_apply (⟨s(v.1, v.2), hv⟩ : Edge)).coe_nnreal_real
      · simp only [R418.Exist.wt, hv, dite_false]
        exact measurable_const
    exact h.comp (hπ.prodMk ((measurable_arrowPath hd x i).prodMk
      (measurable_arrowPath hd x j)))
  simp_rw [rays, mem_ofPred_eq, arrowPath_zero, true_and, R418.Exist.isRay_iff,
    ofPred_forall, ofPred_and]
  refine MeasurableSet.iInter fun x => MeasurableSet.inter ?_ ?_
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun (k : ℕ) => ?_
    exact ((measurable_arrowPath hd x k).prodMk (measurable_arrowPath hd x (k + 1)))
      (MeasurableSet.of_discrete (s := {p : Z2 × Z2 | grid.Adj p.1 p.2}))
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (hT x i (i + n))
        (Finset.measurable_sum (Finset.range n) fun k _ => hwt x (i + k) (i + k + 1))

theorem measurableSet_arrow_coalesces {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) :
    MeasurableSet {w | ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y)} := by
  simp only [Coalesce, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iInter fun k => measurableSet_eq_fun
        (measurable_arrowPath hd x (i + k)) (measurable_arrowPath hd y (j + k))

theorem measurableSet_arrow_busemannLinearTo {Ω : Type*} [MeasurableSpace Ω]
    {π : Ω → Config} (hπ : Measurable π) {d : Ω → Z2 → Z2}
    (hd : ∀ x, Measurable fun w => d w x) (r : Plane →L[ℝ] ℝ) :
    MeasurableSet {w | BusemannLinearTo (π w) (arrowPath (d w) 0) r} := by
  let B : Ω → Z2 → Z2 → ℝ := fun w x y => limUnder atTop fun k =>
    (passageTime (π w) x (arrowPath (d w) 0 k) : ℝ) -
      passageTime (π w) y (arrowPath (d w) 0 k)
  have hT (x : Z2) (k : ℕ) : Measurable fun w =>
      (passageTime (π w) x (arrowPath (d w) 0 k) : ℝ) := by
    have h : Measurable fun p : Config × Z2 => (passageTime p.1 x p.2 : ℝ) :=
      measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real x y
    exact h.comp (hπ.prodMk (measurable_arrowPath hd 0 k))
  have hB (x y : Z2) : Measurable fun w => B w x y :=
    (StronglyMeasurable.limUnder (fun k => ((hT x k).sub (hT y k)).stronglyMeasurable)).measurable
  have heq (w : Ω) : BusemannLinearTo (π w) (arrowPath (d w) 0) r ↔
      IsBusemann (π w) (arrowPath (d w) 0) (B w) ∧
        Tendsto (fun y : Z2 => |B w 0 y - r (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    constructor
    · rintro ⟨b, hb, hbr⟩
      have h : B w = b := by
        funext x y
        exact (hb x y).limUnder_eq
      rw [h]
      exact ⟨hb, hbr⟩
    · rintro ⟨hb, hbr⟩
      exact ⟨B w, hb, hbr⟩
  simp_rw [heq, IsBusemann, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      measurableSet_tendsto_fun (fun k => (hT x k).sub (hT y k)) (hB x y)
  · have : (cofinite : Filter Z2).IsCountablyGenerated :=
      HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, Set.Countable.ofPred_finite⟩
    have hm (y : Z2) : Measurable fun w => |B w 0 y - r (toPlane y)| / ‖toPlane y‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((hB 0 y).sub (measurable_const (a := r (toPlane y)))).norm.div_const ‖toPlane y‖
    exact measurableSet_tendsto_fun hm (measurable_const (a := (0 : ℝ)))

end AhlbergHoffman.A2.PartA
