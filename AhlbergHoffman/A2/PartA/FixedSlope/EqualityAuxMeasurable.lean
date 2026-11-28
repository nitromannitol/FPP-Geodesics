/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.WitnessAux
public import AhlbergHoffman.R418.Exist.Projection
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Fixed-slope uniqueness: measurability of the witness relation

The relation `fixedWitnessRelation` is a countable intersection of measurable tests.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem measurable_fixedRestrictedTime' (H : Set Z2) (x y : H) :
    Measurable (fun ω => fixedRestrictedTime ω H x y) := by
  change Measurable (fun ω =>
    ⨅ q : {q : grid.Walk (x : Z2) (y : Z2) // ∀ z ∈ q.support, z ∈ H},
      (walkCost ω q.1 : ℝ≥0∞))
  apply Measurable.iInf
  intro q
  exact Measurable.coe_nnreal_ennreal (AhlbergHoffman.Shape.measurable_walkCost q.1)

theorem measurableSet_isRay_coords {Ω : Type*} [MeasurableSpace Ω]
    {π : Ω → Config} (hπ : Measurable π) {d : Ω → ℕ → Z2}
    (hd : ∀ k, Measurable fun w => d w k) :
    MeasurableSet {w | IsRay (π w) (d w)} := by
  have hT (i j : ℕ) : Measurable fun w =>
      (passageTime (π w) (d w i) (d w j) : ℝ) := by
    have h : Measurable fun p : Config × (Z2 × Z2) =>
        (passageTime p.1 p.2.1 p.2.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real v.1 v.2
    exact h.comp (hπ.prodMk ((hd i).prodMk (hd j)))
  have hwt (i j : ℕ) : Measurable fun w =>
      R418.Exist.wt (π w) (d w i) (d w j) := by
    have h : Measurable fun p : Config × (Z2 × Z2) =>
        R418.Exist.wt p.1 p.2.1 p.2.2 := by
      refine measurable_from_prod_countable_left fun v => ?_
      by_cases hv : grid.Adj v.1 v.2
      · simp only [R418.Exist.wt, hv, dite_true]
        exact (measurable_pi_apply (⟨s(v.1, v.2), hv⟩ : Edge)).coe_nnreal_real
      · simp only [R418.Exist.wt, hv, dite_false]
        exact measurable_const
    exact h.comp (hπ.prodMk ((hd i).prodMk (hd j)))
  have hset : {w | IsRay (π w) (d w)} = {w | (∀ k, grid.Adj (d w k) (d w (k + 1))) ∧
      ∀ i n, (passageTime (π w) (d w i) (d w (i + n)) : ℝ) =
        ∑ k ∈ Finset.range n, R418.Exist.wt (π w) (d w (i + k)) (d w (i + k + 1))} := by
    ext w
    exact R418.Exist.isRay_iff _ _
  rw [hset, ofPred_and, ofPred_forall, ofPred_forall]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun k => ?_
    exact ((hd k).prodMk (hd (k + 1)))
      (MeasurableSet.of_discrete (s := {p : Z2 × Z2 | grid.Adj p.1 p.2}))
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (hT i (i + n))
        (Finset.measurable_sum (Finset.range n) fun k _ => hwt (i + k) (i + k + 1))

theorem measurableSet_fixedWitnessRelation (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (r : Plane →L[ℝ] ℝ)
    (B0 : Config → fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hB0 : ∀ x y, Measurable (fun ω => B0 ω x y)) (σ ε : ℝ) :
    MeasurableSet (fixedWitnessRelation n a p r B0 σ ε) := by
  -- coordinates
  have hg : ∀ k, Measurable fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) =>
      ((q.2.1 k : fixedHalfPlane n a) : Z2) := fun k =>
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  have hb : ∀ x y, Measurable fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) =>
      q.2.2.1 x y := fun x y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hBh : ∀ x y, Measurable fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) =>
      q.2.2.2 x y := fun x y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hT : ∀ (x : Z2) (k : ℕ), Measurable fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) =>
      (passageTime q.1 x ((q.2.1 k : fixedHalfPlane n a) : Z2) : ℝ) := by
    intro x k
    have h : Measurable fun p : Config × Z2 => (passageTime p.1 x p.2 : ℝ) :=
      measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real x y
    exact h.comp (measurable_fst.prodMk (hg k))
  have hTH : ∀ (x : fixedHalfPlane n a) (k : ℕ),
      Measurable fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) =>
        (fixedRestrictedTime q.1 (fixedHalfPlane n a) x (q.2.1 k)).toReal := by
    intro x k
    have h : Measurable fun p : Config × fixedHalfPlane n a =>
        (fixedRestrictedTime p.1 (fixedHalfPlane n a) x p.2).toReal :=
      measurable_from_prod_countable_left fun y =>
        (measurable_fixedRestrictedTime' _ x y).ennreal_toReal
    exact h.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd)))
  show MeasurableSet {q : Config × fixedWitnessSpace (fixedHalfPlane n a) |
    IsRay q.1 (fixedUnderlying q.2.1) ∧
    IsBusemann q.1 (fixedUnderlying q.2.1) q.2.2.1 ∧
    Tendsto (fun z : Z2 => |q.2.2.1 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) ∧
    fixedRestrictedLimits q.1 (fixedHalfPlane n a) q.2.1 q.2.2.2 ∧
    ε < σ * (q.2.2.2 (p 0) (p 1) - B0 q.1 (p 0) (p 1))}
  simp only [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_)))
  · exact measurableSet_isRay_coords
      (π := fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) => q.1) measurable_fst
      (d := fun (q : Config × fixedWitnessSpace (fixedHalfPlane n a)) k =>
        ((q.2.1 k : fixedHalfPlane n a) : Z2)) hg
  · simp only [IsBusemann, ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      measurableSet_tendsto_fun (fun k => (hT x k).sub (hT y k)) (hb x y)
  · have : (cofinite : Filter Z2).IsCountablyGenerated :=
      HasCountableBasis.isCountablyGenerated ⟨hasBasis_cofinite, Set.Countable.ofPred_finite⟩
    have hm (y : Z2) : Measurable fun q : Config × fixedWitnessSpace (fixedHalfPlane n a) =>
        |q.2.2.1 0 y - r (toPlane y)| / ‖toPlane y‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((hb 0 y).sub (measurable_const (a := r (toPlane y)))).norm.div_const ‖toPlane y‖
    exact measurableSet_tendsto_fun hm (measurable_const (a := (0 : ℝ)))
  · simp only [fixedRestrictedLimits, ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
      measurableSet_tendsto_fun (fun k => (hTH x k).sub (hTH y k)) (hBh x y)
  · exact measurableSet_lt measurable_const
      (((hBh (p 0) (p 1)).sub ((hB0 (p 0) (p 1)).comp measurable_fst)).const_mul σ)

theorem fixed_standardBorel_witnessSpace (n a : Z2) :
    StandardBorelSpace (fixedWitnessSpace (fixedHalfPlane n a)) := by
  have h1 : StandardBorelSpace (ℕ → fixedHalfPlane n a) := inferInstance
  have h2 : StandardBorelSpace
      ((Z2 → Z2 → ℝ) × (fixedHalfPlane n a → fixedHalfPlane n a → ℝ)) := inferInstance
  exact StandardBorelSpace.prod

end AhlbergHoffman.A2.PartA
