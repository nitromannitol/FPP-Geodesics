/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Bridge.Shift
public import AhlbergHoffman.Ordinary.Obligations.Contact.TranslateContact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Helpers for the lower offset events

Source: Part I, Section 13 (the marks require 2H_o(J), 2H_o(-J) < k: the finite
offsets of (8.0) for J and for -J in the frame with reversed vertical coordinate and the same horizontal axis; they are
countable terminal and finite-word tests, covariant by translation).

The test at one terminal is a countable intersection of events determined by finite path costs and passage times; the
terminal eventuality is a countable union over the tails `{|z| ≥ j, dist(ẑ, U) < 1/(j+1)}` of countable intersections
of these tests; the test at `z` for the shifted weights is the test at `z + y` from `a + y` for the original weights,
by transport of walks along the translation isomorphism of the grid.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.LowerOffsetEventAux

/-- **Tails of the terminal filter** (Part I, Section 9). For a nonempty compact set `K`, a property holds for all
terminals `z → K` if and only if it holds on some tail `{|z| ≥ j, dist(ẑ, K) < 1/(j + 1)}`. -/
theorem eventually_toContact_iff {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (p : ℤ × ℤ → Prop) :
    (∀ᶠ z in toContact K, p z) ↔ ∃ j : ℕ, ∀ z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane z‖ →
      Metric.infDist (unitDir z) K < 1 / ((j : ℝ) + 1) → p z := by
  constructor
  · intro hp
    rw [Filter.Eventually, toContact, Filter.mem_inf_iff_superset] at hp
    obtain ⟨s, hs, t, ht, hst⟩ := hp
    obtain ⟨v, hv, hvt⟩ := Filter.mem_comap.1 ht
    obtain ⟨u, hu, hKu, huv⟩ := mem_nhdsSet_iff_exists.1 hv
    obtain ⟨δ, hδ, hδu⟩ := hK.exists_thickening_subset_open hu hKu
    obtain ⟨B, hB⟩ := (Filter.mem_cofinite.1 hs |>.image fun z : ℤ × ℤ => ‖toPlane z‖).bddAbove
    obtain ⟨j, hj⟩ := exists_nat_gt (max B (1 / δ))
    have hjδ : 1 / ((j : ℝ) + 1) < δ := by
      have h1 : 1 / δ < j := (le_max_right _ _).trans_lt hj
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [j.cast_nonneg (α := ℝ)]
    refine ⟨j, fun z hz hd => hst ⟨?_, hvt ?_⟩⟩
    · by_contra hzs
      have := hB ⟨z, hzs, rfl⟩
      have h2 : B < j := (le_max_left _ _).trans_lt hj
      linarith
    · exact huv (hδu ((Metric.mem_thickening_iff_infDist_lt hne).2 (hd.trans hjδ)))
  · rintro ⟨j, hj⟩
    refine Filter.mem_inf_iff_superset.2 ⟨{z : ℤ × ℤ | (j : ℝ) ≤ ‖toPlane z‖}, ?_,
      unitDir ⁻¹' Metric.thickening (1 / ((j : ℝ) + 1)) K, ?_, fun z hz => hj z hz.1 ?_⟩
    · rw [Filter.mem_cofinite]
      refine (R418.finite_setOf_norm_toPlane_lt j).subset fun z hz => ?_
      simpa using hz
    · exact Filter.preimage_mem_comap
        (Metric.isOpen_thickening.mem_nhdsSet.2 (Metric.self_subset_thickening (by positivity) K))
    · exact (Metric.mem_thickening_iff_infDist_lt hne).1 hz.2

/-- **The test at one terminal.** Every simple geodesic from `a` to `z` has all its vertices on or above the row of `a`
within distance `h` of `a`. -/
def lowerOffsetTest (h : ℝ) (a z : ℤ × ℤ) (ω : Config) : Prop :=
  ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
    ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ h

/-- The test at one terminal is a measurable event (a countable intersection over the walks from `a` to `z`). -/
theorem measurableSet_lowerOffsetTest (h : ℝ) (a z : ℤ × ℤ) :
    MeasurableSet {ω : Config | lowerOffsetTest h a z ω} := by
  have : Countable (grid.Walk a z) := SimpleGraph.Walk.support_injective.countable
  have hgeo (p : grid.Walk a z) : Measurable fun ω : Config => IsGeodesic ω p :=
    measurableSet_setOfPred.mp
      (measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime a z))
  refine measurableSet_setOfPred.2 ?_
  exact Measurable.forall fun p => measurable_const.imp ((hgeo p).imp measurable_const)

/-- The terminal eventuality of the tests is a measurable event. -/
theorem measurableSet_eventually_lowerOffsetTest (U : Set Plane) (hU : IsCompact U) (h : ℝ) (a : ℤ × ℤ) :
    MeasurableSet {ω : Config | ∀ᶠ z in toContact U, lowerOffsetTest h a z ω} := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · have h0 : toContact (∅ : Set Plane) = ⊥ := by simp [toContact]
    simp [h0]
  · have hm : ∀ z, Measurable fun ω : Config => lowerOffsetTest h a z ω := fun z =>
      measurableSet_setOfPred.mp (measurableSet_lowerOffsetTest h a z)
    have e : {ω : Config | ∀ᶠ z in toContact U, lowerOffsetTest h a z ω} =
        {ω : Config | ∃ j : ℕ, ∀ z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane z‖ →
          Metric.infDist (unitDir z) U < 1 / ((j : ℝ) + 1) → lowerOffsetTest h a z ω} := by
      ext ω
      exact eventually_toContact_iff hU hne _
    rw [e]
    exact measurableSet_setOfPred.2 (Measurable.exists fun j => Measurable.forall fun z =>
      measurable_const.imp (measurable_const.imp (hm z)))

/-- **Covariance of the test.** The test at `z` from `a` for the shifted weights is the test at `z + y` from `a + y` for
the original weights: simple geodesics correspond under translation of walks, and the conditions on their vertices are
translation invariant. -/
theorem lowerOffsetTest_shift (h : ℝ) (a z y : ℤ × ℤ) (ω : Config) :
    lowerOffsetTest h a z (Shape.shift y ω) ↔ lowerOffsetTest h (a + y) (z + y) ω := by
  unfold lowerOffsetTest
  let e : grid.Walk a z ≃ grid.Walk (a + y) (z + y) := Bridge.walkEquivOfIso (Bridge.shiftIso y) a z
  refine Equiv.forall_congr e fun q => ?_
  have hgeo : IsGeodesic (Shape.shift y ω) q ↔ IsGeodesic ω (e q) := by
    unfold IsGeodesic
    rw [Shape.shift_apply, Bridge.walkCost_comp_edgeShift, ← Shape.shift_apply, Shape.passageTime_shift]
    rfl
  refine imp_congr (Bridge.isPath_walkEquivOfIso (Bridge.shiftIso y) q).symm
    (imp_congr hgeo ?_)
  rw [show (e q).support = q.support.map (Bridge.shiftIso y) from
    Bridge.support_walkEquivOfIso (Bridge.shiftIso y) q, List.forall_mem_map]
  refine forall₂_congr fun w hw => ?_
  simp only [Bridge.shiftIso_apply, Prod.snd_add, add_le_add_iff_right, add_sub_add_right_eq_sub]

end AhlbergHoffman.Ordinary.LowerOffsetEventAux
