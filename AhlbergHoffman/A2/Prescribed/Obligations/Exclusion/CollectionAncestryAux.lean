/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry
public import AhlbergHoffman.A2.PartA.FamilyBusemannAux
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Helper lemmas for `ae_finite_ancestors_of_endCollection`

Part III, Section 4.1: counting ancestors of the ends of a finite covariant collection.
The selected member `H (e w) w.1` of a collection over a stationary extension generates an arrow field
`d w x = H (e w) w.1 x 1 - x`, finite ancestry for the field follows from `A2.PartA.ae_finite_ancestors_of_coalesce`,
and finiteness transfers to every member by uniqueness of the representative of an end.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed

/-- The arrows `y ↦ H y 1 - y` of a represented end on the metric event generate the end. -/
theorem collectionAncestry_arrowPath_eq {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsRepresentedEnd ω H) (x : ℤ × ℤ) :
    arrowPath (fun y => H y 1 - y) x = H x := by
  funext k
  induction k with
  | zero => exact ((hH.1 x).1).symm
  | succ k ih =>
      rw [arrowPath_succ, ih]
      have htail := PartA.coalescingFamily_tail_eq hω hH.1 hH.2 x k
      have h1 : H (H x k) 1 = H x (k + 1) := by
        rw [htail]
      rw [h1]
      abel

/-- Two represented ends of one configuration that coalesce at the origin are equal. -/
theorem collectionAncestry_eq_of_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {F G : ℤ × ℤ → ℕ → ℤ × ℤ} (hF : IsRepresentedEnd ω F) (hG : IsRepresentedEnd ω G)
    (hc : Coalesce (F 0) (G 0)) : F = G := by
  funext x
  exact eq_of_coalesce_of_mem_rays hω (hF.1 x) (hG.1 x)
    (PartA.coalesce_trans (PartA.coalesce_trans (hF.2 x 0) hc) (hG.2 0 x))

/-- The selected member of a measurably enumerated family is measurable in each coordinate. -/
theorem collectionAncestry_measurable_select {Ω : Type*} [MeasurableSpace Ω] {π : Ω → Config}
    (hπ : Measurable π) {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ i, Measurable (H i))
    {e : Ω → ℕ} (he : Measurable e) (x : ℤ × ℤ) (k : ℕ) :
    Measurable fun w => H (e w) (π w) x k := by
  have hprod : Measurable fun p : Config × ℕ => H p.2 p.1 x k :=
    measurable_from_prod_countable_left fun n =>
      (measurable_pi_apply k).comp ((measurable_pi_apply x).comp (hH n))
  exact hprod.comp (hπ.prodMk he)

/-- Finiteness of every ancestor set of a measurable family of paths is a measurable event. -/
theorem collectionAncestry_measurableSet_finite_ancestors {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℤ × ℤ → ℕ → ℤ × ℤ} (hF : ∀ x k, Measurable fun w => F w x k) :
    MeasurableSet {w | ∀ y, (ancestors (F w) y).Finite} := by
  have hy : ∀ y : ℤ × ℤ, MeasurableSet {w | (ancestors (F w) y).Finite} := by
    intro y
    have hset : {w | (ancestors (F w) y).Finite} = ⋃ n : ℕ, ⋂ x : ℤ × ℤ, ⋂ k : ℕ,
        {w | (n : ℤ) < max |x.1| |x.2| → F w x k ≠ y} := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · intro hfin
        obtain ⟨N, hN⟩ := PartA.exists_box_bound_of_finite hfin
        refine ⟨N, fun x k hx hxk => ?_⟩
        have hxmem : x ∈ ancestors (F w) y := ⟨k, hxk⟩
        have := hN x hxmem
        omega
      · rintro ⟨n, hn⟩
        refine (PartA.finite_box n).subset ?_
        rintro x ⟨k, hk⟩
        by_contra hx
        have hx' : (n : ℤ) < max |x.1| |x.2| := not_le.mp hx
        exact hn x k hx' hk
    rw [hset]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun x => MeasurableSet.iInter fun k => ?_
    by_cases hp : (n : ℤ) < max |x.1| |x.2|
    · simp only [hp, true_implies]
      exact (hF x k) (measurableSet_singleton y).compl
    · simp only [hp, false_implies, ofPred_true]
      exact MeasurableSet.univ
  have hall : {w | ∀ y, (ancestors (F w) y).Finite} =
      ⋂ y : ℤ × ℤ, {w | (ancestors (F w) y).Finite} := by
    ext w
    simp
  rw [hall]
  exact MeasurableSet.iInter hy

/-- Almost surely the selected member of a covariant mark selection has finite ancestor sets at every vertex. -/
theorem collectionAncestry_ae_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π)
    {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ i, Measurable (H i)) {e : Ω → ℕ}
    (he : Measurable e)
    (hrep : ∀ᵐ ω ∂P, ∀ i, IsRepresentedEnd ω (H i ω))
    (hcov : ∀ᵐ w ∂Q, ∀ (z x : ℤ × ℤ) (k : ℕ),
      H (e (τ z w)) (π (τ z w)) x k = H (e w) (π w) (x + z) k - z) :
    ∀ᵐ w ∂Q, ∀ y : ℤ × ℤ, (ancestors (H (e w) (π w)) y).Finite := by
  classical
  let d : Ω → ℤ × ℤ → ℤ × ℤ := fun w x => H (e w) (π w) x 1 - x
  have hd : ∀ x, Measurable fun w => d w x := fun x =>
    (collectionAncestry_measurable_select hE.measurable_factor hH he x 1).sub measurable_const
  have hdcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z) := by
    filter_upwards [hcov] with w hw z x
    change H (e (τ z w)) (π (τ z w)) x 1 - x = H (e w) (π w) (x + z) 1 - (x + z)
    rw [hw z x 1]
    abel
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  have hrepQ : ∀ᵐ w ∂Q, ∀ i, IsRepresentedEnd (π w) (H i (π w)) := hE.ae_factor hrep
  have hpath : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x = H (e w) (π w) x := by
    filter_upwards [hmetric, hrepQ] with w hm hr x
    exact collectionAncestry_arrowPath_eq hm (hr (e w)) x
  have hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x := by
    filter_upwards [hpath, hrepQ] with w hp hr x
    rw [hp x]
    exact (hr (e w)).1 x
  have hcoal : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y) := by
    filter_upwards [hpath, hrepQ] with w hp hr x y
    rw [hp x, hp y]
    exact (hr (e w)).2 x y
  have hfinite := PartA.ae_finite_ancestors_of_coalesce hP hE hd hdcov hgeo hcoal
  filter_upwards [hfinite, hpath] with w hw hp y
  have hfun : arrowPath (d w) = H (e w) (π w) := funext hp
  simpa only [hfun] using hw y

end AhlbergHoffman.A2.Prescribed
