/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.Fibers.Canonical
public import AhlbergHoffman.A2.PartD.Route.LimitSelectionAux
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxMeasurable

/-!
# Coordinate and deterministic-slope facts for the endpoint fibers

The coordinate pair determines the slope. A stationary calibrated graph with a
deterministic slope in the closed bracket is the corresponding canonical
endpoint graph, by the recovering corollary.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartD

theorem fibers_slopeCoords_injective : Function.Injective slopeCoords := by
  intro r s h
  have h0 : r Convex.e0 = s Convex.e0 := by
    have he : toPlane (1, 0) = Convex.e0 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [slopeCoords, he] using congrArg Prod.fst h
  have h1 : r Convex.e1 = s Convex.e1 := by
    have he : toPlane (0, 1) = Convex.e1 := by ext i; fin_cases i <;> simp [toPlane]
    simpa only [slopeCoords, he] using congrArg Prod.snd h
  ext u
  conv_lhs => rw [Convex.decomp u]
  conv_rhs => rw [Convex.decomp u]
  simp only [map_add, map_smul, h0, h1]

private theorem fibers_measurable_jointShift (z : ℤ × ℤ) : Measurable (jointShift z) := by
  have hb : Measurable fun p : Config × CocycleSpace =>
      fun x y => p.2.1 (x + z) (y + z) :=
    measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y =>
      (measurable_pi_apply (y + z)).comp
        ((measurable_pi_apply (x + z)).comp (measurable_fst.comp measurable_snd))
  have hd : Measurable fun p : Config × CocycleSpace => fun x => p.2.2 (x + z) :=
    measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (x + z)).comp (measurable_snd.comp measurable_snd)
  exact ((measurable_latticeShift z).comp measurable_fst).prodMk (hb.prodMk hd)

theorem fibers_stationaryExtension {P : Measure Config}
    {Q : Measure (Config × CocycleSpace)} (hst : IsStationaryLaw P Q) :
    R418.IsStationaryExtension P Q jointShift Prod.fst where
  measurePreserving_act z := ⟨fibers_measurable_jointShift z, hst.2 z⟩
  act_zero p := by
    apply Prod.ext
    · exact latticeShift_zero p.1
    · apply Prod.ext <;> funext x
      · funext y; simp only [jointShift, cocycleShift, add_zero]
      · simp only [jointShift, cocycleShift, add_zero]
  act_add z w p := by
    apply Prod.ext
    · change latticeShift (z + w) p.1 = latticeShift z (latticeShift w p.1)
      rw [latticeShift_latticeShift, add_comm z w]
    · apply Prod.ext <;> funext x
      · funext y; simp only [jointShift, cocycleShift, add_assoc]
      · simp only [jointShift, cocycleShift, add_assoc]
  measurePreserving_factor := ⟨measurable_fst, hst.1⟩
  factor_act z p := by
    change latticeShift z p.1 = R418.envAct z p.1
    rw [latticeShift_eq_shift]

theorem fibers_measurable_endpoint_event
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : Measurable Ga) (hGb : Measurable Gb)
    (R : Config × CocycleSpace → Plane →L[ℝ] ℝ) (hRm : ∀ v, Measurable fun p => R p v)
    (a b : Plane →L[ℝ] ℝ) : MeasurableSet {p : Config × CocycleSpace |
      (R p = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨
        (R p = b ∧ arrowPath p.2.2 0 = Gb p.1 0)} := by
  have hcoords : Measurable fun p => slopeCoords (R p) :=
    (hRm (toPlane (1, 0))).prodMk (hRm (toPlane (0, 1)))
  have hd : ∀ x, Measurable fun p : Config × CocycleSpace => p.2.2 x :=
    fun x => (measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)
  have hGa0 : Measurable fun ω => Ga ω 0 := (measurable_pi_apply 0).comp hGa
  have hGb0 : Measurable fun ω => Gb ω 0 := (measurable_pi_apply 0).comp hGb
  have hpath : Measurable fun p : Config × CocycleSpace => arrowPath p.2.2 0 :=
    measurable_pi_iff.mpr fun k => PartA.measurable_arrowPath hd 0 k
  have hReq : ∀ r, MeasurableSet {p | R p = r} := by
    intro r
    have heq : {p | R p = r} = {p | slopeCoords (R p) = slopeCoords r} := by
      ext p
      exact fibers_slopeCoords_injective.eq_iff.symm
    rw [heq]
    exact measurableSet_eq_fun hcoords measurable_const
  exact ((hReq a).inter (measurableSet_eq_fun hpath (hGa0.comp measurable_fst))).union
    ((hReq b).inter (measurableSet_eq_fun hpath (hGb0.comp measurable_fst)))

theorem fibers_measurable_endsIcc {X : Type*} [MeasurableSpace X]
    {g h k : X → ℕ → ℤ × ℤ} (hg : Measurable g) (hh : Measurable h) (hk : Measurable k) :
    MeasurableSet {x | EndsIcc (g x) (h x) (k x)} := by
  have hkg : MeasurableSet {x | Coalesce (k x) (g x)} :=
    measurableSet_coalesce.preimage (hk.prodMk hg)
  have hkh : MeasurableSet {x | Coalesce (k x) (h x)} :=
    measurableSet_coalesce.preimage (hk.prodMk hh)
  have hccw : MeasurableSet {x | EndsCCW (g x) (k x) (h x)} :=
    PartA.measurableSet_endsCCW hg hk hh
  exact hkg.union (hkh.union hccw)

theorem fibers_ae_endpoints_of_deterministic_slope
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (Q : Measure (Config × CocycleSpace)) [IsProbabilityMeasure Q]
    (hE : R418.IsStationaryExtension P Q jointShift Prod.fst)
    (hcal : IsCalibratedGraphLaw Q)
    (hbrk : ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (arrowPath p.2.2 0))
    (r : Plane →L[ℝ] ℝ)
    (hr : ∀ᵐ p ∂Q, Tendsto
      (fun z : ℤ × ℤ => |p.2.1 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)) :
    ∀ᵐ p ∂Q, (r = a ∧ arrowPath p.2.2 0 = Ga p.1 0) ∨
      (r = b ∧ arrowPath p.2.2 0 = Gb p.1 0) := by
  have hd : ∀ x, Measurable fun p : Config × CocycleSpace => p.2.2 x :=
    fun x => (measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)
  have hGa0 : Measurable fun ω => Ga ω 0 := (measurable_pi_apply 0).comp hGa.1.1
  have hGb0 : Measurable fun ω => Gb ω 0 := (measurable_pi_apply 0).comp hGb.1.1
  obtain ⟨hrD, hident⟩ := ae_arrowPath_eq_canonical_proof P hP hE hd
    (Eventually.of_forall fun _ _ _ => rfl)
    (hcal.mono fun _ h => h.1) (hcal.mono fun _ h => h.2.1)
    (hcal.mono fun _ h => h.2.2.1) (hcal.mono fun _ h => h.2.2.2.1)
    (hcal.mono fun _ h => h.2.2.2.2) hr
  obtain ⟨Gr, hGr⟩ := hrD
  have hGr0 : Measurable fun ω => Gr ω 0 := (measurable_pi_apply 0).comp hGr.1.1
  have hclosed : MeasurableSet {ω | EndsIcc (Ga ω 0) (Gb ω 0) (Gr ω 0)} :=
    fibers_measurable_endsIcc hGa0 hGb0 hGr0
  have hbrGr : ∀ᵐ p ∂Q, EndsIcc (Ga p.1 0) (Gb p.1 0) (Gr p.1 0) := by
    filter_upwards [hbrk, hident Gr hGr] with p hp hi
    rwa [hi 0] at hp
  have hbrP : ∀ᵐ ω ∂P, EndsIcc (Ga ω 0) (Gb ω 0) (Gr ω 0) := by
    rw [← hE.measurePreserving_factor.map_eq]
    exact (ae_map_iff measurable_fst.aemeasurable hclosed).2 hbrGr
  have hpos : P {ω | EndsIcc (Ga ω 0) (Gb ω 0) (Gr ω 0)} ≠ 0 := by
    rw [(mem_ae_iff_prob_eq_one hclosed).1 hbrP]
    exact one_ne_zero
  rcases eq_or_eq_of_canonical_endsIcc P hP hab hGa hGb hGr hpos with ha | hb'
  · filter_upwards [hident Ga (ha.symm ▸ hGa)] with p hp
    exact Or.inl ⟨ha, hp 0⟩
  · filter_upwards [hident Gb (hb'.symm ▸ hGb)] with p hp
    exact Or.inr ⟨hb', hp 0⟩

end AhlbergHoffman.A2.PartD
