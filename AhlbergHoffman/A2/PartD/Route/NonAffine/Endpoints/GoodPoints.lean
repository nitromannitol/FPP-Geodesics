/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.NonAffine.SlopeLaw.MixtureFlow
public import AhlbergHoffman.A2.PartD.Route.NonAffine.MixtureLimit.Calibrated
public import AhlbergHoffman.A2.PartD.Route.Psi.S3S4
public import AhlbergHoffman.A2.PartD.Route.GapMassEnds
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Ideal

/-!
# Almost sure structure at the empirical points

The empirical points `empPoint H B ω u` of an all-root coalescent family satisfy, for almost every `ω`
and every `u`: the shifted configuration is metric, the canonical rays `G_{-a}(0), G_a(0), G_b(0)` of the
shifted configuration are rays in counterclockwise order, and the arrow path `𝒢̃(0) = H(u) - u` is a ray
with end strictly between those of `G_a(0)` and `G_b(0)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartD

/-- The good points of `Ω × 𝒞` for the squeeze. -/
def endpointGood (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Set (Config × CocycleSpace) :=
  {x | IsMetricConfig x.1 ∧ Ga x.1 0 ∈ rays x.1 0 ∧ Gb x.1 0 ∈ rays x.1 0 ∧ Gm x.1 0 ∈ rays x.1 0 ∧
    EndsCCW (Gm x.1 0) (Ga x.1 0) (Gb x.1 0) ∧ arrowPath x.2.2 0 ∈ rays x.1 0 ∧
    EndsCCW (Ga x.1 0) (arrowPath x.2.2 0) (Gb x.1 0)}

theorem measurableSet_endpointGood {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : ∀ x k, Measurable fun ω => Ga ω x k) (hGb : ∀ x k, Measurable fun ω => Gb ω x k)
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) : MeasurableSet (endpointGood Ga Gb Gm) := by
  have hA : Measurable fun x : Config × CocycleSpace => Ga x.1 0 :=
    (measurable_pi_iff.2 (hGa 0)).comp measurable_fst
  have hB : Measurable fun x : Config × CocycleSpace => Gb x.1 0 :=
    (measurable_pi_iff.2 (hGb 0)).comp measurable_fst
  have hM : Measurable fun x : Config × CocycleSpace => Gm x.1 0 :=
    (measurable_pi_iff.2 (hGm 0)).comp measurable_fst
  have hD : Measurable fun x : Config × CocycleSpace => arrowPath x.2.2 0 :=
    mixFlow_measurable_arrowPath_zero.comp (measurable_snd.comp measurable_snd)
  have hr : ∀ {f : Config × CocycleSpace → ℕ → ℤ × ℤ}, Measurable f →
      MeasurableSet {x : Config × CocycleSpace | f x ∈ rays x.1 0} := fun {f} hf =>
    (measurableSet_setOf_mem_rays 0).preimage (measurable_fst.prodMk hf)
  have hc : ∀ {f g h : Config × CocycleSpace → ℕ → ℤ × ℤ}, Measurable f → Measurable g →
      Measurable h → MeasurableSet {x : Config × CocycleSpace | EndsCCW (f x) (g x) (h x)} :=
    fun {f g h} hf hg hh =>
      MeasurableSet.preimage (f := fun x : Config × CocycleSpace => (f x, g x, h x))
        measurableSet_endsCCW (hf.prodMk (hg.prodMk hh))
  have m1 : MeasurableSet {x : Config × CocycleSpace | IsMetricConfig x.1} :=
    measurableSet_isMetricConfig_proof.preimage measurable_fst
  have m2 : MeasurableSet {x : Config × CocycleSpace | Ga x.1 0 ∈ rays x.1 0} := hr hA
  have m3 : MeasurableSet {x : Config × CocycleSpace | Gb x.1 0 ∈ rays x.1 0} := hr hB
  have m4 : MeasurableSet {x : Config × CocycleSpace | Gm x.1 0 ∈ rays x.1 0} := hr hM
  have m5 : MeasurableSet {x : Config × CocycleSpace | EndsCCW (Gm x.1 0) (Ga x.1 0) (Gb x.1 0)} :=
    hc hM hA hB
  have m6 : MeasurableSet {x : Config × CocycleSpace | arrowPath x.2.2 0 ∈ rays x.1 0} := hr hD
  have m7 : MeasurableSet
      {x : Config × CocycleSpace | EndsCCW (Ga x.1 0) (arrowPath x.2.2 0) (Gb x.1 0)} :=
    hc hA hD hB
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter m7)))))

/-- Almost surely, a property of `ω` holds at every lattice shift of `ω`. -/
theorem endpoints_ae_forall_latticeShift (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Φ : Config → Prop} (h : ∀ᵐ ω ∂P, Φ ω) :
    ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, Φ (latticeShift u ω) :=
  ae_all_iff.2 fun u => (hP.ergodic.1 u).quasiMeasurePreserving.ae h

/-- For almost every `ω` and every `u`, the empirical point `empPoint H B ω u` is good. -/
theorem ae_empPoint_mem_endpointGood (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω)) :
    ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, empPoint H B ω u ∈ endpointGood Ga Gb Gm := by
  have hΦ : ∀ᵐ ω ∂P, ∀ u : ℤ × ℤ, IsMetricConfig (latticeShift u ω) ∧
      Ga (latticeShift u ω) 0 ∈ rays (latticeShift u ω) 0 ∧
      Gb (latticeShift u ω) 0 ∈ rays (latticeShift u ω) 0 ∧
      Gm (latticeShift u ω) 0 ∈ rays (latticeShift u ω) 0 ∧
      EndsCCW (Gm (latticeShift u ω) 0) (Ga (latticeShift u ω) 0) (Gb (latticeShift u ω) 0) := by
    refine endpoints_ae_forall_latticeShift P hP
      (Φ := fun ω => IsMetricConfig ω ∧ Ga ω 0 ∈ rays ω 0 ∧ Gb ω 0 ∈ rays ω 0 ∧
        Gm ω 0 ∈ rays ω 0 ∧ EndsCCW (Gm ω 0) (Ga ω 0) (Gb ω 0)) ?_
    filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hGm.1.2.1,
      ae_endsCCW_neg_gap P hP hab hGa hGb hGm] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2 0, h3 0, h4 0, h5 0⟩
  filter_upwards [hΦ, hH, hBH, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2,
    ae_endsCCW_gap_latticeShift_iff P hP hGa hGb, ae_isMetricConfig P hP]
    with ω hω hroot hbus hrA hrB hcoA hcoB hiff hmet u
  obtain ⟨h1, h2, h3, h4, h5⟩ := hω u
  have hrec := (isRecovering_of_isAllRootFamily_proof hmet hroot.1 hbus).2.2.2.2.2
  have hd : arrowPath (empPoint H B ω u).2.2 0 = fun j => H ω u j - u :=
    mixFlow_arrowPath_shift (H ω) hrec u
  have hg : (fun j => H ω u j - u) ∈ rays (latticeShift u ω) 0 := by
    rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
    simpa using hroot.1.1 u
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · show arrowPath (empPoint H B ω u).2.2 0 ∈ rays (empPoint H B ω u).1 0
    rw [hd]; exact hg
  · show EndsCCW (Ga (latticeShift u ω) 0) (arrowPath (empPoint H B ω u).2.2 0)
      (Gb (latticeShift u ω) 0)
    rw [hd, hiff u 0 _ hg]
    have hsub : (fun i => (fun j => H ω u j - u) i + u) = H ω u := by funext i; simp
    rw [hsub, zero_add]
    exact (PartB.GapSetAux.endsCCW_congr_coalesce_all (hcoA 0 u) (hroot.1.2 0 u)
      (hcoB 0 u)).1 hroot.2

end AhlbergHoffman.A2.PartD
