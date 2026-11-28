/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.Stationarity
public import AhlbergHoffman.A2.PartC.Barrier.Measurable
public import AhlbergHoffman.A2.PartC.Barrier.CornerEvent
public import AhlbergHoffman.A2.PartC.MidpointAux.Walks

/-! # Measurable endpoint wedge and bracket events -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

def expectationEnd_wedgeEvent (a b : Config → ℕ → ℤ × ℤ)
    (x z : ℤ × ℤ) : Set Config :=
  latticeShift x ⁻¹' Barrier.wedgeByWalkEvent a b z

theorem expectationEnd_measurableSet_wedgeEvent
    (a b : Config → ℕ → ℤ × ℤ)
    (ha : ∀ n, Measurable fun ω => a ω n)
    (hb : ∀ n, Measurable fun ω => b ω n) (x z : ℤ × ℤ) :
    MeasurableSet (expectationEnd_wedgeEvent a b x z) :=
  (Barrier.measurableSet_wedgeByWalkEvent a b ha hb z).preimage
    (measurable_latticeShift x)

theorem expectationEnd_wedgeEvent_ae_eq (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (a b E : Config → ℕ → ℤ × ℤ)
    (hgood : ∀ᵐ ω ∂P, a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
      EndsCCW (b ω) (E ω) (a ω)) (x z : ℤ × ℤ) :
    expectationEnd_wedgeEvent a b x z =ᵐ[P] shiftedWedgeEvent a b E x z := by
  filter_upwards [(hP.ergodic.1 x).quasiMeasurePreserving.ae (ae_isMetricConfig P hP),
    (hP.ergodic.1 x).quasiMeasurePreserving.ae hgood] with ω hω hg
  apply propext
  constructor
  · intro hz
    exact ⟨hω, hg.1, hg.2.1, hg.2.2.1, Or.inr hg.2.2.2,
      (Barrier.mem_wedgeByWalkEvent_iff hω hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 z).mp hz⟩
  · rintro ⟨_, _, _, _, _, hz⟩
    exact (Barrier.mem_wedgeByWalkEvent_iff hω hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 z).mpr hz

def expectationEnd_pairEvent
    (a b c d : Config → ℕ → ℤ × ℤ) (x u v : ℤ × ℤ) : Set Config :=
  {ω | x ∈ geoSet ω (u + x) (v + x)} ∩
    expectationEnd_wedgeEvent a b (u + x) (v - u) ∩
    expectationEnd_wedgeEvent c d (v + x) (u - v)

theorem expectationEnd_measurableSet_pairEvent
    (a b c d : Config → ℕ → ℤ × ℤ)
    (ha : ∀ n, Measurable fun ω => a ω n)
    (hb : ∀ n, Measurable fun ω => b ω n)
    (hc : ∀ n, Measurable fun ω => c ω n)
    (hd : ∀ n, Measurable fun ω => d ω n) (x u v : ℤ × ℤ) :
    MeasurableSet (expectationEnd_pairEvent a b c d x u v) :=
  ((Barrier.measurableSet_mem_geoSet x (u + x) (v + x)).inter
    (expectationEnd_measurableSet_wedgeEvent a b ha hb _ _)).inter
    (expectationEnd_measurableSet_wedgeEvent c d hc hd _ _)

theorem expectationEnd_pairEvent_shift
    (a b c d : Config → ℕ → ℤ × ℤ) (x u v : ℤ × ℤ) :
    expectationEnd_pairEvent a b c d x u v =
      latticeShift x ⁻¹' expectationEnd_pairEvent a b c d 0 u v := by
  ext ω
  simp only [expectationEnd_pairEvent, mem_inter_iff, mem_ofPred_eq,
    expectationEnd_wedgeEvent, mem_preimage, mem_geoSet_latticeShift_iff,
    add_zero, zero_add, latticeShift_latticeShift]
  rw [add_comm x u, add_comm x v]

theorem expectationEnd_measure_pairEvent_shift (P : Measure Config)
    (hP : AssumptionA2 P) (a b c d : Config → ℕ → ℤ × ℤ) (x u v : ℤ × ℤ) :
    P (expectationEnd_pairEvent a b c d x u v) =
      P (expectationEnd_pairEvent a b c d 0 u v) := by
  rw [expectationEnd_pairEvent_shift, expectationShift_measure_preimage P hP]

theorem expectationEnd_pairEvent_comm
    (a b c d : Config → ℕ → ℤ × ℤ) (x u v : ℤ × ℤ) :
    expectationEnd_pairEvent a b c d x u v =
      expectationEnd_pairEvent c d a b x v u := by
  ext ω
  simp only [expectationEnd_pairEvent, mem_inter_iff, mem_ofPred_eq, geoSet_comm]
  tauto

theorem expectationEnd_measure_pairEvent_eq_bracket (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (a b E c d F : Config → ℕ → ℤ × ℤ)
    (hgood : ∀ᵐ ω ∂P,
      (a ω ∈ rays ω 0 ∧ b ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
        EndsCCW (b ω) (E ω) (a ω)) ∧
      (c ω ∈ rays ω 0 ∧ d ω ∈ rays ω 0 ∧ F ω ∈ rays ω 0 ∧
        EndsCCW (d ω) (F ω) (c ω))) (u v : ℤ × ℤ) :
    P (expectationEnd_pairEvent a b c d 0 u v) =
      P ({ω | 0 ∈ geoSet ω u v} ∩ shiftedWedgeEvent a b E u (v - u) ∩
        shiftedWedgeEvent c d F v (u - v)) := by
  apply measure_congr
  filter_upwards [expectationEnd_wedgeEvent_ae_eq P hP a b E (hgood.mono fun _ => And.left)
    u (v - u), expectationEnd_wedgeEvent_ae_eq P hP c d F
      (hgood.mono fun _ => And.right) v (u - v)] with ω h1 h2
  simp only [expectationEnd_pairEvent, add_zero, mem_inter_iff, mem_ofPred_eq, h1, h2]

end AhlbergHoffman.A2.PartC
