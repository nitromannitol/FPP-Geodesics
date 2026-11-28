/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Events
public import AhlbergHoffman.A2.PartC.Expectation.Sectors
public import AhlbergHoffman.A2.PartC.Barrier.BackActive
public import AhlbergHoffman.A2.PartC.Barrier.Probability

/-! # Exclusion of the back wedge at deterministic endpoint shifts -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_endsCCW_of_order {ω : Config} (hω : IsMetricConfig ω)
    {R : Fin 6 → ℕ → ℤ × ℤ} (hR : ∀ i, R i ∈ rays ω 0)
    {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω 0)
    (hord : ∀ i j : Fin 6, i < j → EndsCCW (R j) E (R i))
    {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    EndsCCW (R i) (R j) (R k) :=
  Barrier.endsCCW_middle_of_chain hω hE (hR i) (hR j) (hR k)
    (hord i j hij).rotate (hord j k hjk).rotate

theorem expectationEnd_exists_forward_wedge {ω : Config} (hω : IsMetricConfig ω)
    {R : Fin 6 → Config → ℕ → ℤ × ℤ} (hR : ∀ i, R i ω ∈ rays ω 0)
    {E : Config → ℕ → ℤ × ℤ} (hE : E ω ∈ rays ω 0)
    (hord : ∀ i j : Fin 6, i < j → EndsCCW (R j ω) (E ω) (R i ω))
    {z : ℤ × ℤ} (hback : ω ∉ Barrier.wedgeByWalkEvent (R 5) (R 0) z) :
    ∃ α : Fin 5, ω ∈ Barrier.wedgeByWalkEvent (R α.castSucc) (R α.succ) z := by
  have hcover := expectation_front_back_cover hω hR hE hord
  have hz : z ∈ _ := hcover.symm ▸ mem_univ z
  rcases hz with hz | hz
  · have hfront : wedge (R 0 ω) (R 5 ω) (E ω) hω (hR 0) (hR 5) hE
        (Or.inr (hord 0 5 (by decide))) =
        ⋃ j : Fin 5, wedge (R j.castSucc ω) (R j.succ ω) (E ω) hω
          (hR j.castSucc) (hR j.succ) hE (Or.inr (hord _ _ j.castSucc_lt_succ)) := by
      have hlast : (5 : Fin 6) = Fin.last 5 := by decide
      exact (wedge_eq_of_boundary_eq hω (hR 0) (hR 0) (hR 5) (hR (Fin.last 5)) hE
        rfl (congrArg (fun j => R j ω) hlast) (hord 0 5 (by decide))
        (hord 0 (Fin.last 5) (by decide))).trans
          (wedge_eq_iUnion hω (m := 5) (by decide) hR hE
            (fun i j hij => Or.inr (hord i j hij)))
    rw [hfront] at hz
    obtain ⟨α, hα⟩ := mem_iUnion.mp hz
    exact ⟨α, (Barrier.mem_wedgeByWalkEvent_iff hω (hR _) (hR _) hE
      (hord _ _ α.castSucc_lt_succ) z).mpr hα⟩
  · exact (hback ((Barrier.mem_wedgeByWalkEvent_iff hω (hR 5) (hR 0) (hR 2)
      (expectationEnd_endsCCW_of_order hω hR hE hord (i := 0) (j := 2) (k := 5)
        (by decide) (by decide)) z).mpr hz)).elim

theorem expectationEnd_tendsto_backEvent (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (R : Fin 6 → Config → ℕ → ℤ × ℤ) (E : Config → ℕ → ℤ × ℤ)
    (hRm : ∀ i n, Measurable fun ω => R i ω n)
    {w : Plane} (hw : ‖w‖ = 1)
    (hgood : ∀ᵐ ω ∂P, (∀ i, R i ω ∈ rays ω 0) ∧ E ω ∈ rays ω 0 ∧
      (∀ i j : Fin 6, i < j → EndsCCW (R j ω) (E ω) (R i ω)) ∧
      dir (R 2 ω) = {w} ∧ w ∉ dir (R 0 ω) ∧ w ∉ dir (R 5 ω))
    (x z : ℕ → ℤ × ℤ)
    (hz : Tendsto (fun k => ‖toPlane (z k)‖) atTop atTop)
    (hdir : Tendsto (fun k => unitDir (z k)) atTop (𝓝 w)) :
    Tendsto (fun k => P (expectationEnd_wedgeEvent (R 5) (R 0) (x k) (z k)))
      atTop (𝓝 0) := by
  let A : ℕ → Set Config := fun k => Barrier.wedgeByWalkEvent (R 5) (R 0) (z k)
  have hAm (k : ℕ) : MeasurableSet (A k) :=
    Barrier.measurableSet_wedgeByWalkEvent (R 5) (R 0) (hRm 5) (hRm 0) (z k)
  have havoid : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k := by
    filter_upwards [ae_isMetricConfig P hP, hgood] with ω hω h
    have hback := expectationEnd_endsCCW_of_order hω h.1 h.2.1 h.2.2.1
      (i := 0) (j := 1) (k := 5) (by decide) (by decide)
    have hright := expectationEnd_endsCCW_of_order hω h.1 h.2.1 h.2.2.1
      (i := 1) (j := 4) (k := 5) (by decide) (by decide)
    have hinner := expectationEnd_endsCCW_of_order hω h.1 h.2.1 h.2.2.1
      (i := 1) (j := 2) (k := 4) (by decide) (by decide)
    have hew : w ∈ dir (R 2 ω) := h.2.2.2.1 ▸ mem_singleton w
    filter_upwards [Barrier.eventually_not_mem_back_wedge_of_interior_direction hω
      (h.1 0) (h.1 5) (h.1 1) (h.1 4) (h.1 2) hback hright hinner hw
      h.2.2.2.2.1 h.2.2.2.2.2 hew hz hdir] with k hk
    exact fun hmem => hk ((Barrier.mem_wedgeByWalkEvent_iff hω
      (h.1 5) (h.1 0) (h.1 1) hback (z k)).mp hmem)
  have hlim := Barrier.tendsto_measure_zero_of_ae_eventually_not_mem P A hAm havoid
  simpa only [expectationEnd_wedgeEvent, expectationShift_measure_preimage P hP] using hlim

end AhlbergHoffman.A2.PartC
