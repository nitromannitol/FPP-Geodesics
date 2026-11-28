/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceProbability
public import AhlbergHoffman.A2.PartC.MidpointAux.SharedFaceEndOrder

/-! # Shifted wedge membership between genuine directions -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

def shiftedWedgeEvent (Rm Rp E : Config → ℕ → ℤ × ℤ) (x z : ℤ × ℤ) : Set Config :=
  {ω | ∃ (hω : IsMetricConfig (latticeShift x ω))
    (hm : Rm (latticeShift x ω) ∈ rays (latticeShift x ω) 0)
    (hp : Rp (latticeShift x ω) ∈ rays (latticeShift x ω) 0)
    (he : E (latticeShift x ω) ∈ rays (latticeShift x ω) 0)
    (hx : Rm (latticeShift x ω) = Rp (latticeShift x ω) ∨
      EndsCCW (Rp (latticeShift x ω)) (E (latticeShift x ω)) (Rm (latticeShift x ω))),
    z ∈ wedge (Rm (latticeShift x ω)) (Rp (latticeShift x ω)) (E (latticeShift x ω))
      hω hm hp he hx}

theorem tendsto_shifted_wedge_compl_of_singletons (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (Rm Rp E : Config → ℕ → ℤ × ℤ)
    (hRm : ∀ n, Measurable fun ω => Rm ω n) (hRp : ∀ n, Measurable fun ω => Rp ω n)
    {a b e w : Plane}
    (hgood : ∀ᵐ ω ∂P, Rm ω ∈ rays ω 0 ∧ Rp ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
      dir (Rm ω) = {a} ∧ dir (Rp ω) = {b} ∧ dir (E ω) = {e})
    (hext : ArgCCW (InnerCone.complexOfPlane b) (InnerCone.complexOfPlane e)
      (InnerCone.complexOfPlane a))
    (hbetween : ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane w)
      (InnerCone.complexOfPlane b))
    (x z : ℕ → ℤ × ℤ) (hz : Tendsto (fun k => ‖toPlane (z k)‖) atTop atTop)
    (hdir : Tendsto (fun k => unitDir (z k)) atTop (𝓝 w)) :
    Tendsto (fun k => P (shiftedWedgeEvent Rm Rp E (x k) (z k))ᶜ) atTop (𝓝 0) := by
  let T : Set ((Plane × Plane) × Plane) := {t |
    ArgCCW (InnerCone.complexOfPlane t.1.2) (InnerCone.complexOfPlane t.2)
      (InnerCone.complexOfPlane t.1.1)}
  have hTo : IsOpen T := OuterConeArcs.isOpen_argCCW_plane
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTo ((b, a), w) hbetween
  let K : Set Plane := Metric.closedBall w (ε / 2) ∩ Metric.sphere (0 : Plane) 1
  have hKc : IsCompact K := (isCompact_closedBall w (ε / 2)).inter_right Metric.isClosed_sphere
  have hKs : K ⊆ Metric.sphere (0 : Plane) 1 := inter_subset_right
  have hK (k : Plane) (hk : k ∈ K) :
      ArgCCW (InnerCone.complexOfPlane a) (InnerCone.complexOfPlane k)
        (InnerCone.complexOfPlane b) := by
    apply @hball ((b, a), k)
    change dist ((b, a), k) ((b, a), w) < ε
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist k w)]
    exact hk.1.trans_lt (by linarith only [hε])
  have hzK : ∀ᶠ k in atTop, unitDir (z k) ∈ K := by
    filter_upwards [hdir.eventually (Metric.ball_mem_nhds w (by linarith : 0 < ε / 2)),
      hz.eventually (eventually_gt_atTop 0)] with k hk hnorm
    refine ⟨hk.le, mem_sphere_zero_iff_norm.mpr (R418.Sector.norm_unitDir ?_)⟩
    intro heq
    rw [heq, R418.toPlane_zero', norm_zero] at hnorm
    exact (lt_irrefl (0 : ℝ)) hnorm
  have hneA : e ≠ a := by
    intro h
    rw [h] at hext
    exact OuterConeArcs.argCCW_not_repeat_right _ _ hext
  have hneB : e ≠ b := by
    intro h
    rw [h] at hext
    exact OuterConeArcs.argCCW_not_repeat_left _ _ hext
  apply tendsto_shifted_wedge_compl P hP Rm Rp E hRm hRp hKc hKs ?_ x z hz hzK
  filter_upwards [ae_isMetricConfig P hP, hgood] with ω hω hg
  rcases hg with ⟨hm, hp, he, hdm, hdp, hde⟩
  refine ⟨hm, hp, he, endsCCW_of_singleton_directions hω hp he hm hdp hde hdm hext, ?_, ?_⟩
  · rw [hdm, hdp, hde]
    constructor
    · simp only [Set.disjoint_singleton_left, mem_union, mem_singleton_iff, not_or]
      exact ⟨hneA, hneB⟩
    · intro v hv u hu t ht
      rw [mem_singleton_iff] at hv hu ht
      subst v u t
      simpa only [InnerCone.complexOfPlane_apply] using hext.rotate.rotate.not_swap
  · intro k hk u hu v hv
    rw [hdm, mem_singleton_iff] at hu
    rw [hdp, mem_singleton_iff] at hv
    subst u v
    simpa only [InnerCone.complexOfPlane_apply] using hK k hk

end AhlbergHoffman.A2.PartC
