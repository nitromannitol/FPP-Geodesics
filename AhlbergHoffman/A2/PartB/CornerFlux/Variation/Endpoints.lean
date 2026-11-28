/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.A2.PartC.ArmsAux
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Selections
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events

/-!
# Measurable endpoint cocycles

Borel versions of the ray limits are obtained coordinate by coordinate. Their
simultaneous Busemann property uses only countable intersections over lattice
vertices. For a coalescing family, the same cocycle serves every root and is
covariant almost surely under each fixed shift.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Measurable rays have a Borel version of their Busemann limits. -/
theorem exists_measurable_busemann (P : Measure Config)
    {g : Config → Ray} (hgm : Measurable g)
    (hg : ∀ᵐ ω ∂P, g ω ∈ rays ω (g ω 0)) :
    ∃ B : Config → Cocycle, (∀ x y, Measurable (fun ω => B ω x y)) ∧
      ∀ᵐ ω ∂P, IsBusemann ω (g ω) (B ω) := by
  classical
  let raw : Config → Cocycle := fun ω x y =>
    limUnder atTop (fun k => (passageTime ω x (g ω k) : ℝ) - passageTime ω y (g ω k))
  have hraw : ∀ᵐ ω ∂P, IsBusemann ω (g ω) (raw ω) := by
    filter_upwards [hg] with ω hω
    obtain ⟨C, hC⟩ := R418.exists_isBusemann ω hω.2
    intro x y
    change Tendsto _ _ (𝓝 (limUnder atTop _))
    rw [(hC x y).limUnder_eq]
    exact hC x y
  have hm : ∀ x y, AEMeasurable (fun ω => raw ω x y) P := by
    intro x y
    apply aemeasurable_of_tendsto_metrizable_ae'
      (fun k => ((Transfer.measurable_passageTime_selected measurable_id measurable_const
        ((measurable_pi_apply k).comp hgm)).coe_nnreal_real.sub
        (Transfer.measurable_passageTime_selected measurable_id measurable_const
          ((measurable_pi_apply k).comp hgm)).coe_nnreal_real).aemeasurable)
    filter_upwards [hraw] with ω hω
    exact hω x y
  let B : Config → Cocycle := fun ω x y => (hm x y).mk (fun ω => raw ω x y) ω
  have heq : ∀ᵐ ω ∂P, ∀ x y, raw ω x y = B ω x y := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro y
    exact (hm x y).ae_eq_mk
  refine ⟨B, fun x y => (hm x y).measurable_mk, ?_⟩
  filter_upwards [hraw, heq] with ω hω heq
  have heq' : raw ω = B ω := funext (fun x => funext (heq x))
  rwa [← heq']

/-- A canonical family's measurable Busemann field is common to every root and covariant. -/
theorem exists_measurable_canonical_busemann (P : Measure Config)
    (hP : IsTranslationInvariant P)
    {G : Config → Vertex → Ray} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) :
    ∃ B : Config → Cocycle, (∀ x y, Measurable (fun ω => B ω x y)) ∧
      (∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (B ω)) ∧
      (∀ᵐ ω ∂P, IsCocycle (B ω) ∧ IsDominated ω (B ω)) ∧
      ∀ z, ∀ᵐ ω ∂P, ∀ x y,
        B (latticeShift z ω) x y = B ω (x + z) (y + z) := by
  have hgm : Measurable (fun ω => G ω 0) := (measurable_pi_apply 0).comp hG.1.1
  have hg : ∀ᵐ ω ∂P, G ω 0 ∈ rays ω (G ω 0 0) := by
    filter_upwards [hG.1.2.1] with ω hω
    rw [(hω 0).1]
    exact hω 0
  obtain ⟨B, hBm, hB⟩ := exists_measurable_busemann P hgm hg
  have hBall : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (B ω) := by
    filter_upwards [hB, hG.1.2.2.2] with ω hω hcoal x
    exact R418.IsBusemann.of_coalesce hω (hcoal 0 x)
  refine ⟨B, hBm, hBall, ?_, ?_⟩
  · filter_upwards [hBall] with ω hω
    exact ⟨isCocycle_of_isBusemann (hω 0), isDominated_of_isBusemann (hω 0)⟩
  · intro z
    have hshift : ∀ᵐ ω ∂P, ∀ x, IsBusemann (latticeShift z ω)
        (G (latticeShift z ω) x) (B (latticeShift z ω)) :=
      (hP z).quasiMeasurePreserving.ae hBall
    filter_upwards [hBall, hshift, hG.1.2.2.1] with ω hω hs hcov x y
    apply tendsto_nhds_unique (hs 0 x y)
    apply (hω z (x + z) (y + z)).congr
    intro k
    rw [hcov 0 z]
    simp only [zero_add, passageTime_latticeShift, sub_add_cancel]

/-- Unique tight successors recover a ray from the canonical endpoint cocycle. -/
theorem eq_canonical_of_isBusemann {P : Measure Config}
    {Ga Gb : Config → Vertex → Ray} (hfacts : GapFacts P Ga Gb)
    {ω : Config} (hω : IsMetricConfig ω) {H : Vertex → Ray}
    (hH : ∀ x, H x ∈ rays ω x) (hcoal : ∀ x y, Coalesce (H x) (H y))
    {C : Cocycle} (hC : IsBusemann ω (H 0) C)
    {x : Vertex} {g : Ray} (hg : g ∈ rays ω x) (hCg : IsBusemann ω g C) :
    g = H x := by
  obtain ⟨_, hcompat, huniq⟩ := hfacts.canonical hω hH hcoal hC
  funext k
  induction k with
  | zero => exact hg.1.trans (hH x).1.symm
  | succ k ih =>
    calc
      g (k + 1) = H (g k) 1 := (huniq _ _).mp
        (PartC.isTightSuccessor_of_isBusemann_ray hg.2 hCg k)
      _ = H (H x k) 1 := congrArg (fun v => H v 1) ih
      _ = H x (k + 1) := hcompat x k 1

/-- Strictly interior rays cannot have either canonical endpoint cocycle. -/
theorem not_endpoint_busemann_of_interior {P : Measure Config}
    {Ga Gb : Config → Vertex → Ray} (hfacts : GapFacts P Ga Gb)
    {ω : Config} (hω : IsMetricConfig ω)
    (hGa : ∀ x, Ga ω x ∈ rays ω x) (hGb : ∀ x, Gb ω x ∈ rays ω x)
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    {Ba Bb : Cocycle} (hBa : IsBusemann ω (Ga ω 0) Ba)
    (hBb : IsBusemann ω (Gb ω 0) Bb)
    {x : Vertex} {g : Ray} (hg : Interior Ga Gb ω x g) :
    ¬ IsBusemann ω g Ba ∧ ¬ IsBusemann ω g Bb := by
  constructor
  · intro h
    exact hg.2.distinct.1
      (eq_canonical_of_isBusemann hfacts hω hGa hca hBa hg.1 h).symm
  · intro h
    exact hg.2.distinct.2.1
      (eq_canonical_of_isBusemann hfacts hω hGb hcb hBb hg.1 h)

end AhlbergHoffman.A2.PartB.CornerFlux
