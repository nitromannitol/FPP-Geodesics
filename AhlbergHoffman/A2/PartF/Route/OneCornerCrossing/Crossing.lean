/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing
public import AhlbergHoffman.A2.PartC.Barrier.InnerSupport
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.DirAux

/-!
# Directions at interior corner slopes

The contact arcs are singletons, and the nonempty
ray direction sets contained in these arcs therefore equal them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F100 : Stmt.F100 := by
  intro P inst hP μ hμ C hC p u hu r₁ r₂ hr₁ hr₂
  have hc₁ : contactArc μ r₁ = {u} := by
    rw [hu.2]
    exact PartC.Barrier.contactArc_eq_singleton_of_supportInterior_corner hu.1 hr₁.2
  have hc₂ : contactArc μ r₂ = {u} := by
    rw [hu.2]
    exact PartC.Barrier.contactArc_eq_singleton_of_supportInterior_corner hu.1 hr₂.2
  refine ⟨hc₁, hc₂, ?_⟩
  have hG₁ := (hC r₁ hr₁.1).1
  have hG₂ := (hC r₂ hr₂.1).1
  filter_upwards [PartA.ae_dir_subset_contactArc P hP μ hμ hG₁,
    PartA.ae_dir_subset_contactArc P hP μ hμ hG₂,
    ae_isMetricConfig P hP, hG₁.1.2.1, hG₂.1.2.1] with ω hd₁ hd₂ hω hg₁ hg₂ x
  constructor
  · exact Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨
      (PartA.dir_nonempty_isCompact_isConnected_aux hω (hg₁ x)).1,
      fun v hv => Set.mem_singleton_iff.mp (hc₁ ▸ hd₁ x hv)⟩
  · exact Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨
      (PartA.dir_nonempty_isCompact_isConnected_aux hω (hg₂ x)).1,
      fun v hv => Set.mem_singleton_iff.mp (hc₂ ▸ hd₂ x hv)⟩

end AhlbergHoffman.A2.PartF
