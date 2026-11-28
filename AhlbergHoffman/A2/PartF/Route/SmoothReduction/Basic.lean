/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact
public import AhlbergHoffman.A2.PartC.Barrier.Support

/-!
# Smooth slopes

Excluding flat and corner slopes gives singleton contact
and support sets at the normalized contact direction.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open OneCorner

namespace SmoothReductionAux

theorem singleton_contact_of_smooth {μ : PlaneNorm} {D Q : Set Slope} {ρ : Slope}
    (hs : IsSupporting μ ρ) (hρ : ρ ∈ smoothSlopes μ D Q) :
    ∃ u : Plane, IsSmoothDir μ ρ u := by
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hs
  have hsub : (contactArc μ ρ).Subsingleton := by
    apply Set.not_nontrivial_iff.mp
    intro h
    exact hρ.2 (Or.inl (Or.inl ⟨hρ.1, h⟩))
  exact ⟨u, hsub.eq_singleton_of_mem hu⟩

end SmoothReductionAux

theorem Route.F135 : Stmt.F135 := by
  intro P _ hP μ hμ Q ρ hρ
  have hs := (slopeSet_subset_isCompact_symmetric P hP μ hμ).1 hρ.1
  obtain ⟨u, hu⟩ := SmoothReductionAux.singleton_contact_of_smooth hs hρ
  have humem : u ∈ contactArc μ ρ := by rw [hu]; exact mem_singleton u
  have hu0 : u ≠ 0 := by
    intro h
    simpa [h] using humem.1
  have hpos := Convex.pos_of_ne_zero μ.2 hu0
  have hunit : μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  have hrmem := (PartC.Barrier.mem_contactArc_iff_mem_supportSet hs humem.1).mp humem
  have hsub : (supportSet μ ((μ.1 u)⁻¹ • u)).Subsingleton := by
    apply Set.not_nontrivial_iff.mp
    intro h
    exact hρ.2 (Or.inl (Or.inr ⟨hρ.1, _, ⟨hunit, h⟩, hrmem⟩))
  have heq := hsub.eq_singleton_of_mem hrmem
  exact ⟨u, hu, ⟨hunit, ρ, heq⟩, heq⟩

end AhlbergHoffman.A2.PartF
