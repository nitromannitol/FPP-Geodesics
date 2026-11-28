/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Tight.Basic

/-!
# Rooted barriers from inward density and cofinality

At any root there are interior rays strictly below and strictly above a prescribed
interior ray rooted elsewhere (inward prefix density and cofinality), and the interior condition at one root
passes to another root through coalescence of the boundary families.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

variable {ω : Config} {Ga Gb : Config → Vertex → Ray}

/-- A rooted interior ray strictly below a given interior ray. -/
theorem exists_lower_barrier (hinw : InwardAt ω Ga Gb) (hcof : CofinalAt ω Ga Gb) (x : Vertex)
    {g' : Ray} (hg' : g' ∈ rays ω (g' 0))
    (hg'o : EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0))) :
    ∃ L, L ∈ rays ω x ∧ EndsCCW (Ga ω x) L (Gb ω x) ∧ EndsCCW (Ga ω x) L g' := by
  choose gs hr ho hag using fun m => (hinw x m).1
  have hlim : Tendsto gs atTop (𝓝 (Ga ω x)) := tendsto_of_agreeUpTo hag
  have hev := (hcof x gs (fun n => ⟨hr n, ho n⟩) g' hg' hg'o).1 hlim
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨gs n, hr n, ho n, hn⟩

/-- A rooted interior ray strictly above a given interior ray. -/
theorem exists_upper_barrier (hinw : InwardAt ω Ga Gb) (hcof : CofinalAt ω Ga Gb) (x : Vertex)
    {g' : Ray} (hg' : g' ∈ rays ω (g' 0))
    (hg'o : EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0))) :
    ∃ H, H ∈ rays ω x ∧ EndsCCW (Ga ω x) H (Gb ω x) ∧ EndsCCW g' H (Gb ω x) := by
  choose gs hr ho hag using fun m => (hinw x m).2
  have hlim : Tendsto gs atTop (𝓝 (Gb ω x)) := tendsto_of_agreeUpTo hag
  have hev := (hcof x gs (fun n => ⟨hr n, ho n⟩) g' hg' hg'o).2 hlim
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨gs n, hr n, ho n, hn⟩

theorem coalesce_refl' (g : Ray) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩

/-- The interior condition of a ray passes between roots when both boundary families coalesce. -/
theorem endsCCW_boundary_transfer (hω : IsMetricConfig ω)
    (hA : ∀ y, Ga ω y ∈ rays ω y) (hB : ∀ y, Gb ω y ∈ rays ω y)
    (hcA : ∀ y z, Coalesce (Ga ω y) (Ga ω z)) (hcB : ∀ y z, Coalesce (Gb ω y) (Gb ω z))
    {g : Ray} {y : Vertex} (hg : g ∈ rays ω (g 0)) (x : Vertex)
    (h : EndsCCW (Ga ω y) g (Gb ω y)) : EndsCCW (Ga ω x) g (Gb ω x) :=
  AhlbergHoffman.A2.PartA.endsCCW_of_coalesce
    (Glue.isRay_planar hω.1 (hA y).2) (Glue.isRay_planar hω.1 hg.2)
    (Glue.isRay_planar hω.1 (hB y).2)
    (Glue.isRay_planar hω.1 (hA x).2) (Glue.isRay_planar hω.1 hg.2)
    (Glue.isRay_planar hω.1 (hB x).2)
    (hcA y x) (coalesce_refl' g) (hcB y x) h

end AhlbergHoffman.A2.PartB.CornerFlux
