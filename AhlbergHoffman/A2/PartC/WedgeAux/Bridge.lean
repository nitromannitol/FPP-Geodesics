/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Curve
public import AhlbergHoffman.A2.PartC.WedgeAux.Bridge.Cells

/-!
# Winding numbers on connected subsets of the plane
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.Planar

/-- The winding number of a closed lattice walk is constant on every preconnected set of the plane that misses the
walk's curve, for the unit squares that the set meets. -/
theorem winding_eq_of_isPreconnected {u : ℤ × ℤ} (c : squareLattice.Walk u u) {S : Set Plane}
    (hS : IsPreconnected S) (hSc : Disjoint S (walkCurve c)) {z₁ z₂ : ℤ × ℤ}
    (h₁ : (S ∩ openSquare z₁).Nonempty) (h₂ : (S ∩ openSquare z₂).Nonempty) :
    winding c z₁ = winding c z₂ := by
  obtain ⟨p₁, hp₁, hz₁⟩ := h₁
  obtain ⟨p₂, hp₂, hz₂⟩ := h₂
  have hsub : S ⊆ (walkCurve c)ᶜ := Set.disjoint_left.mp hSc
  have h := hS.constant ((continuousOn_winding_floorSquare c).mono hsub) hp₁ hp₂
  rwa [floorSquare_eq_of_mem_openSquare hz₁, floorSquare_eq_of_mem_openSquare hz₂] at h

/-- The two unit squares on the two sides of a step of a simple lattice polygon have different winding numbers. -/
theorem winding_leftFace_ne_rightFace {u : ℤ × ℤ} {c : squareLattice.Walk u u} (hc : c.IsCycle)
    {a b : ℤ × ℤ} (hab : (a, b) ∈ c.darts.map (·.toProd)) :
    winding c (leftFace a b) ≠ winding c (rightFace a b) := by
  have hba : (b, a) ∉ c.darts.map (·.toProd) := fun h =>
    (IsCycle.ne_of_mem hc hab h) rfl
  have hnet : walkNet c a b = 1 := by
    rw [IsCycle.walkNet_eq hc, ite_eq_left hab, ite_eq_right hba, sub_zero]
  have hadj : squareLattice.Adj a b := by
    obtain ⟨d, _, he⟩ := List.mem_map.mp hab
    have h := d.adj
    rwa [show d.fst = a from congrArg Prod.fst he,
      show d.snd = b from congrArg Prod.snd he] at h
  have h := (isWindingPair_winding c).face_step a (dirIndex (b - a))
  rw [unitVec_dirIndex_sub hadj, add_sub_cancel, hnet] at h
  change winding c (face a (dirIndex (b - a))) ≠
    winding c (face a (dirIndex (b - a) - 1))
  omega

end AhlbergHoffman.A2.PartC
