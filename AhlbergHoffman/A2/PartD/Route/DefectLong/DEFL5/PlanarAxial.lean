/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarSeq

/-!
# The planar facts for axial normals (DEFL5)

For `n ∈ {(±1, 0), (0, ±1)}` the map `x ↦ (n · x, τ · x)` is an automorphism of the square lattice, so the
strip crossing lemma of `Infra/Planar/Strip` gives `StripData`; the crossing property of walks from
boundary sites follows.
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- The four axial normals. -/
def IsAxial (n : ℤ × ℤ) : Prop := n = (1, 0) ∨ n = (0, 1) ∨ n = (-1, 0) ∨ n = (0, -1)

theorem IsAxial.of_axialOrDiagonal {n : ℤ × ℤ} (hn : IsAxialOrDiagonal n)
    (h : ¬ (n.1 ≠ 0 ∧ n.2 ≠ 0)) : IsAxial n := by
  obtain ⟨h0, h1, h2⟩ := hn
  obtain ⟨a, b⟩ := n
  have h0' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (by simp [hc.1, hc.2])
  have h' : a = 0 ∨ b = 0 := by
    by_contra hc
    push Not at hc
    exact h hc
  simp only [abs_le] at h1 h2
  simp only [IsAxial, Prod.mk.injEq]
  omega

/-- The automorphism `x ↦ (n · x, τ · x)` of the square lattice for an axial normal. -/
def axialHom (n : ℤ × ℤ) (hn : IsAxial n) : Planar.squareLattice →g Planar.squareLattice where
  toFun x := (nCoord n x, tCoord n x)
  map_rel' := by
    intro x y hxy
    rw [Planar.squareLattice_adj_iff] at hxy ⊢
    rcases hn with rfl | rfl | rfl | rfl <;> simp only [nCoord, tCoord] <;> omega

theorem axial_inj {n : ℤ × ℤ} (hn : IsAxial n) (x y : ℤ × ℤ) (h1 : nCoord n x = nCoord n y)
    (h2 : tCoord n x = tCoord n y) : x = y := by
  simp only [nCoord, tCoord] at h1 h2
  rcases hn with rfl | rfl | rfl | rfl <;> (ext <;> simp_all)

theorem stripData_axial {n : ℤ × ℤ} (hn : IsAxial n) : StripData (nCoord n) (tCoord n) where
  inj := axial_inj hn
  step := by
    intro x y hxy
    rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff] at hxy
    simp only [nCoord]
    rcases hn with rfl | rfl | rfl | rfl <;> omega
  strip := by
    intro p p' q q' P Q N M hP hQ hp hq hp' hq' hpq hqp'
    have hle : grid ≤ Planar.squareLattice := (Glue.grid_eq_squareLattice).le
    let P' := (P.mapLe hle).map (axialHom n hn)
    let Q' := (Q.mapLe hle).map (axialHom n hn)
    have hsP : ∀ v ∈ P'.support, v ∈ P.support.map (axialHom n hn) := by
      intro v hv
      have e : P'.support = P.support.map (axialHom n hn) := by
        show ((P.mapLe hle).map (axialHom n hn)).support = _
        rw [Walk.support_map, Walk.support_mapLe_eq_support]
      rwa [e] at hv
    have hsQ : ∀ v ∈ Q'.support, v ∈ Q.support.map (axialHom n hn) := by
      intro v hv
      have e : Q'.support = Q.support.map (axialHom n hn) := by
        show ((Q.mapLe hle).map (axialHom n hn)).support = _
        rw [Walk.support_map, Walk.support_mapLe_eq_support]
      rwa [e] at hv
    obtain ⟨v, hvP, hvQ⟩ := Planar.exists_mem_support_of_strip P' Q' (N := N) (M := M)
      (fun v hv => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hsP v hv)
        exact hP w hw)
      (fun v hv => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hsQ v hv)
        exact hQ w hw) hp hq hp' hq' hpq hqp'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hsP v hvP)
    obtain ⟨b, hb, hab⟩ := List.mem_map.1 (hsQ _ hvQ)
    have : a = b := axial_inj hn a b (congrArg Prod.fst hab).symm (congrArg Prod.snd hab).symm
    exact ⟨a, ha, this ▸ hb⟩

end AhlbergHoffman.A2.PartD
