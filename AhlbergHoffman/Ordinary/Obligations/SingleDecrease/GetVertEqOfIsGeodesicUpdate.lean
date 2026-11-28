/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.GetVertEqOfIsGeodesicUpdateAuxGeometry

/-!
# Position preservation after lowering one ray edge

Source: Part I, Section 9 (the minimizing prefix through the lowered edge still minimizes; geodesics using the bond traverse it at the same position).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Position preservation after lowering one ray edge** (Part I, Section 9). Let `g` be a ray from `g 0` and lower the
weight of its `i`-th edge to `s ≤ ω e`. If in the lowered configuration all weights are positive and finite geodesics
are unique, then every geodesic walk from `g 0` that uses this edge traverses it as its `i`-th step, in the same
orientation, after the first `i` steps of `g`. -/
theorem getVert_eq_of_isGeodesic_update (ω : Config) (g : ℕ → ℤ × ℤ) (hg : IsRay ω g) (i : ℕ) (s : ℝ≥0)
    (hs : s ≤ ω (R413.toEdge (g i) (g (i + 1))))
    (hpos : ∀ e : Edge, 0 < Function.update ω (R413.toEdge (g i) (g (i + 1))) s e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v,
      IsGeodesic (Function.update ω (R413.toEdge (g i) (g (i + 1))) s) p)
    {z : ℤ × ℤ} (p : grid.Walk (g 0) z)
    (hp : IsGeodesic (Function.update ω (R413.toEdge (g i) (g (i + 1))) s) p)
    (hmem : ((R413.toEdge (g i) (g (i + 1)) : Edge) : Sym2 (ℤ × ℤ)) ∈ p.edges) :
    ∀ j : ℕ, j ≤ i + 1 → p.getVert j = g j := by
  obtain ⟨hadj, hgeo⟩ := hg
  set e : Edge := R413.toEdge (g i) (g (i + 1)) with he_def
  have hecoe : (e : Sym2 (ℤ × ℤ)) = s(g i, g (i + 1)) := R413.coe_toEdge (hadj i)
  have hmono : ∀ f, Function.update ω e s f ≤ ω f := by
    intro f
    by_cases hf : f = e
    · subst hf
      simpa only [Function.update_self] using hs
    · rw [Function.update_of_ne hf]
  have hωpos : ∀ f : Edge, 0 < ω f := fun f => lt_of_lt_of_le (hpos f) (hmono f)
  have hspos : (0 : ℝ) < s := by
    have := hpos e
    rw [Function.update_self] at this
    exact_mod_cast this
  -- the old prefix through the lowered edge is still a geodesic
  have hP : IsGeodesic ω (Glue.rayPrefix g hadj (i + 1)) := Glue.isGeodesic_rayPrefix hadj hgeo (i + 1)
  have hPpath : (Glue.rayPrefix g hadj (i + 1)).IsPath := Glue.isPath_of_isGeodesic hωpos hP
  have hlenP : i < (Glue.rayPrefix g hadj (i + 1)).length := by
    rw [Glue.length_rayPrefix]; omega
  have hPe : (e : Sym2 (ℤ × ℤ)) ∈ (Glue.rayPrefix g hadj (i + 1)).edges := by
    have h := GetVertEqOfIsGeodesicUpdateAux.mem_edges_getVert _ hlenP
    rwa [R418.Trap.getVert_rayPrefix g hadj (by omega : i ≤ i + 1),
      R418.Trap.getVert_rayPrefix g hadj (le_refl (i + 1)), ← hecoe] at h
  have hP' : IsGeodesic (Function.update ω e s) (Glue.rayPrefix g hadj (i + 1)) :=
    GetVertEqOfIsGeodesicUpdateAux.isGeodesic_update_of_mem_edges hs hPpath hP hPe
  -- in the lowered configuration `T'(g 0, g (i+1)) = T'(g 0, g i) + s`
  have hstep : (passageTime (Function.update ω e s) (g 0) (g (i + 1)) : ℝ) =
      passageTime (Function.update ω e s) (g 0) (g i) + s := by
    have h := GetVertEqOfIsGeodesicUpdateAux.passageTime_getVert_succ hP' hlenP
    rw [R418.Trap.getVert_rayPrefix g hadj (by omega : i ≤ i + 1),
      R418.Trap.getVert_rayPrefix g hadj (le_refl (i + 1)),
      GetVertEqOfIsGeodesicUpdateAux.wt_eq_of_coe_eq (hadj i) hecoe, Function.update_self] at h
    exact h
  -- `p` traverses the bond at some index `m`
  obtain ⟨m, hm, hmeq⟩ := GetVertEqOfIsGeodesicUpdateAux.exists_getVert_of_mem_edges p hmem
  rw [hecoe, Sym2.eq_iff] at hmeq
  rcases hmeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the orientation `g i → g (i+1)`: uniqueness gives the prefix
    obtain ⟨hmi, hv⟩ := GetVertEqOfIsGeodesicUpdateAux.walk_getVert_eq_of_isGeodesic_rayPrefix
      huniq hadj hP' hp (j := m + 1) (by omega) h2
    intro j hj
    exact hv j (by omega)
  · -- the orientation `g (i+1) → g i` is impossible: it forces `2 s = 0`
    exfalso
    have h3 := GetVertEqOfIsGeodesicUpdateAux.passageTime_getVert_succ hp hm
    rw [h1, h2, GetVertEqOfIsGeodesicUpdateAux.wt_eq_of_coe_eq (hadj i).symm
      (hecoe.trans Sym2.eq_swap), Function.update_self] at h3
    linarith only [hstep, h3, hspos]

end AhlbergHoffman.Ordinary
