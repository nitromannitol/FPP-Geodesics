/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Trap.Walk

/-!
# Walk-level helpers for the forcing step of capped connector fusion

Segments `h[a, b]` of a nearest-neighbour path as walks with the endpoint `h b`, geodesic pieces of
geodesic concatenations, and the lowered-edge cost comparison used by `FusionForcing`.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartD

/-- The segment `h a, …, h b` of a nearest-neighbour path. -/
def fusionSeg (h : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (h k) (h (k + 1))) (a b : ℕ) (hab : a ≤ b) :
    grid.Walk (h a) (h b) :=
  (raySegment h hg a (b - a)).copy rfl (congrArg h (by omega))

theorem fusionSeg_length (h : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (h k) (h (k + 1))) (a b : ℕ)
    (hab : a ≤ b) : (fusionSeg h hg a b hab).length = b - a := by
  simp [fusionSeg, Glue.length_raySegment]

theorem fusionSeg_getVert (h : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (h k) (h (k + 1))) (a b : ℕ)
    (hab : a ≤ b) (k : ℕ) (hk : k ≤ b - a) : (fusionSeg h hg a b hab).getVert k = h (a + k) := by
  simp only [fusionSeg, SimpleGraph.Walk.getVert_copy]
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [Glue.length_raySegment]; exact hk)]
  simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range]

theorem fusionSeg_isGeodesic {ω : Config} {h : ℕ → ℤ × ℤ} (hr : IsRay ω h)
    (hg : ∀ k, grid.Adj (h k) (h (k + 1))) (a b : ℕ) (hab : a ≤ b) :
    IsGeodesic ω (fusionSeg h hg a b hab) := by
  obtain ⟨_, hgeo⟩ := hr
  have key : ∀ m (e : a + (b - a) = m), IsGeodesic ω ((raySegment h hg a (b - a)).copy rfl (congrArg h e)) := by
    intro m e
    subst e
    exact hgeo a (b - a)
  exact key b (by omega)

theorem fusionSeg_edge_mem (h : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (h k) (h (k + 1))) (a b : ℕ)
    (hab : a ≤ b) {k : ℕ} (hak : a ≤ k) (hkb : k < b) :
    s(h k, h (k + 1)) ∈ (fusionSeg h hg a b hab).edges := by
  have hl := fusionSeg_length h hg a b hab
  have h1 := PartB.Transfer.edge_mem_of_getVert (fusionSeg h hg a b hab) (i := k - a) (by omega)
  rw [fusionSeg_getVert h hg a b hab _ (by omega), fusionSeg_getVert h hg a b hab _ (by omega)] at h1
  have e1 : a + (k - a) = k := by omega
  have e2 : a + (k - a + 1) = k + 1 := by omega
  rwa [e1, e2] at h1

/-- The two pieces of a geodesic concatenation are geodesics. -/
theorem fusion_isGeodesic_of_append {ω : Config} {u v w : ℤ × ℤ} {p : grid.Walk u v}
    {q : grid.Walk v w} (hpq : IsGeodesic ω (p.append q)) : IsGeodesic ω p ∧ IsGeodesic ω q := by
  have hc := Glue.walkCost_append ω p q
  unfold IsGeodesic at *
  have h1 : (passageTime ω u v : ℝ) ≤ walkCost ω p := by exact_mod_cast Glue.passageTime_le ω p
  have h2 : (passageTime ω v w : ℝ) ≤ walkCost ω q := by exact_mod_cast Glue.passageTime_le ω q
  have h3 : (passageTime ω u w : ℝ) ≤ passageTime ω u v + passageTime ω v w := by
    exact_mod_cast AhlbergHoffman.Shape.passageTime_triangle ω u v w
  have h4 : (walkCost ω p : ℝ) + walkCost ω q = passageTime ω u w := by
    rw [← hpq, hc]; push_cast; ring
  constructor
  · apply le_antisymm _ (Glue.passageTime_le ω p)
    · exact_mod_cast (by linarith : (walkCost ω p : ℝ) ≤ passageTime ω u v)
  · apply le_antisymm _ (Glue.passageTime_le ω q)
    exact_mod_cast (by linarith : (walkCost ω q : ℝ) ≤ passageTime ω v w)

end AhlbergHoffman.A2.PartD
