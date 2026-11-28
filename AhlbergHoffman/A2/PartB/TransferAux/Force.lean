/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Edge

/-!
# Forcing a minimizing walk through a decreased edge

The finite cost comparison in the one-sided root transfer: a competitor
traversing the edge once gains more than its original excess, whereas a walk
avoiding the edge retains its old cost. This comparison does not require the
modified configuration to have positive weights or unique geodesics.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

/-- The competitor need only traverse the modified edge once; other repeated
vertices or edges do not affect the cost comparison. -/
theorem mem_edges_of_update_of_count {ω : Config} {e : Edge} {s : NNReal}
    {x z : ℤ × ℤ} {p : grid.Walk x z}
    (he : p.edges.count (e : Sym2 (ℤ × ℤ)) = 1)
    (hex : (walkCost ω p : ℝ) - passageTime ω x z < (ω e : ℝ) - s)
    {r : grid.Walk x z} (hr : IsGeodesic (Function.update ω e s) r) :
    (e : Sym2 (ℤ × ℤ)) ∈ r.edges := by
  by_contra havoid
  have hcost := R418.Trap.walkCost_raise (ω := ω) (ω' := Function.update ω e s)
    (e := e) (fun f hf => Function.update_of_ne hf s ω) p
  rw [Function.update_self, he] at hcost
  push_cast at hcost
  have hmin : (walkCost (Function.update ω e s) r : ℝ) ≤
      walkCost (Function.update ω e s) p := by
    rw [hr]
    exact_mod_cast Glue.passageTime_le _ p
  have hold : (passageTime ω x z : ℝ) ≤ walkCost ω r := by
    exact_mod_cast Glue.passageTime_le ω r
  rw [walkCost_update_eq_of_not_mem_edges r havoid] at hmin
  linarith only [hcost, hmin, hold, hex]

/-- An old unique minimizing path containing the changed edge remains the
unique simple minimizing path. At zero new weight uniqueness among all walks
need not hold, which is why simplicity is explicit here. -/
theorem eq_of_isGeodesic_update_of_mem_edges {ω : Config}
    (huniq : ∀ u z : ℤ × ℤ, ∃! p : grid.Walk u z, IsGeodesic ω p)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e) {u z : ℤ × ℤ} {p r : grid.Walk u z}
    (hp : p.IsPath) (hg : IsGeodesic ω p)
    (he : (e : Sym2 (ℤ × ℤ)) ∈ p.edges)
    (hrp : r.IsPath) (hr : IsGeodesic (Function.update ω e s) r) : r = p := by
  have hp' := isGeodesic_update_of_mem_edges hs hp hg he
  have hcost : walkCost (Function.update ω e s) r =
      walkCost (Function.update ω e s) p := hr.trans hp'.symm
  have hle := walkCost_le_update_add (e := e) hs hrp
  have heq := walkCost_update_eq_of_mem_edges (ω := ω) (s := s) hp he
  have hrg : IsGeodesic ω r := by
    change walkCost ω r = _
    refine le_antisymm ?_ (Glue.passageTime_le ω r)
    have hle' : (walkCost ω r : ℝ) ≤ passageTime ω u z := by
      rw [hcost] at hle
      rw [hg] at heq
      linarith only [hle, heq]
    exact_mod_cast hle'
  exact (huniq u z).unique hrg hg

end AhlbergHoffman.A2.PartB.Transfer
