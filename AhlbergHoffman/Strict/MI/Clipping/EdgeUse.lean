/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Clipping.Coercive

/-! # Monotonicity of edge use under forcing its clipped weight -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.MI

theorem mem_walkEdges_iff {u v : ℤ × ℤ} (path : grid.Walk u v) (e : Edge) :
    e ∈ walkEdges path ↔ e.val ∈ path.edges := by
  simp only [walkEdges, SimpleGraph.Walk.edges, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d, hd, Subtype.ext he⟩

theorem clippedWalkCost_update_eq_of_not_mem (M : ℝ≥0) (ω : Config) (e : Edge)
    {u v : ℤ × ℤ} (path : grid.Walk u v) (he : e ∉ walkEdges path) :
    clippedWalkCost (Function.update ω e M) M path = clippedWalkCost ω M path := by
  classical
  simp only [clippedWalkCost_eq]
  apply congrArg NNReal.toReal
  apply AhlbergHoffman.Shape.dependsOn_walkCost path
  intro f hf
  have hfe : f ≠ e := by
    rintro rfl
    exact he ((mem_walkEdges_iff path _).mpr hf)
  simp only [clipConfig, Function.update_of_ne hfe]

/-- Raising one clipped weight cannot make the first minimizer start using that edge. -/
theorem selected_update_max_edge_subset (M : ℝ≥0) (ω : Config) (e : Edge)
    {u v : ℤ × ℤ} {p q : grid.Walk u v}
    (hp : IsSelectedGeodesic ω M p)
    (hq : IsSelectedGeodesic (Function.update ω e M) M q)
    (he : e ∈ walkEdges q) : e ∈ walkEdges p := by
  classical
  by_contra hep
  have hsame := clippedWalkCost_update_eq_of_not_mem M ω e p hep
  have hm : clippedWalkCost ω M q ≤ clippedWalkCost (Function.update ω e M) M q := by
    simpa only [clippedWalkCost_eq] using
      NNReal.coe_le_coe.mpr (walkCost_mono (clipConfig_update_max_mono M ω e) q)
  have hcost : clippedWalkCost ω M p = clippedWalkCost ω M q :=
    le_antisymm (hp.2.1 q) (hm.trans ((hq.2.1 p).trans_eq hsame))
  have hcost' : clippedWalkCost (Function.update ω e M) M p =
      clippedWalkCost (Function.update ω e M) M q := by
    rw [hsame]
    exact le_antisymm ((hp.2.1 q).trans hm) ((hq.2.1 p).trans_eq hsame)
  have hpq : p = q := walkCode_injective
    (le_antisymm (hp.2.2 q hq.1 hcost.symm) (hq.2.2 p hp.1 hcost'))
  exact hep (hpq.symm ▸ he)

theorem clipConfig_update_max_eq (M : ℝ≥0) (ω : Config) (e : Edge) (he : M ≤ ω e) :
    clipConfig M (Function.update ω e M) = clipConfig M ω := by
  classical
  funext f
  by_cases hf : f = e
  · subst f
    simp only [clipConfig, Function.update_self, clipWeight_coe, min_self, min_eq_right he]
  · simp only [clipConfig, Function.update_of_ne hf]

theorem isSelectedGeodesic_of_clipConfig_eq {ω η : Config} {M : ℝ≥0∞}
    (h : clipConfig M ω = clipConfig M η) {u v : ℤ × ℤ} {path : grid.Walk u v}
    (hp : IsSelectedGeodesic ω M path) : IsSelectedGeodesic η M path := by
  simpa only [IsSelectedGeodesic, clippedWalkCost_eq, h] using hp

end AhlbergHoffman.Strict.MI
