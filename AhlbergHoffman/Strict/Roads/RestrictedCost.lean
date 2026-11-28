/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.RestrictedMinimum
import AhlbergHoffman.Infra.Shape.Cylinder
import AhlbergHoffman.Strict.MI.Selection.Competitor

/-! # Confined walks and the exact restricted passage cost

Loop deletion preserves confinement
and cannot increase cost, including when weights vanish.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem walkCost_toPath_le (ω : Config) {u v : ℤ × ℤ} (path : grid.Walk u v) :
    walkCost ω path.toPath.val ≤ walkCost ω path := by
  unfold walkCost
  exact (path.darts_bypass_sublist_darts.map (fun d => ω ⟨d.edge, d.edge_mem⟩)).sum_le_sum
    (fun _ _ => bot_le)

theorem nonempty_restrictedPath_of_walk {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (path : grid.Walk u v) (hV : ∀ x ∈ path.support, x ∈ V) :
    Nonempty (RestrictedPath V u v) :=
  ⟨⟨path.toPath.val, path.toPath.property,
    fun x hx => hV x (path.support_toPath_subset_support hx)⟩⟩

def restrictedCost (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] (ω : Config) : ℝ≥0 :=
  walkCost ω (restrictedMinimum V u v ω).val

theorem restrictedCost_le_walkCost {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    [Nonempty (RestrictedPath V u v)] (ω : Config) (path : grid.Walk u v)
    (hV : ∀ x ∈ path.support, x ∈ V) : restrictedCost V u v ω ≤ walkCost ω path := by
  let q : RestrictedPath V u v := ⟨path.toPath.val, path.toPath.property,
    fun x hx => hV x (path.support_toPath_subset_support hx)⟩
  exact ((restrictedMinimum_spec V u v ω).1 q).trans (walkCost_toPath_le ω path)

theorem passageTime_le_restrictedCost (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] (ω : Config) :
    passageTime ω u v ≤ restrictedCost V u v ω :=
  Shape.passageTime_le_walkCost ω _

theorem measurable_restrictedCost (V : Finset (ℤ × ℤ)) (u v : ℤ × ℤ)
    [Nonempty (RestrictedPath V u v)] : Measurable (restrictedCost V u v) := by
  classical
  let : MeasurableSpace (RestrictedPath V u v) := ⊤
  have hs : Measurable (restrictedMinimum V u v) := by
    apply measurable_to_countable'
    intro path
    exact measurableSet_restrictedMinimum_eq V u v path
  have hc : Measurable (fun q : Config × RestrictedPath V u v => walkCost q.1 q.2.val) :=
    measurable_from_prod_countable_left fun path => Shape.measurable_walkCost path.val
  exact hc.comp (measurable_id.prodMk hs)

theorem restrictedCost_eq_of_selected_confined {V : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    [Nonempty (RestrictedPath V u v)] {ω : Config} {path : grid.Walk u v}
    (hp : IsSelectedGeodesic ω ⊤ path) (hV : ∀ x ∈ path.support, x ∈ V) :
    restrictedCost V u v ω = passageTime ω u v := by
  apply le_antisymm ?_ (passageTime_le_restrictedCost V u v ω)
  have he : walkCost ω path = passageTime ω u v := by
    apply le_antisymm ?_ (Shape.passageTime_le_walkCost ω path)
    have : Nonempty (grid.Walk u v) := ⟨path⟩
    apply le_ciInf
    intro other
    exact_mod_cast (show (walkCost ω path : ℝ) ≤ (walkCost ω other : ℝ) from by
      simpa only [MI.clippedWalkCost_top] using hp.2.1 other)
  exact (restrictedCost_le_walkCost ω path hV).trans_eq he

end AhlbergHoffman.Strict.Roads
