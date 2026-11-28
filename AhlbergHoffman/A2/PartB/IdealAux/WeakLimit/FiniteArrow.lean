/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Potential
public import AhlbergHoffman.A2.PartB.TransferAux.Select.Choice
public import AhlbergHoffman.R418.Exist.Hitting

/-!
# Measurable finite-target arrows

At each vertex choose the first neighbor that realizes equality in the passage-time triangle
through the finite target. Such a neighbor exists away from the target on the metric event.
-/

@[expose] public section

open MeasureTheory
open AhlbergHoffman
open AhlbergHoffman.Planar
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- A direction is tight toward a finite target when the passage-time triangle is an equality. -/
def finiteTargetTight (ω : Config) (x y : WeakVertex) (k : Fin 4) : Prop :=
  passageTime ω x y = ω (R418.Exist.nbrEdge x k) +
    passageTime ω (x + unitVec k) y

/-- Choose the first tight direction, with direction 3 as fallback if none is tight. -/
noncomputable def finiteTargetDirection (ω : Config) (x y : WeakVertex) : Fin 4 :=
  Transfer.chooseCode false (fun k => finiteTargetTight ω x y k)

/-- The displacement of the selected finite-target arrow. -/
noncomputable def finiteTargetDisplacement (ω : Config) (x y : WeakVertex) : WeakVertex :=
  unitVec (finiteTargetDirection ω x y)

theorem exists_finiteTargetTightStep {ω : Config} (hω : IsMetricConfig ω)
    {x y : WeakVertex} (hxy : x ≠ y) :
    ∃ k : Fin 4, finiteTargetTight ω x y k := by
  obtain ⟨p, hp, -⟩ := hω.2.2 x y
  cases p with
  | nil => exact (hxy rfl).elim
  | cons hadj q =>
      obtain ⟨k, hk⟩ := R418.Exist.exists_unitVec_of_adj hadj
      subst_vars
      let e : Edge := ⟨s(x, x + unitVec k), hadj⟩
      have he : e = R418.Exist.nbrEdge x k := by
        apply Subtype.ext
        rfl
      have hcost : ω e + walkCost ω q = passageTime ω x y := by
        change walkCost ω (SimpleGraph.Walk.cons hadj q) = passageTime ω x y at hp
        rw [Shape.walkCost_cons] at hp
        simpa only [e] using hp
      refine ⟨k, ?_⟩
      dsimp [finiteTargetTight]
      apply le_antisymm
      · exact (Shape.passageTime_triangle ω x (x + unitVec k) y).trans
          (add_le_add (R418.Exist.passageTime_le_nbrEdge ω x k) le_rfl)
      · calc
          ω (R418.Exist.nbrEdge x k) + passageTime ω (x + unitVec k) y
              ≤ ω (R418.Exist.nbrEdge x k) + walkCost ω q := by
                gcongr
                exact Shape.passageTime_le_walkCost ω q
          _ = ω e + walkCost ω q := by rw [← he]
          _ = passageTime ω x y := hcost

theorem finiteTargetDirection_tight_of_ne {ω : Config} (hω : IsMetricConfig ω)
    {x y : WeakVertex} (hxy : x ≠ y) :
    finiteTargetTight ω x y (finiteTargetDirection ω x y) := by
  classical
  exact Transfer.chooseCode_mem false (fun k => finiteTargetTight ω x y k)
    (exists_finiteTargetTightStep hω hxy)

theorem measurable_finiteTargetDirection {y : Config → WeakVertex} (hy : Measurable y)
    (x : WeakVertex) : Measurable (fun ω => finiteTargetDirection ω x (y ω)) := by
  apply Transfer.measurable_chooseCode
  intro k
  apply measurableSet_eq_fun
    (Transfer.measurable_passageTime_selected measurable_id measurable_const hy)
  exact (measurable_pi_apply (R418.Exist.nbrEdge x k)).add
    (Transfer.measurable_passageTime_selected measurable_id measurable_const hy)

theorem measurable_finiteTargetDisplacement {y : Config → WeakVertex} (hy : Measurable y)
    (x : WeakVertex) : Measurable (fun ω => finiteTargetDisplacement ω x (y ω)) := by
  exact (measurable_from_top (f := fun k : Fin 4 => unitVec k)).comp
    (measurable_finiteTargetDirection hy x)

end AhlbergHoffman.A2.PartB.Ideal
