/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.SelectedIntervals
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Frames

/-! # The actual comparison mesh and its longitudinal translations

The network-frame identities are applied to the actual recipe coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem transverse_ne (o : Fin 2) : Gauges.transverse o ≠ o := by
  intro h
  have he := congrArg Fin.val h
  have ho := o.isLt
  simp only [Gauges.transverse] at he
  omega

theorem meshPoint_fst (I : Run P p S) (w : WorldKey) (x : Plane) :
    (Gauges.meshPoint I w x).1 =
      networkFrame I.plan.g ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)))
        (Gauges.orientation w) := by
  rfl

theorem meshPoint_snd (I : Run P p S) (w : WorldKey) (x : Plane) :
    (Gauges.meshPoint I w x).2 =
      networkFrame I.plan.g ((1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)))
        (Gauges.transverse (Gauges.orientation w)) := by
  rfl

theorem toPlane_periods (I : Run P p S) (o : Fin 2) :
    toPlane (I.periods o) = (I.n : ℝ) • direction I o := by
  fin_cases o
  · exact Classical.choose_spec I.roads.2.1.period_lattice
  · exact Classical.choose_spec I.roads.2.2.period_lattice

theorem networkFrame_direction (I : Run P p S) (o : Fin 2) :
    networkFrame I.plan.g (direction I o) = Pi.single o 1 := by
  fin_cases o
  · exact networkFrame_directionA I.plan.g
  · exact networkFrame_directionB I.plan.g

theorem networkFrame_periods (I : Run P p S) (o : Fin 2) :
    networkFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (I.periods o)) = Pi.single o 1 := by
  rw [toPlane_periods, smul_smul, one_div_mul_cancel (by exact_mod_cast I.n.ne_zero),
    one_smul, networkFrame_direction]

theorem meshPoint_snd_add_period (I : Run P p S) (w : WorldKey) (x : Plane)
    (o : Fin 2) (k : ℤ) :
    (Gauges.meshPoint I w (x + toPlane (k • I.periods o))).2 =
      (Gauges.meshPoint I w x).2 +
        (k : ℝ) * (Pi.single o (1 : ℝ) : Fin 2 → ℝ)
          (Gauges.transverse (Gauges.orientation w)) := by
  rw [meshPoint_snd, meshPoint_snd, R418.toPlane_zsmul,
    show x + (k : ℝ) • toPlane (I.periods o) - toPlane (Gauges.origin w) =
      (x - toPlane (Gauges.origin w)) + (k : ℝ) • toPlane (I.periods o) by abel,
    smul_add]
  rw [show (1 / (I.n : ℝ)) • ((k : ℝ) • toPlane (I.periods o)) =
    (k : ℝ) • ((1 / (I.n : ℝ)) • toPlane (I.periods o)) by module]
  rw [map_add, show networkFrame I.plan.g
      ((k : ℝ) • ((1 / (I.n : ℝ)) • toPlane (I.periods o))) =
        (k : ℝ) • networkFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (I.periods o)) from
          map_smul _ _ _, networkFrame_periods]
  rfl

theorem retainedRegion_add_period_iff (I : Run P p S) (w : WorldKey) (x : Plane) (k : ℤ) :
    x + toPlane (k • I.periods (Gauges.orientation w)) ∈ Gauges.retainedRegion I w ↔
      x ∈ Gauges.retainedRegion I w := by
  have hr := meshPoint_snd_add_period I w x (Gauges.orientation w) k
  rw [Pi.single_eq_of_ne (transverse_ne _), mul_zero, add_zero] at hr
  unfold Gauges.retainedRegion
  split_ifs <;> first | exact Iff.rfl | simp only [Set.mem_ofPred_eq, hr]

theorem retained_mk_iff (I : Run P p S) (w : WorldKey)
    (x y : ℤ × ℤ) (hxy : grid.Adj x y) :
    (⟨s(x,y), hxy⟩ : Edge) ∈ Gauges.retained I w ↔
      toPlane x ∈ Gauges.retainedRegion I w ∧ toPlane y ∈ Gauges.retainedRegion I w := by
  constructor
  · exact fun h => h x y rfl
  · intro h p q hpq
    rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm

theorem retained_period_invariant (I : Run P p S) (w : WorldKey) (k : ℤ) (e : Edge) :
    Bridge.edgeShift (k • I.periods (Gauges.orientation w)) e ∈ Gauges.retained I w ↔
      e ∈ Gauges.retained I w := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h x y =>
    let z := k • I.periods (Gauges.orientation w)
    have hxy : grid.Adj x y := he
    have hs : grid.Adj (x + z) (y + z) := (Bridge.shiftIso z).map_rel_iff.mpr hxy
    have heq : Bridge.edgeShift z ⟨s(x,y), he⟩ = (⟨s(x+z,y+z), hs⟩ : Edge) := by
      apply Subtype.ext
      rfl
    rw [heq, retained_mk_iff]
    change _ ↔ (⟨s(x,y), hxy⟩ : Edge) ∈ Gauges.retained I w
    rw [retained_mk_iff, R418.toPlane_add, R418.toPlane_add,
      retainedRegion_add_period_iff, retainedRegion_add_period_iff]

theorem meshPoint_snd_sub (I : Run P p S) (w : WorldKey) (x y : Plane) :
    (Gauges.meshPoint I w x).2 - (Gauges.meshPoint I w y).2 =
      networkFrame I.plan.g ((1 / (I.n : ℝ)) • (x - y))
        (Gauges.transverse (Gauges.orientation w)) := by
  rw [meshPoint_snd, meshPoint_snd]
  have ha : (1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)) -
      (1 / (I.n : ℝ)) • (y - toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • (x - y) := by module
  have he := congrArg (networkFrame I.plan.g) ha
  rw [map_sub] at he
  exact congrArg (fun f : Fin 2 → ℝ => f (Gauges.transverse (Gauges.orientation w))) he

theorem meshPoint_snd_tracking (I : Run P p S) (w : WorldKey)
    (R : ParametrizedWalk) (z : ℤ × ℤ) (o : Fin 2) (ρ : ℝ)
    (hR : ∀ u, ‖I.plan.g.frame ((1 / (I.n : ℝ)) •
      (walkPoint R u - toPlane z) - R.1.2 u • direction I o)‖ ≤ ρ) (u : ℝ) :
    |(Gauges.meshPoint I w (walkPoint R u)).2 - (Gauges.meshPoint I w (toPlane z)).2 -
      R.1.2 u * (Pi.single o (1 : ℝ) : Fin 2 → ℝ)
        (Gauges.transverse (Gauges.orientation w))| ≤ 2 * ρ := by
  have hn := (norm_le_pi_norm
    (networkFrame I.plan.g ((1 / (I.n : ℝ)) • (walkPoint R u - toPlane z) -
      R.1.2 u • direction I o)) (Gauges.transverse (Gauges.orientation w))).trans
        ((norm_networkFrame_le_two I.plan.g _).trans
          (mul_le_mul_of_nonneg_left (hR u) (by norm_num)))
  simpa only [meshPoint_snd_sub, map_sub, map_smul, networkFrame_direction,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using hn

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
