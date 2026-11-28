/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.Infra.RayGlue

/-!
# The existence proposition: the hitting construction

For a linear `ρ` and `t ∈ ℝ` let `H_t = {z : t ≤ ρ(z)}` and
`h_t(x) = T(x, H_t)` (`hitE`, `hit`). Pathwise:

* `hitE_le_passageTime`, `hitE_le_add`: `h_t(x) ≤ T(x, z)` for `z ∈ H_t`, and
  `h_t(x) ≤ T(x, y) + h_t(y)`;
* `hitE_eq_min`: off `H_t`, `h_t(x)` is the minimum over the four neighbours `y` of
  `t(x, y) + h_t(y)` (first-step analysis; no minimizing path is needed);
* `arrowCode`: the index of the first neighbour attaining this minimum, `4` on `H_t`; it is
  calibrated: `h_t(x) = t(x, y) + h_t(y)` for the marked neighbour (`hitE_eq_stepVal_arrowCode`);
* covariance under lattice shifts (`hitE_envAct`, `arrowCode_envAct`) and joint measurability in
  `(t, ω)`.

The marked arrows need not be compatible with any particular choice of minimizers: calibration of
each arrow is all that is used later.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.Exist

/-! ### Neighbours -/

theorem grid_adj_add_unitVec (x : ℤ × ℤ) (k : Fin 4) : grid.Adj x (x + Planar.unitVec k) := by
  obtain ⟨x1, x2⟩ := x
  fin_cases k <;>
    simp [grid, SimpleGraph.fromRel_adj, Planar.unitVec, Prod.ext_iff]

/-- The edge from `x` to its neighbour in direction `k`. -/
def nbrEdge (x : ℤ × ℤ) (k : Fin 4) : Edge := ⟨s(x, x + Planar.unitVec k), grid_adj_add_unitVec x k⟩

theorem exists_unitVec_of_adj {x y : ℤ × ℤ} (h : grid.Adj x y) :
    ∃ k : Fin 4, y = x + Planar.unitVec k := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, Prod.mk_add_mk] at h
  rcases h with ⟨-, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
  · exact ⟨0, by simp [Planar.unitVec, h1, h2]⟩
  · exact ⟨1, by simp [Planar.unitVec, h1, h2]⟩
  · exact ⟨2, by simp [Planar.unitVec, h1, h2]⟩
  · exact ⟨3, by simp [Planar.unitVec, h1, h2]⟩

theorem nonempty_walk (x y : ℤ × ℤ) : Nonempty (grid.Walk x y) := by
  have h := Planar.squareLattice_connected.preconnected x y
  rw [← Glue.grid_eq_squareLattice] at h
  exact h

theorem passageTime_self (ω : Config) (x : ℤ × ℤ) : passageTime ω x x = 0 :=
  le_antisymm ((Glue.passageTime_le ω SimpleGraph.Walk.nil).trans (by simp [walkCost])) bot_le

theorem passageTime_le_nbrEdge (ω : Config) (x : ℤ × ℤ) (k : Fin 4) :
    passageTime ω x (x + Planar.unitVec k) ≤ ω (nbrEdge x k) := by
  refine (Glue.passageTime_le ω (SimpleGraph.Walk.cons (grid_adj_add_unitVec x k)
    SimpleGraph.Walk.nil)).trans ?_
  rw [Glue.walkCost_cons]
  simp [walkCost, nbrEdge]

theorem coe_passageTime (ω : Config) (x y : ℤ × ℤ) :
    (passageTime ω x y : ℝ≥0∞) = ⨅ p : grid.Walk x y, (walkCost ω p : ℝ≥0∞) := by
  have := nonempty_walk x y
  exact ENNReal.coe_iInf _

/-! ### The passage time to a half-plane -/

variable (ρ : Plane →L[ℝ] ℝ)

/-- `h_t(x) = T(x, H_t)` with `H_t = {z : t ≤ ρ(z)}`, in `ℝ≥0∞`. -/
noncomputable def hitE (t : ℝ) (ω : Config) (x : ℤ × ℤ) : ℝ≥0∞ :=
  ⨅ z : ℤ × ℤ, if t ≤ ρ (toPlane z) then (passageTime ω x z : ℝ≥0∞) else ⊤

/-- `h_t(x) = T(x, H_t)` as a real number. -/
noncomputable def hit (t : ℝ) (ω : Config) (x : ℤ × ℤ) : ℝ := (hitE ρ t ω x).toReal

variable {ρ}

theorem hitE_le_passageTime {t : ℝ} (ω : Config) (x : ℤ × ℤ) {z : ℤ × ℤ}
    (hz : t ≤ ρ (toPlane z)) : hitE ρ t ω x ≤ passageTime ω x z :=
  iInf_le_of_le z (by simp [hz])

theorem hitE_ne_top {t : ℝ} (hne : ∃ z : ℤ × ℤ, t ≤ ρ (toPlane z)) (ω : Config) (x : ℤ × ℤ) :
    hitE ρ t ω x ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hne
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hitE_le_passageTime ω x hz)

theorem hitE_le_add (t : ℝ) (ω : Config) (x y : ℤ × ℤ) :
    hitE ρ t ω x ≤ passageTime ω x y + hitE ρ t ω y := by
  rw [show hitE ρ t ω y = ⨅ z : ℤ × ℤ, if t ≤ ρ (toPlane z) then (passageTime ω y z : ℝ≥0∞)
    else ⊤ from rfl, ENNReal.add_iInf]
  refine le_iInf fun z => ?_
  split_ifs with hz
  · refine (hitE_le_passageTime ω x hz).trans ?_
    exact_mod_cast Shape.passageTime_triangle ω x y z
  · simp

theorem hitE_eq_zero {t : ℝ} (ω : Config) {x : ℤ × ℤ} (hx : t ≤ ρ (toPlane x)) :
    hitE ρ t ω x = 0 :=
  le_antisymm ((hitE_le_passageTime ω x hx).trans (by simp [passageTime_self])) bot_le

/-- The four candidate values of the first-step analysis. -/
noncomputable def stepVal (t : ℝ) (ω : Config) (x : ℤ × ℤ) (k : Fin 4) : ℝ≥0∞ :=
  ω (nbrEdge x k) + hitE ρ t ω (x + Planar.unitVec k)

theorem hitE_le_stepVal (t : ℝ) (ω : Config) (x : ℤ × ℤ) (k : Fin 4) :
    hitE ρ t ω x ≤ stepVal (ρ := ρ) t ω x k :=
  (hitE_le_add t ω x _).trans (add_le_add (ENNReal.coe_le_coe.2 (passageTime_le_nbrEdge ω x k)) le_rfl)

/-- First-step analysis: off `H_t`, `h_t(x)` is the minimum of the four candidate values. -/
theorem hitE_eq_min {t : ℝ} (ω : Config) {x : ℤ × ℤ} (hx : ¬ t ≤ ρ (toPlane x)) :
    hitE ρ t ω x = min (min (min (stepVal (ρ := ρ) t ω x 0) (stepVal (ρ := ρ) t ω x 1))
      (stepVal (ρ := ρ) t ω x 2)) (stepVal (ρ := ρ) t ω x 3) := by
  set m := min (min (min (stepVal (ρ := ρ) t ω x 0) (stepVal (ρ := ρ) t ω x 1))
      (stepVal (ρ := ρ) t ω x 2)) (stepVal (ρ := ρ) t ω x 3) with hm
  have hmk : ∀ k, m ≤ stepVal (ρ := ρ) t ω x k := by
    intro k
    fin_cases k
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  refine le_antisymm (le_min (le_min (le_min (hitE_le_stepVal t ω x 0) (hitE_le_stepVal t ω x 1))
    (hitE_le_stepVal t ω x 2)) (hitE_le_stepVal t ω x 3)) ?_
  refine le_iInf fun z => ?_
  split_ifs with hz
  · rw [coe_passageTime]
    refine le_iInf fun p => ?_
    cases p with
    | nil => exact absurd hz hx
    | cons h p' =>
      rename_i y
      obtain ⟨k, rfl⟩ := exists_unitVec_of_adj h
      rw [Glue.walkCost_cons, ENNReal.coe_add]
      refine (hmk k).trans (add_le_add (le_of_eq rfl) ?_)
      exact (hitE_le_passageTime ω _ hz).trans (by exact_mod_cast Glue.passageTime_le ω p')
  · exact le_top

/-- The marked arrow: `4` on `H_t`, otherwise the first neighbour attaining the minimum. -/
noncomputable def arrowCode (t : ℝ) (ω : Config) (x : ℤ × ℤ) : ℕ := by
  classical
  exact if t ≤ ρ (toPlane x) then 4
    else if hitE ρ t ω x = stepVal (ρ := ρ) t ω x 0 then 0
    else if hitE ρ t ω x = stepVal (ρ := ρ) t ω x 1 then 1
    else if hitE ρ t ω x = stepVal (ρ := ρ) t ω x 2 then 2 else 3

theorem arrowCode_le (t : ℝ) (ω : Config) (x : ℤ × ℤ) : arrowCode (ρ := ρ) t ω x ≤ 4 := by
  unfold arrowCode
  split_ifs <;> omega

theorem arrowCode_eq_four_iff (t : ℝ) (ω : Config) (x : ℤ × ℤ) :
    arrowCode (ρ := ρ) t ω x = 4 ↔ t ≤ ρ (toPlane x) := by
  unfold arrowCode
  split_ifs with h <;> simp [h]

/-- The marked arrow is calibrated. -/
theorem hitE_eq_stepVal_arrowCode {t : ℝ} (ω : Config) {x : ℤ × ℤ} (hx : ¬ t ≤ ρ (toPlane x)) :
    ∃ k : Fin 4, (arrowCode (ρ := ρ) t ω x : ℕ) = k ∧ hitE ρ t ω x = stepVal (ρ := ρ) t ω x k := by
  have hmin := hitE_eq_min (ρ := ρ) ω hx
  unfold arrowCode
  simp only [hx, ite_false]
  split_ifs with h0 h1 h2
  · exact ⟨0, rfl, h0⟩
  · exact ⟨1, rfl, h1⟩
  · exact ⟨2, rfl, h2⟩
  · refine ⟨3, rfl, ?_⟩
    rw [hmin]
    rw [hmin] at h0 h1 h2
    rcases min_choice (min (min (stepVal (ρ := ρ) t ω x 0) (stepVal (ρ := ρ) t ω x 1))
      (stepVal (ρ := ρ) t ω x 2)) (stepVal (ρ := ρ) t ω x 3) with h | h
    · exfalso
      rw [h] at h0 h1 h2
      rcases min_choice (min (stepVal (ρ := ρ) t ω x 0) (stepVal (ρ := ρ) t ω x 1))
        (stepVal (ρ := ρ) t ω x 2) with h' | h'
      · rw [h'] at h0 h1 h2
        rcases min_choice (stepVal (ρ := ρ) t ω x 0) (stepVal (ρ := ρ) t ω x 1) with h'' | h''
        · exact h0 h''
        · exact h1 h''
      · exact h2 h'
    · exact h

/-! ### Covariance -/

theorem hitE_envAct (t : ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) :
    hitE ρ t (envAct z ω) x = hitE ρ (t + ρ (toPlane z)) ω (x + z) := by
  rw [hitE, hitE]
  conv_rhs => rw [← (Equiv.addRight z).iInf_comp]
  refine iInf_congr fun w => ?_
  simp only [Equiv.coe_addRight, toPlane_add, map_add, add_le_add_iff_right, passageTime_envAct]

theorem nbrEdge_envAct (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (k : Fin 4) :
    envAct z ω (nbrEdge x k) = ω (nbrEdge (x + z) k) := by
  rw [envAct, Shape.shift_apply_apply]
  congr 1
  apply Subtype.ext
  rw [Bridge.coe_edgeShift]
  simp [nbrEdge, add_right_comm]

theorem stepVal_envAct (t : ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (k : Fin 4) :
    stepVal (ρ := ρ) t (envAct z ω) x k = stepVal (ρ := ρ) (t + ρ (toPlane z)) ω (x + z) k := by
  rw [stepVal, stepVal, nbrEdge_envAct, hitE_envAct, add_right_comm]

theorem arrowCode_envAct (t : ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) :
    arrowCode (ρ := ρ) t (envAct z ω) x = arrowCode (ρ := ρ) (t + ρ (toPlane z)) ω (x + z) := by
  have h : t ≤ ρ (toPlane x) ↔ t + ρ (toPlane z) ≤ ρ (toPlane (x + z)) := by
    rw [toPlane_add, map_add, add_le_add_iff_right]
  unfold arrowCode
  simp only [hitE_envAct, stepVal_envAct, h]

/-! ### Measurability -/

theorem measurable_hitE (x : ℤ × ℤ) :
    Measurable fun p : ℝ × Config => hitE ρ p.1 p.2 x := by
  refine Measurable.iInf fun z => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le measurable_fst measurable_const
  · exact (Shape.measurable_passageTime x z).comp measurable_snd |>.coe_nnreal_ennreal

theorem measurable_hit (x : ℤ × ℤ) : Measurable fun p : ℝ × Config => hit ρ p.1 p.2 x :=
  (measurable_hitE x).ennreal_toReal

theorem measurable_stepVal (x : ℤ × ℤ) (k : Fin 4) :
    Measurable fun p : ℝ × Config => stepVal (ρ := ρ) p.1 p.2 x k :=
  ((measurable_pi_apply (nbrEdge x k)).comp measurable_snd).coe_nnreal_ennreal.add
    (measurable_hitE _)

theorem measurable_arrowCode (x : ℤ × ℤ) :
    Measurable fun p : ℝ × Config => arrowCode (ρ := ρ) p.1 p.2 x := by
  classical
  unfold arrowCode
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun (measurable_hitE x) (measurable_stepVal x 0))
    measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun (measurable_hitE x) (measurable_stepVal x 1))
    measurable_const ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_hitE x) (measurable_stepVal x 2))
    measurable_const measurable_const

end AhlbergHoffman.R418.Exist
