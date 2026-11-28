/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShiftAux

/-!
# A Borel covariant selection of finite geodesics

Helpers for `exists_measurable_armEnds` (Part IV, Section 2.1, "Borel by the eventual prefix tests").

The `k`-th vertex of the geodesic from `y` to `v` is selected by iterating a first-step rule that
uses only passage times and edge weights (the first of the four neighbours `w` of `y` with
`ω_{yw} + T(w, v) = T(y, v)`). The selection

* is Borel in `ω` (`armEndsAux_measurable_vert`),
* is exactly covariant for the lattice shift (`armEndsAux_vert_latticeShift`),
* is the vertex sequence of the geodesic on the metric event (`armEndsAux_vert_eq_getVert`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- The neighbour `w` of `y` is a first step of a geodesic from `y` to `v`: it is adjacent to `y`
and `ω_{yw} + T(w, v) = T(y, v)`. -/
def armEndsAuxOK (ω : Config) (y v w : ℤ × ℤ) : Prop :=
  ∃ h : grid.Adj y w, ω ⟨s(y, w), h⟩ + passageTime ω w v = passageTime ω y v

open scoped Classical in
/-- The first step of the geodesic from `y` to `v`: the first of the four neighbours of `y` that
passes `armEndsAuxOK`, and `y` itself when `y = v` or no neighbour passes. -/
noncomputable def armEndsAuxStep (ω : Config) (v y : ℤ × ℤ) : ℤ × ℤ :=
  if y = v then y
  else if armEndsAuxOK ω y v (y + (1, 0)) then y + (1, 0)
  else if armEndsAuxOK ω y v (y + (-1, 0)) then y + (-1, 0)
  else if armEndsAuxOK ω y v (y + (0, 1)) then y + (0, 1)
  else if armEndsAuxOK ω y v (y + (0, -1)) then y + (0, -1)
  else y

/-- The `k`-th vertex of the selected geodesic from `y` to `v`: `k` iterates of the first-step rule. -/
noncomputable def armEndsAuxVert (ω : Config) (v y : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  (armEndsAuxStep ω v)^[k] y

/-! ### Measurability -/

theorem armEndsAux_measurableSet_ok (y v w : ℤ × ℤ) :
    MeasurableSet {ω : Config | armEndsAuxOK ω y v w} := by
  by_cases h : grid.Adj y w
  · have e : {ω : Config | armEndsAuxOK ω y v w} =
        {ω : Config | ((ω ⟨s(y, w), h⟩ : ℝ≥0) : ℝ) + (passageTime ω w v : ℝ) =
          (passageTime ω y v : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, armEndsAuxOK, h, exists_true_left]
      exact_mod_cast Iff.rfl
    rw [e]
    exact measurableSet_eq_fun
      (((measurable_pi_apply (⟨s(y, w), h⟩ : Edge)).coe_nnreal_real).add
        (Shape.measurable_passageTime_real w v))
      (Shape.measurable_passageTime_real y v)
  · have e : {ω : Config | armEndsAuxOK ω y v w} = ∅ := by
      ext ω
      simp [armEndsAuxOK, h]
    rw [e]
    exact MeasurableSet.empty

theorem armEndsAux_measurable_step (v y : ℤ × ℤ) :
    Measurable fun ω : Config => armEndsAuxStep ω v y := by
  classical
  by_cases hyv : y = v
  · have e : (fun ω : Config => armEndsAuxStep ω v y) = fun _ => y := by
      funext ω
      simp [armEndsAuxStep, hyv]
    rw [e]
    exact measurable_const
  · have e : (fun ω : Config => armEndsAuxStep ω v y) = fun ω =>
        if armEndsAuxOK ω y v (y + (1, 0)) then y + (1, 0)
        else if armEndsAuxOK ω y v (y + (-1, 0)) then y + (-1, 0)
        else if armEndsAuxOK ω y v (y + (0, 1)) then y + (0, 1)
        else if armEndsAuxOK ω y v (y + (0, -1)) then y + (0, -1)
        else y := by
      funext ω
      simp only [armEndsAuxStep, hyv, ite_false]
    rw [e]
    refine Measurable.ite (armEndsAux_measurableSet_ok _ _ _) measurable_const ?_
    refine Measurable.ite (armEndsAux_measurableSet_ok _ _ _) measurable_const ?_
    refine Measurable.ite (armEndsAux_measurableSet_ok _ _ _) measurable_const ?_
    exact Measurable.ite (armEndsAux_measurableSet_ok _ _ _) measurable_const measurable_const

/-- A function of `(ω, v)` that is Borel in `ω` for every vertex `v` stays Borel when `v` is
replaced by a Borel vertex-valued function of `ω`. -/
theorem armEndsAux_measurable_comp {β : Type*} [MeasurableSpace β] {F : Config → ℤ × ℤ → β}
    (hF : ∀ v, Measurable fun ω => F ω v) {a : Config → ℤ × ℤ} (ha : Measurable a) :
    Measurable fun ω => F ω (a ω) :=
  (measurable_from_prod_countable_left (f := fun p : Config × (ℤ × ℤ) => F p.1 p.2) hF).comp
    (measurable_id.prodMk ha)

theorem armEndsAux_measurable_vert_fixed (v y : ℤ × ℤ) (k : ℕ) :
    Measurable fun ω : Config => armEndsAuxVert ω v y k := by
  induction k with
  | zero =>
    have e : (fun ω : Config => armEndsAuxVert ω v y 0) = fun _ => y := by
      funext ω
      simp [armEndsAuxVert]
    rw [e]
    exact measurable_const
  | succ k ih =>
    have e : (fun ω : Config => armEndsAuxVert ω v y (k + 1)) =
        fun ω => armEndsAuxStep ω v (armEndsAuxVert ω v y k) := by
      funext ω
      simp only [armEndsAuxVert, Function.iterate_succ_apply']
    rw [e]
    exact armEndsAux_measurable_comp (F := fun ω u => armEndsAuxStep ω v u)
      (fun u => armEndsAux_measurable_step v u) ih

/-- The selected geodesic vertex toward a Borel endpoint is Borel. -/
theorem armEndsAux_measurable_vert {a : Config → ℤ × ℤ} (ha : Measurable a) (y : ℤ × ℤ) (k : ℕ) :
    Measurable fun ω : Config => armEndsAuxVert ω (a ω) y k :=
  armEndsAux_measurable_comp (F := fun ω v => armEndsAuxVert ω v y k)
    (fun v => armEndsAux_measurable_vert_fixed v y k) ha

/-- The passage time to a Borel endpoint is Borel. -/
theorem armEndsAux_measurable_passageTime {a : Config → ℤ × ℤ} (ha : Measurable a)
    (x : ℤ × ℤ) :
    Measurable fun ω : Config => (passageTime ω x (a ω) : ℝ) :=
  armEndsAux_measurable_comp (F := fun ω v => (passageTime ω x v : ℝ))
    (fun v => Shape.measurable_passageTime_real x v) ha

/-! ### Covariance -/

theorem armEndsAux_latticeShift_apply (z : ℤ × ℤ) (ω : Config) {y w : ℤ × ℤ}
    (h : grid.Adj y w) (h' : grid.Adj (y + z) (w + z)) :
    latticeShift z ω ⟨s(y, w), h⟩ = ω ⟨s(y + z, w + z), h'⟩ := by
  rw [lineShift_latticeShift_eq_comp]
  exact congrArg ω (Subtype.ext rfl)

theorem armEndsAux_ok_latticeShift (z : ℤ × ℤ) (ω : Config) (y v w : ℤ × ℤ) :
    armEndsAuxOK (latticeShift z ω) y v w ↔ armEndsAuxOK ω (y + z) (v + z) (w + z) := by
  constructor
  · rintro ⟨h, he⟩
    have h' : grid.Adj (y + z) (w + z) := (lineShift_adj_iff z y w).2 h
    refine ⟨h', ?_⟩
    rw [armEndsAux_latticeShift_apply z ω h h', passageTime_latticeShift,
      passageTime_latticeShift] at he
    exact he
  · rintro ⟨h', he⟩
    have h : grid.Adj y w := (lineShift_adj_iff z y w).1 h'
    refine ⟨h, ?_⟩
    rw [armEndsAux_latticeShift_apply z ω h h', passageTime_latticeShift,
      passageTime_latticeShift]
    exact he

theorem armEndsAux_step_latticeShift (z : ℤ × ℤ) (ω : Config) (v y : ℤ × ℤ) :
    armEndsAuxStep (latticeShift z ω) v y = armEndsAuxStep ω (v + z) (y + z) - z := by
  classical
  have e1 : y + (1, 0) + z = y + z + (1, 0) := add_right_comm _ _ _
  have e2 : y + (-1, 0) + z = y + z + (-1, 0) := add_right_comm _ _ _
  have e3 : y + (0, 1) + z = y + z + (0, 1) := add_right_comm _ _ _
  have e4 : y + (0, -1) + z = y + z + (0, -1) := add_right_comm _ _ _
  simp only [armEndsAuxStep, armEndsAux_ok_latticeShift, e1, e2, e3, e4, add_left_inj]
  split_ifs <;> abel

theorem armEndsAux_vert_latticeShift (z : ℤ × ℤ) (ω : Config) (v y : ℤ × ℤ) (k : ℕ) :
    armEndsAuxVert (latticeShift z ω) v y k = armEndsAuxVert ω (v + z) (y + z) k - z := by
  induction k with
  | zero => simp [armEndsAuxVert]
  | succ k ih =>
    simp only [armEndsAuxVert, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, armEndsAux_step_latticeShift, sub_add_cancel]

/-! ### The selection is the geodesic on the metric event -/

theorem armEndsAux_geodesic_tail {ω : Config} (hω : IsMetricConfig ω) {y w v : ℤ × ℤ}
    (h : grid.Adj y w) (P : grid.Walk w v) (hP : IsGeodesic ω (SimpleGraph.Walk.cons h P)) :
    IsGeodesic ω P ∧ ω ⟨s(y, w), h⟩ + passageTime ω w v = passageTime ω y v := by
  unfold IsGeodesic at hP ⊢
  rw [Glue.walkCost_cons] at hP
  obtain ⟨Q, hQ, -⟩ := hω.2.2 w v
  have hle : passageTime ω y v ≤ ω ⟨s(y, w), h⟩ + passageTime ω w v := by
    calc passageTime ω y v ≤ walkCost ω (SimpleGraph.Walk.cons h Q) := Glue.passageTime_le ω _
      _ = ω ⟨s(y, w), h⟩ + passageTime ω w v := by
        rw [Glue.walkCost_cons]
        unfold IsGeodesic at hQ
        rw [hQ]
  have h1 : passageTime ω w v ≤ walkCost ω P := Glue.passageTime_le ω P
  have h2 : walkCost ω P ≤ passageTime ω w v := by
    rw [← hP] at hle
    exact le_of_add_le_add_left hle
  have h3 : walkCost ω P = passageTime ω w v := le_antisymm h2 h1
  refine ⟨h3, ?_⟩
  rw [← h3]
  exact hP

theorem armEndsAux_ok_walk {ω : Config} (hω : IsMetricConfig ω) {y v a : ℤ × ℤ}
    (ha : armEndsAuxOK ω y v a) :
    ∃ (h : grid.Adj y a) (Q : grid.Walk a v), IsGeodesic ω (SimpleGraph.Walk.cons h Q) := by
  obtain ⟨h, he⟩ := ha
  obtain ⟨Q, hQ, -⟩ := hω.2.2 a v
  refine ⟨h, Q, ?_⟩
  unfold IsGeodesic at hQ ⊢
  rw [Glue.walkCost_cons, hQ]
  exact he

theorem armEndsAux_ok_unique {ω : Config} (hω : IsMetricConfig ω) {y v a b : ℤ × ℤ}
    (ha : armEndsAuxOK ω y v a) (hb : armEndsAuxOK ω y v b) : a = b := by
  obtain ⟨h1, Q1, g1⟩ := armEndsAux_ok_walk hω ha
  obtain ⟨h2, Q2, g2⟩ := armEndsAux_ok_walk hω hb
  obtain ⟨p, -, huniq⟩ := hω.2.2 y v
  have e : SimpleGraph.Walk.cons h1 Q1 = SimpleGraph.Walk.cons h2 Q2 :=
    (huniq _ g1).trans (huniq _ g2).symm
  have := congrArg (fun P : grid.Walk y v => P.getVert 1) e
  simpa using this

theorem armEndsAux_adj_cases {y w : ℤ × ℤ} (h : grid.Adj y w) :
    w = y + (1, 0) ∨ w = y + (-1, 0) ∨ w = y + (0, 1) ∨ w = y + (0, -1) := by
  obtain ⟨a, b⟩ := y
  obtain ⟨c, d⟩ := w
  simp only [grid, SimpleGraph.fromRel_adj, Prod.mk_add_mk, Prod.mk.injEq, ne_eq] at h ⊢
  omega

theorem armEndsAux_step_eq {ω : Config} (hω : IsMetricConfig ω) {y v w : ℤ × ℤ} (hyv : y ≠ v)
    (hw : armEndsAuxOK ω y v w) : armEndsAuxStep ω v y = w := by
  classical
  have hadj : grid.Adj y w := hw.1
  have hw' : armEndsAuxOK ω y v w := hw
  have hcases := armEndsAux_adj_cases hadj
  unfold armEndsAuxStep
  split_ifs with h0 h1 h2 h3 h4
  · exact absurd h0 hyv
  · exact armEndsAux_ok_unique hω h1 hw'
  · exact armEndsAux_ok_unique hω h2 hw'
  · exact armEndsAux_ok_unique hω h3 hw'
  · exact armEndsAux_ok_unique hω h4 hw'
  · exfalso
    rcases hcases with rfl | rfl | rfl | rfl
    · exact h1 hw'
    · exact h2 hw'
    · exact h3 hw'
    · exact h4 hw'

/-- On the metric event, the selected vertices from `y` to `v` are the vertices of every geodesic
walk from `y` to `v` (and `v` after its end). -/
theorem armEndsAux_vert_eq_getVert {ω : Config} (hω : IsMetricConfig ω) {y v : ℤ × ℤ}
    (P : grid.Walk y v) (hP : IsGeodesic ω P) (k : ℕ) :
    armEndsAuxVert ω v y k = P.getVert k := by
  induction P generalizing k with
  | @nil u =>
    have hfix : armEndsAuxStep ω u u = u := by simp [armEndsAuxStep]
    exact Function.iterate_fixed hfix k
  | @cons y w v h P' ih =>
    obtain ⟨hg', hok⟩ := armEndsAux_geodesic_tail hω h P' hP
    have hyv : y ≠ v := by
      rintro rfl
      have hpos := hω.1 ⟨s(y, w), h⟩
      rw [Shape.passageTime_self] at hok
      exact hpos.ne' (add_eq_zero.1 hok).1
    have hstep : armEndsAuxStep ω v y = w := armEndsAux_step_eq hω hyv ⟨h, hok⟩
    cases k with
    | zero => simp [armEndsAuxVert]
    | succ k =>
      rw [armEndsAuxVert, Function.iterate_succ_apply, hstep]
      exact (ih hg' k).trans (SimpleGraph.Walk.getVert_cons_succ P' h).symm

end AhlbergHoffman.A2.EndBoundary
