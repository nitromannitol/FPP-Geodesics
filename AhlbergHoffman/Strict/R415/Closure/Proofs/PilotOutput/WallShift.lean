/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Output.Selection
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.WorldKeys
import Mathlib.Tactic

/-! # Walls, centers and environments under the slot shift

Let `z₀ = k • period o`. On every input, the slot shift `Output.slotShift I o k` maps the wall
`J` of a world `w` of direction `o` to the wall `J + k` of the shifted world `w'` (`w' = w` for
the global primary world, the translated start for a transition world), translated back by `z₀`
with the same clock: its phase is read at the translated site, its environment is the shifted
environment of `w'` (the retained regions only see the transverse mesh coordinate), its seeds
are those of the shifted copy, so the road rule receives exactly the same input. The world
coordinates of `w'` at `x + z₀` are those of `w` at `x`, moved by `((1 - s²) c, s c)`, where
`c = k` for the primary world and `c = 0` for a transition world.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The frame of the periods -/

theorem toPlane_period (I : Run P p S) (o : Fin 2) :
    toPlane (I.periods o) = (I.n : ℝ) •
      (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) := by
  fin_cases o
  · exact Classical.choose_spec I.roads.2.1.period_lattice
  · exact Classical.choose_spec I.roads.2.2.period_lattice

theorem abFrame_period (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (I.periods o)) = Pi.single o 1 := by
  have hd : abFrame I.plan.g
      (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) = Pi.single o 1 := by
    fin_cases o
    · exact abFrame_directionA I.plan.g
    · exact abFrame_directionB I.plan.g
  have hn : (I.n : ℝ) ≠ 0 := by exact_mod_cast I.n.ne_zero
  rw [toPlane_period, smul_smul, one_div_mul_cancel hn, one_smul, hd]

theorem abFrame_zsmul_period (I : Run P p S) (o : Fin 2) (c : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (c • I.periods o)) = (c : ℝ) • Pi.single o 1 := by
  rw [R418.toPlane_zsmul, smul_comm, map_smul, abFrame_period]

theorem transverse_ne (o : Fin 2) : Gauges.transverse o ≠ o := by
  fin_cases o <;> decide

/-! ### Mesh points and world coordinates of a translated point -/

section Coordinates

variable (I : Run P p S) (o : Fin 2) (k c : ℤ) {w w' : WorldKey}
  (ho : Gauges.orientation w = o) (ho' : Gauges.orientation w' = o)
  (horigin : Gauges.origin w' = Gauges.origin w + (k - c) • I.periods o)
include ho ho' horigin

theorem meshPoint_shift (x : Plane) :
    Gauges.meshPoint I w' (x + toPlane (k • I.periods o)) =
      Gauges.meshPoint I w x + ((c : ℝ), 0) := by
  have hx : (1 / (I.n : ℝ)) • (x + toPlane (k • I.periods o) - toPlane (Gauges.origin w')) =
      (1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)) +
        (1 / (I.n : ℝ)) • toPlane (c • I.periods o) := by
    rw [horigin, R418.toPlane_add, R418.toPlane_zsmul, R418.toPlane_zsmul, R418.toPlane_zsmul,
      ← smul_add]
    congr 1
    rw [Int.cast_sub]
    module
  unfold Gauges.meshPoint
  simp only [hx, map_add, abFrame_zsmul_period, ho, ho']
  refine Prod.ext ?_ ?_
  · simp
  · simp [transverse_ne o]

theorem coordinates_shift (x : Plane) :
    Links.coordinates I w' (x + toPlane (k • I.periods o)) =
      Links.coordinates I w x + ((1 - (I.plan.g.s : ℝ)^2) * c, (I.plan.g.s : ℝ) * c) := by
  rw [Links.coordinates_eq_meshPoint, Links.coordinates_eq_meshPoint,
    meshPoint_shift I o k c ho ho' horigin]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.mk_add_mk]
    ring
  · simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
    ring

theorem columnCoordinate_shift (J : ℤ) :
    Links.columnCoordinate I w' (J + k) = Links.columnCoordinate I w J + c := by
  unfold Links.columnCoordinate Gauges.originColumn
  rw [horigin, ho, ho', R418.toPlane_add, smul_add, map_add, abFrame_zsmul_period]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  push_cast
  ring

theorem retainedRegion_shift (hkind : w'.1 = w.1) (x : Plane) :
    x + toPlane (k • I.periods o) ∈ Gauges.retainedRegion I w' ↔
      x ∈ Gauges.retainedRegion I w := by
  have hm := meshPoint_shift I o k c ho ho' horigin x
  have h2 : (Gauges.meshPoint I w' (x + toPlane (k • I.periods o))).2 =
      (Gauges.meshPoint I w x).2 := by
    rw [hm]
    simp
  unfold Gauges.retainedRegion
  rw [hkind]
  split_ifs <;> simp only [mem_ofPred_eq, h2, mem_univ]

end Coordinates

/-! ### World-level shift identities -/

section WorldShift

variable (I : Run P p S) (o : Fin 2) (k : ℤ)

/-- The world key action of the slot shift. -/
abbrev keyShift (w : WorldKey) : WorldKey :=
  Recipes.Output.transitionKeyShift.act (k • I.periods o) w

theorem phases_slotShift (w : WorldKey) (ω : I.Ω) (x : ℤ × ℤ) :
    World.phases w (Recipes.Output.slotShift I o k ω) x =
      World.phases (keyShift I o k w) ω (x + k • I.periods o) := rfl

theorem seeds_slotShift (r : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) :
    World.seeds r (Recipes.Output.slotShift I o k ω) =
      Roads.privateShift I.U (k • I.periods o)
        (World.seeds (Recipes.Output.copyShift Recipes.Output.transitionKeyShift
          (k • I.periods o) r) ω) := rfl

theorem environment_slotShift (T T' : Set Edge) (w : WorldKey) (ω : I.Ω)
    (hT : ∀ e, Bridge.edgeShift (k • I.periods o) e ∈ T' ↔ e ∈ T) :
    World.environment T w (Recipes.Output.slotShift I o k ω) =
      Shape.shift (k • I.periods o) (World.environment T' (keyShift I o k w) ω) := by
  funext e
  rw [Shape.shift_apply_apply]
  simp only [World.environment, World.environmentCoordinate]
  by_cases he : e ∈ T
  · have he' := (hT e).mpr he
    rw [ite_eq_left he, ite_eq_left he']
    rfl
  · have he' : Bridge.edgeShift (k • I.periods o) e ∉ T' := fun h => he ((hT e).mp h)
    rw [ite_eq_right he, ite_eq_right he']
    rfl

theorem inputShift_inputShift (z z' : ℤ × ℤ) (q : Config × (I.U.Index → I.U.Sample)) :
    Roads.inputShift I.U z (Roads.inputShift I.U z' q) = Roads.inputShift I.U (z' + z) q := by
  unfold Roads.inputShift Roads.privateShift
  refine Prod.ext (Shape.shift_shift z' z q.1) ?_
  funext i
  simp only [Function.comp_apply, I.U.shift_add]

theorem road_slotShift {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P n frame v radius I.U) (T T' : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (ω : I.Ω)
    (hT : ∀ e, Bridge.edgeShift (k • I.periods o) e ∈ T' ↔ e ∈ T) :
    World.road R T w r z (Recipes.Output.slotShift I o k ω) =
      P1.translateRoad (World.road R T' (keyShift I o k w)
        (Recipes.Output.copyShift Recipes.Output.transitionKeyShift (k • I.periods o) r)
        (z + k • I.periods o) ω) (-(k • I.periods o)) := by
  unfold World.road World.input
  rw [environment_slotShift I o k T T' w ω hT, seeds_slotShift, P1.translateRoad_add,
    add_neg_cancel_right]
  congr 2
  change Roads.inputShift I.U z (Roads.inputShift I.U (k • I.periods o)
    (World.environment T' (keyShift I o k w) ω,
      World.seeds (Recipes.Output.copyShift Recipes.Output.transitionKeyShift
        (k • I.periods o) r) ω)) = _
  rw [inputShift_inputShift, add_comm]

/-! ### Road copies under the slot shift -/

/-- The copy action of the slot shift. -/
abbrev copyShift (r : RoadCopy I.periods I.plan.phaseSize) : RoadCopy I.periods I.plan.phaseSize :=
  Recipes.Output.copyShift Recipes.Output.transitionKeyShift (k • I.periods o) r

theorem copyOrientation_copyShift (r : RoadCopy I.periods I.plan.phaseSize) :
    Gauges.copyOrientation I (copyShift I o k r) = Gauges.copyOrientation I r := by
  rcases r with ⟨a, q | q⟩ <;> rfl

theorem inputWorld_self (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (hw : r.1.1 = w) : Gauges.inputWorld I w r = w := by
  unfold Gauges.inputWorld
  rw [hw, ite_self]

theorem copyShift_seedCopy (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) :
    Recipes.Output.copyShift Recipes.Output.transitionKeyShift (k • I.periods o)
        (Gauges.seedCopy I r z) =
      Gauges.seedCopy I (copyShift I o k r) (z + k • I.periods o) := by
  rcases r with ⟨⟨w, a, kind⟩, q | q⟩ <;> rfl

/-- **A road copy at the shifted world is its shifted copy, translated back.** -/
theorem road_copy_slotShift (r : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω)
    (hphase : Gauges.phase I r (Recipes.Output.slotShift I o k ω) =
      Gauges.phase I (copyShift I o k r) ω)
    (hnom : Gauges.nominalOrigin I (copyShift I o k r) =
      Gauges.nominalOrigin I r + k • I.periods o)
    (hT : ∀ e, Bridge.edgeShift (k • I.periods o) e ∈ Gauges.retained I (keyShift I o k r.1.1) ↔
      e ∈ Gauges.retained I r.1.1) :
    Gauges.road I r.1.1 r (Recipes.Output.slotShift I o k ω) =
      P1.translateRoad (Gauges.road I (keyShift I o k r.1.1) (copyShift I o k r) ω)
        (-(k • I.periods o)) := by
  have hin := inputWorld_self I r.1.1 r rfl
  have hin' := inputWorld_self I (keyShift I o k r.1.1) (copyShift I o k r) rfl
  have hz : Gauges.nominalOrigin I (copyShift I o k r) +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (copyShift I o k r)))
        (Gauges.phase I (copyShift I o k r) ω) =
      Gauges.nominalOrigin I r +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r))
          (Gauges.phase I (copyShift I o k r) ω) + k • I.periods o := by
    rw [hnom, copyOrientation_copyShift]
    abel
  unfold Gauges.road Gauges.roadAtPhase
  rw [hphase, hin, hin', hz]
  rcases r with ⟨⟨w, a, kind⟩, q | q⟩
  · exact (road_slotShift I o k _ _ _ _ _ _ ω hT).trans (by rw [copyShift_seedCopy]; rfl)
  · exact (road_slotShift I o k _ _ _ _ _ _ ω hT).trans (by rw [copyShift_seedCopy]; rfl)

end WorldShift

/-! ### Walls of a world of direction `o` -/

section Walls

variable (I : Run P p S) (o : Fin 2) (k : ℤ)

theorem normalizedPosition_shift {o' : Fin 2} (hne : o' ≠ o) (x : ℤ × ℤ) (m : ℤ) :
    Gauges.normalizedPosition I o' (x + m • I.periods o' + k • I.periods o) =
      Gauges.normalizedPosition I o' x + k • I.periods o := by
  have hsel (z : ℤ × ℤ) : (if o' = 0 then (Gauges.periodCoordinates I z).1
      else (Gauges.periodCoordinates I z).2) =
      abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane z) o' := by
    unfold Gauges.periodCoordinates
    fin_cases o' <;> simp
  have hy : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (x + m • I.periods o' + k • I.periods o))
      o' = abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane x) o' + m := by
    rw [R418.toPlane_add, R418.toPlane_add, smul_add, smul_add, map_add, map_add,
      abFrame_zsmul_period, abFrame_zsmul_period]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      smul_eq_mul, mul_one, mul_zero, add_zero]
  unfold Gauges.normalizedPosition
  rw [hsel, hsel, hy, Int.floor_add_intCast, add_zsmul]
  abel

theorem out_mk_eq (d x : ℤ × ℤ) :
    ∃ m : ℤ, Quotient.out (QuotientAddGroup.mk x : (ℤ × ℤ) ⧸ AddSubgroup.zmultiples d) =
      x + m • d := by
  obtain ⟨h, H⟩ := QuotientAddGroup.mk_out_eq_add (AddSubgroup.zmultiples d) x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h.2
  exact ⟨m, H.trans (by rw [hm])⟩

theorem copyOrigin_wallCopy_add {w w' : WorldKey} (J : ℤ) (ho : Gauges.orientation w = o)
    (ho' : Gauges.orientation w' = o) :
    Gauges.copyOrigin I (Gauges.wallCopy I w' (J + k)) =
      Gauges.copyOrigin I (Gauges.wallCopy I w J) + k • I.periods o := by
  unfold Gauges.copyOrigin Gauges.wallCopy
  rw [ho, ho']
  fin_cases o
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    obtain ⟨m₁, h₁⟩ := out_mk_eq (I.periods 1) (J • I.periods 0)
    obtain ⟨m₂, h₂⟩ := out_mk_eq (I.periods 1) ((J + k) • I.periods 0)
    rw [h₁, h₂]
    have := normalizedPosition_shift I 0 k (o' := 1) (by decide)
      (J • I.periods 0 + m₁ • I.periods 1) (m₂ - m₁)
    rw [← this]
    congr 1
    rw [add_zsmul, sub_zsmul]
    abel
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    obtain ⟨m₁, h₁⟩ := out_mk_eq (I.periods 0) (J • I.periods 1)
    obtain ⟨m₂, h₂⟩ := out_mk_eq (I.periods 0) ((J + k) • I.periods 1)
    rw [h₁, h₂]
    have := normalizedPosition_shift I 1 k (o' := 0) (by decide)
      (J • I.periods 1 + m₁ • I.periods 0) (m₂ - m₁)
    rw [← this]
    congr 1
    rw [add_zsmul, sub_zsmul]
    abel

variable {w : WorldKey} (ho : Gauges.orientation w = o)
  (ho' : Gauges.orientation (keyShift I o k w) = o)
include ho ho'

theorem copyShift_wallCopy (J : ℤ) :
    copyShift I o k (Gauges.wallCopy I w J) = Gauges.wallCopy I (keyShift I o k w) (J + k) := by
  unfold copyShift Gauges.wallCopy
  rw [ho, ho', add_zsmul, add_zsmul]
  fin_cases o <;> rfl

theorem phase_wallCopy_slotShift (J : ℤ) (ω : I.Ω) :
    Gauges.phase I (Gauges.wallCopy I w J) (Recipes.Output.slotShift I o k ω) =
      Gauges.phase I (Gauges.wallCopy I (keyShift I o k w) (J + k)) ω := by
  unfold Gauges.phase
  rw [ite_eq_left (show (Gauges.wallCopy I w J).1.2.2 = RoadKind.wall from rfl),
    ite_eq_left (show (Gauges.wallCopy I (keyShift I o k w) (J + k)).1.2.2 = RoadKind.wall from rfl)]
  change World.phases w (Recipes.Output.slotShift I o k ω) _ =
    World.phases (keyShift I o k w) ω _
  rw [phases_slotShift, copyOrigin_wallCopy_add I o k J ho ho']

theorem nominalOrigin_wallCopy_add (J : ℤ) :
    Gauges.nominalOrigin I (Gauges.wallCopy I (keyShift I o k w) (J + k)) =
      Gauges.nominalOrigin I (Gauges.wallCopy I w J) + k • I.periods o := by
  unfold Gauges.nominalOrigin
  rw [copyOrigin_wallCopy_add I o k J ho ho']
  change _ + Gauges.offsetVector I (I.periods (Gauges.transverse (Gauges.orientation
      (keyShift I o k w)))) _ = _ + Gauges.offsetVector I (I.periods (Gauges.transverse
      (Gauges.orientation w))) _ + _
  rw [ho, ho']
  abel

theorem displacement_wallCopy_slotShift (J : ℤ) (ω : I.Ω) :
    Gauges.displacement I (Gauges.wallCopy I (keyShift I o k w) (J + k)) ω =
      Gauges.displacement I (Gauges.wallCopy I w J) (Recipes.Output.slotShift I o k ω) +
        k • I.periods o := by
  unfold Gauges.displacement
  rw [nominalOrigin_wallCopy_add I o k ho ho', phase_wallCopy_slotShift I o k ho ho',
    ← copyShift_wallCopy I o k ho ho', copyOrientation_copyShift]
  abel

end Walls

/-! ### Retained sets, walls and centers -/

section Covariance

variable (I : Run P p S) (o : Fin 2) (k c : ℤ) {w : WorldKey}
  (ho : Gauges.orientation w = o) (ho' : Gauges.orientation (keyShift I o k w) = o)
  (horigin : Gauges.origin (keyShift I o k w) = Gauges.origin w + (k - c) • I.periods o)
  (hkind : (keyShift I o k w).1 = w.1)
include ho ho' horigin hkind

theorem mem_retained_shift (e : Edge) :
    Bridge.edgeShift (k • I.periods o) e ∈ Gauges.retained I (keyShift I o k w) ↔
      e ∈ Gauges.retained I w := by
  have hreg (x : ℤ × ℤ) : toPlane (x + k • I.periods o) ∈ Gauges.retainedRegion I (keyShift I o k w) ↔
      toPlane x ∈ Gauges.retainedRegion I w := by
    rw [R418.toPlane_add]
    exact retainedRegion_shift I o k c ho ho' horigin hkind (toPlane x)
  simp only [Gauges.retained, mem_ofPred_eq]
  constructor
  · intro h x y hxy
    have h' := h (x + k • I.periods o) (y + k • I.periods o)
      (by rw [Bridge.coe_edgeShift, hxy, Sym2.map_mk])
    exact ⟨(hreg x).mp h'.1, (hreg y).mp h'.2⟩
  · intro h x y hxy
    have hxy' : e.1 = s(x - k • I.periods o, y - k • I.periods o) := by
      have h2 := congrArg (Sym2.map (· - k • I.periods o)) hxy
      rw [Bridge.coe_edgeShift, Sym2.map_map, Sym2.map_mk] at h2
      simpa using h2
    have h' := h _ _ hxy'
    rw [← sub_add_cancel x (k • I.periods o), ← sub_add_cancel y (k • I.periods o)]
    exact ⟨(hreg _).mpr h'.1, (hreg _).mpr h'.2⟩

/-- **Walls under the slot shift.** -/
theorem wall_slotShift (J : ℤ) (ω : I.Ω) :
    Links.wall I w J (Recipes.Output.slotShift I o k ω) =
      P1.translateRoad (Links.wall I (keyShift I o k w) (J + k) ω) (-(k • I.periods o)) := by
  have hc := copyShift_wallCopy I o k ho ho' J
  have h := road_copy_slotShift I o k (Gauges.wallCopy I w J) ω
    (by rw [hc]; exact phase_wallCopy_slotShift I o k ho ho' J ω)
    (by rw [hc]; exact nominalOrigin_wallCopy_add I o k ho ho' J)
    (mem_retained_shift I o k c ho ho' horigin hkind)
  rw [hc] at h
  exact h

theorem wall_succ_slotShift (J : ℤ) (ω : I.Ω) :
    Links.wall I w (J + 1) (Recipes.Output.slotShift I o k ω) =
      P1.translateRoad (Links.wall I (keyShift I o k w) (J + k + 1) ω) (-(k • I.periods o)) := by
  rw [wall_slotShift I o k c ho ho' horigin hkind, add_right_comm]

/-- **Centers under the slot shift.** -/
theorem center_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) :
    Links.center I w J row (Recipes.Output.slotShift I o k ω) =
      Links.center I (keyShift I o k w) (J + k) (row + (I.plan.g.s : ℝ) * c) ω := by
  unfold Links.center
  rw [wall_slotShift I o k c ho ho' horigin hkind, P1.cutParameter_translate,
    displacement_wallCopy_slotShift I o k ho ho' J ω, R418.toPlane_add,
    coordinates_shift I o k c ho ho' horigin]
  simp only [Prod.snd_add]
  ring_nf

theorem center_succ_slotShift (J : ℤ) (row : ℝ) (ω : I.Ω) :
    Links.center I w (J + 1) row (Recipes.Output.slotShift I o k ω) =
      Links.center I (keyShift I o k w) (J + k + 1) (row + (I.plan.g.s : ℝ) * c) ω := by
  rw [center_slotShift I o k c ho ho' horigin hkind, add_right_comm]

theorem environment_gauges_slotShift (ω : I.Ω) :
    Gauges.environment I w (Recipes.Output.slotShift I o k ω) =
      Shape.shift (k • I.periods o) (Gauges.environment I (keyShift I o k w) ω) :=
  environment_slotShift I o k _ _ w ω (mem_retained_shift I o k c ho ho' horigin hkind)

end Covariance

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
