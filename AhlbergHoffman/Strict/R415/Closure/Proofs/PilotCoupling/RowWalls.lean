/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.RowShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.InfimumShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # The walls under the completed row shift

In a world `W` of orientation `o`, wall `j` at phase `a` is the wall rule translated to
`zr(a) = j A + a·(B/m)` (`wall_eq_rule`). The row shift lowers its phase to `a' = a − ρ` and
translates its input by `z = q·(B/m)`. Then `zr(a') + z = zr(a) + c B`, with the integer carry `c`
of `(a − ρ) + q = a + c m` (`rowCarry_spec`, `wallOrigin_rowShift`). The seed class of the copy is
unchanged by `c B`. So the shifted wall is the rule at the input translated by `c` periods along
the wall, translated back by `z`. By the road rule's period covariance it is almost surely the
original wall reindexed, translated by `−z`, with clock lowered by `c` (`ae_wall_rowShift`).
Centers at row `r + q/m` correspond to centers at row `r` (`center_rowShift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Carries -/

/-- The phase value after the row shift. -/
abbrev rowPhase (I : Run P p S) (q : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) :
    Fin (I.plan.phaseSize : ℕ) :=
  (finCycle (rowResidue I q)).symm a

/-- The integer carry of the row shift at phase `a`. -/
def rowCarry (I : Run P p S) (q : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) : ℤ :=
  (((rowPhase I q a : ℕ) : ℤ) + q - (a : ℕ)) / ((I.plan.phaseSize : ℕ) : ℤ)

theorem rowCarry_dvd (I : Run P p S) (q : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) :
    ((I.plan.phaseSize : ℕ) : ℤ) ∣ ((rowPhase I q a : ℕ) : ℤ) + q - (a : ℕ) := by
  have hm0 : (0 : ℤ) < ((I.plan.phaseSize : ℕ) : ℤ) := by exact_mod_cast I.plan.phaseSize.pos
  have hρ : ((rowResidue I q : ℕ) : ℤ) = q % ((I.plan.phaseSize : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg q hm0.ne')
  have hρm : (rowResidue I q : ℕ) ≤ (I.plan.phaseSize : ℕ) := (rowResidue I q).isLt.le
  have ha' : ((rowPhase I q a : ℕ) : ℤ) =
      (((I.plan.phaseSize : ℕ) : ℤ) - (rowResidue I q : ℕ) + (a : ℕ)) %
        ((I.plan.phaseSize : ℕ) : ℤ) := by
    change (((a - rowResidue I q : Fin (I.plan.phaseSize : ℕ)) : ℕ) : ℤ) = _
    rw [Fin.val_sub, Int.natCast_mod, Nat.cast_add, Nat.cast_sub hρm]
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (((I.plan.phaseSize : ℕ) : ℤ) - (rowResidue I q : ℕ) + (a : ℕ)) %
      ((I.plan.phaseSize : ℕ) : ℤ) = (((I.plan.phaseSize : ℕ) : ℤ) - (rowResidue I q : ℕ) +
        (a : ℕ)) - ((I.plan.phaseSize : ℕ) : ℤ) * t := ⟨_, Int.emod_def _ _⟩
  have hρ' : ((rowResidue I q : ℕ) : ℤ) =
      q - ((I.plan.phaseSize : ℕ) : ℤ) * (q / ((I.plan.phaseSize : ℕ) : ℤ)) := by
    rw [hρ, Int.emod_def]
  rw [ha', ht, hρ']
  exact ⟨1 + q / ((I.plan.phaseSize : ℕ) : ℤ) - t, by ring⟩

theorem rowCarry_spec (I : Run P p S) (q : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) :
    ((rowPhase I q a : ℕ) : ℤ) + q =
      (a : ℕ) + rowCarry I q a * ((I.plan.phaseSize : ℕ) : ℤ) := by
  have h := Int.ediv_mul_cancel (rowCarry_dvd I q a)
  unfold rowCarry
  linarith

/-! ### Wall origins -/

/-- The nominal origin of wall `j` at phase `a`: `j A + a·(B/m)`. -/
def wallOrigin (I : Run P p S) (o : Fin 2) (j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  j • I.periods o + ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o

theorem wallOrigin_rowShift (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o)
    (q j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) :
    wallOrigin I o j (rowPhase I q a) + rowVector I o q =
      wallOrigin I o j a + rowCarry I q a • I.periods o.rev := by
  have hs := Recipes.Primary.phaseSize_smul_phaseStep I o h
  have hc := rowCarry_spec I q a
  rw [rowVector_eq I o h q]
  unfold wallOrigin
  calc j • I.periods o + ((rowPhase I q a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o +
        q • Recipes.Primary.phaseStep I o
      = j • I.periods o + (((rowPhase I q a : ℕ) : ℤ) + q) • Recipes.Primary.phaseStep I o := by
        rw [add_smul, add_assoc]
    _ = j • I.periods o + (((a : ℕ) : ℤ) + rowCarry I q a * ((I.plan.phaseSize : ℕ) : ℤ)) •
          Recipes.Primary.phaseStep I o := by rw [hc]
    _ = j • I.periods o + ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o +
          rowCarry I q a • (((I.plan.phaseSize : ℕ) : ℤ) • Recipes.Primary.phaseStep I o) := by
        rw [add_smul, mul_smul, add_assoc]
    _ = _ := by rw [hs]; rfl

theorem displacement_wall (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (j : ℤ) (ω : I.Ω) :
    Gauges.displacement I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω =
      wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) :=
  PilotPrimary.wallDisplacement_eq I kind o x j h _

theorem phase_wall_rowShift (I : Run P p S) (w : WorldKey) (o : Fin 2) (q : ℤ) (W : WorldKey)
    (j : ℤ) (ω : I.Ω) :
    Gauges.phase I (Gauges.wallCopy I W j) (completedRowShift I w o q ω) =
      rowPhase I q (Gauges.phase I (Gauges.wallCopy I W j) ω) := by
  have hk : (Gauges.wallCopy I W j).1.2.2 = RoadKind.wall := rfl
  unfold Gauges.phase
  simp only [hk, ↓reduceIte]
  exact phases_rowShift I w o q ω _ _

/-! ### The wall as a translated rule -/

theorem wallRule_eq (I : Run P p S) (o : Fin 2) :
    Recipes.Primary.wallRule I o = (Recipes.Integrator.LocalComparison.inputRoad I o.rev).rule := by
  fin_cases o <;> rfl

theorem wall_eq_rule (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (j : ℤ) (ω : I.Ω) :
    Links.wall I (Gauges.worldKey kind o x) j ω =
      P1.translateRoad ((Recipes.Integrator.LocalComparison.inputRoad I o.rev).rule
        (World.input (Gauges.retained I (Gauges.worldKey kind o x)) (Gauges.worldKey kind o x)
          (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
            (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))
          (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))
          ω))
        (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)) := by
  change Gauges.roadAtPhase I (Gauges.worldKey kind o x)
    (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
    (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) ω = _
  rw [PilotPrimary.wall_roadAtPhase I kind o x j _ ω, PilotPrimary.wallDisplacement_eq I kind o x j h,
    wallRule_eq]
  rfl

/-! ### Inputs and seed copies under the row shift -/

theorem copyShift_seedCopy_fixed (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    (y z : ℤ × ℤ) :
    copyShift KeyShift.fixed z (Gauges.seedCopy I r y) = Gauges.seedCopy I r (y + z) := by
  rcases r with ⟨⟨w, a, kind⟩, q | q⟩ <;> rfl

theorem seedCopy_wall_period (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (j : ℤ)
    (y : ℤ × ℤ) (c : ℤ) :
    Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) (y + c • I.periods o.rev) =
      Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) y := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · have h2 : (Gauges.wallCopy I (Gauges.worldKey kind 0 x) j).2 =
        .inr ((j • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 1)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    unfold Gauges.seedCopy
    rw [h2]
    change ((Gauges.wallCopy I (Gauges.worldKey kind 0 x) j).1,
        Sum.inr ((y + c • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 1))) =
      ((Gauges.wallCopy I (Gauges.worldKey kind 0 x) j).1,
        Sum.inr ((y : ℤ × ℤ) : RoadPosition (I.periods 1)))
    rw [QuotientAddGroup.mk_add, PilotReplacement.mk_period_zero I 1 c, add_zero]
  · have h2 : (Gauges.wallCopy I (Gauges.worldKey kind 1 x) j).2 =
        .inl ((j • I.periods 1 : ℤ × ℤ) : RoadPosition (I.periods 0)) := by
      unfold Gauges.wallCopy
      rw [Gauges.orientation_worldKey]
      rfl
    unfold Gauges.seedCopy
    rw [h2]
    change ((Gauges.wallCopy I (Gauges.worldKey kind 1 x) j).1,
        Sum.inl ((y + c • I.periods 0 : ℤ × ℤ) : RoadPosition (I.periods 0))) =
      ((Gauges.wallCopy I (Gauges.worldKey kind 1 x) j).1,
        Sum.inl ((y : ℤ × ℤ) : RoadPosition (I.periods 0)))
    rw [QuotientAddGroup.mk_add, PilotReplacement.mk_period_zero I 0 c, add_zero]

theorem inputShift_inputShift (I : Run P p S) (z z' : ℤ × ℤ)
    (q : Config × (I.U.Index → I.U.Sample)) :
    Roads.inputShift I.U z (Roads.inputShift I.U z' q) = Roads.inputShift I.U (z' + z) q := by
  unfold Roads.inputShift Roads.privateShift
  refine Prod.ext (Shape.shift_shift z' z q.1) ?_
  funext i
  simp only [Function.comp_apply, I.U.shift_add]

/-- The input of a road of the shifted world `W` at the row-shifted sample. -/
theorem input_rowShift (I : Run P p S) (W : WorldKey) (o : Fin 2) (q : ℤ)
    (henv : ∀ ω, World.environment (Gauges.retained I W) W (completedRowShift I W o q ω) =
      Shape.shift (rowVector I o q) (World.environment (Gauges.retained I W) W ω))
    (r : RoadCopy I.periods I.plan.phaseSize) (y : ℤ × ℤ) (ω : I.Ω) :
    World.input (Gauges.retained I W) W r y (completedRowShift I W o q ω) =
      Roads.inputShift I.U (rowVector I o q)
        (World.input (Gauges.retained I W) W (copyShift KeyShift.fixed (rowVector I o q) r) y ω) := by
  have hseeds : World.seeds r (completedRowShift I W o q ω) =
      Roads.privateShift I.U (rowVector I o q)
        (World.seeds (copyShift KeyShift.fixed (rowVector I o q) r) ω) := by
    funext i
    exact seeds_rowShift I W o q ω r i
  unfold World.input
  rw [henv, hseeds]
  exact Recipes.Integrator.LocalComparison.inputShift_comm I y (rowVector I o q)
    (World.environment (Gauges.retained I W) W ω,
      World.seeds (copyShift KeyShift.fixed (rowVector I o q) r) ω)

/-! ### The walls -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

include P in
/-- **The walls under the row shift**: almost surely every wall of `W` at `T ω` is the wall at
`ω` reindexed, translated by `−z` and with clock lowered by its carry. -/
theorem ae_wall_rowShift (hPF : IsIIDWeights P F) (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (x : ℤ × ℤ) (q : ℤ) (h : Recipes.Primary.PhaseExact I o)
    (henv : ∀ ω, World.environment (Gauges.retained I (Gauges.worldKey kind o x))
        (Gauges.worldKey kind o x) (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      Shape.shift (rowVector I o q) (World.environment (Gauges.retained I (Gauges.worldKey kind o x))
        (Gauges.worldKey kind o x) ω)) :
    ∀ᵐ ω ∂I.Q F, ∀ j : ℤ, PilotReplacement.RoadShiftRel (Links.wall I (Gauges.worldKey kind o x) j ω)
      (Links.wall I (Gauges.worldKey kind o x) j (completedRowShift I (Gauges.worldKey kind o x) o q ω))
      (rowVector I o q)
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)) := by
  let := I.U.sampleMeasurable
  have hall := ae_all_iff.mpr fun j : ℤ => ae_all_iff.mpr fun a : Fin (I.plan.phaseSize : ℕ) =>
    (World.measurePreserving_translated_input (U := I.U) hPF
      (Gauges.retained I (Gauges.worldKey kind o x)) (Gauges.worldKey kind o x)
      (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) (wallOrigin I o j a))
      (wallOrigin I o j a)).quasiMeasurePreserving.ae
        (Recipes.Integrator.LocalComparison.inputRoad I o.rev).covariance
  filter_upwards [hall] with ω hω j
  have hT := phase_wall_rowShift I (Gauges.worldKey kind o x) o q (Gauges.worldKey kind o x) j ω
  obtain ⟨k, hv, hc⟩ := hω j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)
    (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))
    (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) • I.periods o.rev)
    (PilotReplacement.periods_toPlane_zsmul I o.rev _)
  have hO := wallOrigin_rowShift I o h q j
    (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)
  have hin : World.input (Gauges.retained I (Gauges.worldKey kind o x)) (Gauges.worldKey kind o x)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
          (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
            (completedRowShift I (Gauges.worldKey kind o x) o q ω))))
        (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
          (completedRowShift I (Gauges.worldKey kind o x) o q ω)))
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) =
      ((World.input (Gauges.retained I (Gauges.worldKey kind o x)) (Gauges.worldKey kind o x)
          (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
            (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))
          (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))
          ω).1 ∘ Bridge.edgeShift
            (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) •
              I.periods o.rev),
        (World.input (Gauges.retained I (Gauges.worldKey kind o x)) (Gauges.worldKey kind o x)
          (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j)
            (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))
          (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))
          ω).2 ∘ I.U.shift
            (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) •
              I.periods o.rev)) := by
    rw [hT, input_rowShift I _ o q henv, copyShift_seedCopy_fixed, hO, seedCopy_wall_period]
    unfold World.input
    rw [inputShift_inputShift, hO, ← inputShift_inputShift]
    simp only [Roads.inputShift, Roads.privateShift, Shape.shift_apply]
  refine ⟨k, fun i => ?_, fun t => ?_⟩
  · rw [wall_eq_rule I kind o x h j ω, wall_eq_rule I kind o x h j
      (completedRowShift I (Gauges.worldKey kind o x) o q ω)]
    change ((Recipes.Integrator.LocalComparison.inputRoad I o.rev).rule _).1.1 (i + k) + _ =
      ((Recipes.Integrator.LocalComparison.inputRoad I o.rev).rule _).1.1 i + _ + rowVector I o q
    rw [hin, hv, hT, add_assoc _ (wallOrigin I o j _) (rowVector I o q), hO]
    abel
  · rw [wall_eq_rule I kind o x h j ω, wall_eq_rule I kind o x h j
      (completedRowShift I (Gauges.worldKey kind o x) o q ω)]
    change ((Recipes.Integrator.LocalComparison.inputRoad I o.rev).rule _).1.2 (t + k) =
      ((Recipes.Integrator.LocalComparison.inputRoad I o.rev).rule _).1.2 t + _
    rw [hin]
    exact hc t

end Gauged

/-! ### Centers -/

theorem coordinates_snd_add (I : Run P p S) (w : WorldKey) (y v : Plane) :
    (Links.coordinates I w (y + v)).2 = (Links.coordinates I w y).2 +
      I.plan.g.frame ((1 / (I.n : ℝ)) • v) (Gauges.transverse (Gauges.orientation w)) := by
  simp only [Links.coordinates, add_sub_right_comm, smul_add, map_add, Pi.add_apply]

theorem frame_wallPeriod (I : Run P p S) (o : Fin 2) (c : ℤ) :
    I.plan.g.frame ((1 / (I.n : ℝ)) • toPlane (c • I.periods o.rev)) (Gauges.transverse o) = c := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [show I.periods o.rev = Recipes.Primary.wallPeriod I o from rfl, R418.toPlane_zsmul,
    Recipes.Primary.toPlane_wallPeriod, smul_smul, smul_smul, map_smul, Pi.smul_apply,
    PilotPrimary.frame_directionB_transverse, smul_eq_mul, mul_one]
  field_simp

theorem frame_rowVector (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o) (q : ℤ) :
    I.plan.g.frame ((1 / (I.n : ℝ)) • toPlane (rowVector I o q)) (Gauges.transverse o) =
      (q : ℝ) / (I.plan.phaseSize : ℝ) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  rw [rowVector_eq I o h q, R418.toPlane_zsmul, Recipes.Primary.toPlane_phaseStep I o h, smul_smul,
    smul_smul, map_smul, Pi.smul_apply, PilotPrimary.frame_directionB_transverse, smul_eq_mul,
    mul_one]
  change _ = (q : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)
  field_simp

/-- **Centers under the row shift.** -/
theorem center_rowShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ)
    (h : Recipes.Primary.PhaseExact I o) (q j : ℤ) (row : ℝ) (ω : I.Ω) {k : ℤ}
    (hc : ∀ t : ℝ, (Links.wall I (Gauges.worldKey kind o x) j ω).1.2 (t + k) =
      (Links.wall I (Gauges.worldKey kind o x) j
        (completedRowShift I (Gauges.worldKey kind o x) o q ω)).1.2 t +
        rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)) :
    Links.center I (Gauges.worldKey kind o x) j (row + (q : ℝ) / (I.plan.phaseSize : ℝ)) ω =
      Links.center I (Gauges.worldKey kind o x) j row
        (completedRowShift I (Gauges.worldKey kind o x) o q ω) + k := by
  have hT := phase_wall_rowShift I (Gauges.worldKey kind o x) o q (Gauges.worldKey kind o x) j ω
  have hO := wallOrigin_rowShift I o h q j
    (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)
  have hO' : toPlane (wallOrigin I o j (rowPhase I q
        (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))) =
      toPlane (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)) +
        (toPlane (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) •
          I.periods o.rev) + toPlane (-rowVector I o q)) := by
    rw [← R418.toPlane_add, ← R418.toPlane_add, ← add_assoc, ← hO, add_neg_cancel_right]
  have hcoord : (Links.coordinates I (Gauges.worldKey kind o x) (toPlane (wallOrigin I o j
        (rowPhase I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω))))).2 =
      (Links.coordinates I (Gauges.worldKey kind o x) (toPlane (wallOrigin I o j
        (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))).2 +
        (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) : ℝ) -
        (q : ℝ) / (I.plan.phaseSize : ℝ) := by
    rw [hO', coordinates_snd_add, Gauges.orientation_worldKey, smul_add, map_add, Pi.add_apply,
      frame_wallPeriod, R418.toPlane_neg, smul_neg, map_neg, Pi.neg_apply, frame_rowVector I o h q]
    ring
  unfold Links.center
  rw [displacement_wall I kind o x h j ω, displacement_wall I kind o x h j
    (completedRowShift I (Gauges.worldKey kind o x) o q ω), hT, hcoord]
  rw [show row + (q : ℝ) / (I.plan.phaseSize : ℝ) - (Links.coordinates I (Gauges.worldKey kind o x)
      (toPlane (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))).2 =
    (row - ((Links.coordinates I (Gauges.worldKey kind o x)
      (toPlane (wallOrigin I o j (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω)))).2 +
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) : ℝ) -
      (q : ℝ) / (I.plan.phaseSize : ℝ))) +
      (rowCarry I q (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) ω) : ℝ) by ring]
  exact PilotReplacement.cutParameter_reindex k _ hc _

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling
