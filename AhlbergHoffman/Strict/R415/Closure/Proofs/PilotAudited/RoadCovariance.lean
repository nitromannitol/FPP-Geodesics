/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.WallShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.RoadShiftCov
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PreservedPeriods
import Mathlib.Tactic

/-! # Access roads under the completed coarse shift

Let `Δ = siteDisplacement d` and `T = completedCoarseShift (world o) d`. On every sample, `T`
translates the template world's environment by `Δ` (`environment_completedLatticeShift'`) and its private seeds with their copies,
and it reads the wall phases at sites moved by `Δ` minus the longitudinal part of `Δ`
(`input_completedCoarseShift`, `phases_completedCoarseShift`). The road at the shifted label
`l' = shiftLabel l (relativeSite o d)` has the same phase as the road at `l` after `T`, and its
normalized origin is that of `l` moved by `Δ` minus `m₀` longitudinal periods, where
`m₀ = siteCoord (relativeSite o d) l.family` (`copyOrigin_copy_shiftLabel`). So the two roads are
the same input rule applied to inputs differing by `m₀` longitudinal periods. The rule's
covariance (`AdmissibleRoad.covariance`, transported to the world by the measure-preserving input
map, for each of the finitely many phases) gives an index shift `k`, the translation `Δ`, and the
clock shift `m₀`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

section Shift

variable (I : Run P p S)

theorem seeds_completedCoarseShift (w : WorldKey) (d : Site)
    (r : RoadCopy I.periods I.plan.phaseSize) (ω : I.Ω) :
    World.seeds r (completedCoarseShift I w d ω) =
      Roads.privateShift I.U (siteDisplacement I d)
        (World.seeds (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d) r) ω) := rfl

theorem phases_completedCoarseShift (w w' : WorldKey) (d : Site) (ω : I.Ω) (x : ℤ × ℤ) :
    World.phases w' (completedCoarseShift I w d ω) x =
      World.phases w' ω (x + -wallLongitudinalDisplacement I d w' + siteDisplacement I d) := rfl

/-- **The completed coarse shift on a road input of its own world.** -/
theorem input_completedCoarseShift (w : WorldKey) (d : Site)
    (h077 : ∀ ω : I.Ω, Gauges.environment I w (completedLatticeShift I w (siteDisplacement I d) ω) =
      Gauges.environment I w ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (s : RoadCopy I.periods I.plan.phaseSize) (y : ℤ × ℤ) (ω : I.Ω) :
    World.input (Gauges.retained I w) w s y (completedCoarseShift I w d ω) =
      World.input (Gauges.retained I w) w
        (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d) s)
        (y + siteDisplacement I d) ω := by
  have henv : World.environment (Gauges.retained I w) w (completedCoarseShift I w d ω) =
      Shape.shift (siteDisplacement I d) (World.environment (Gauges.retained I w) w ω) := by
    rw [Shape.shift_apply]
    exact h077 ω
  unfold World.input
  rw [henv, seeds_completedCoarseShift]
  change Roads.inputShift I.U y (Roads.inputShift I.U (siteDisplacement I d)
    (World.environment (Gauges.retained I w) w ω,
      World.seeds (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d) s) ω)) = _
  rw [PilotOutput.inputShift_inputShift, add_comm]

/-- A road of a copy of the world `w`, as the input rule of its orientation. -/
theorem road_eq_worldRoad (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (hw : r.1.1 = w) (ω : I.Ω) :
    Gauges.road I w r ω =
      World.road (Recipes.Integrator.LocalComparison.inputRoad I (Gauges.copyOrientation I r))
        (Gauges.retained I w) w
        (Gauges.seedCopy I r (Gauges.nominalOrigin I r +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) (Gauges.phase I r ω)))
        (Gauges.nominalOrigin I r +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) (Gauges.phase I r ω))
        ω := by
  unfold Gauges.road
  rw [Recipes.Integrator.LocalComparison.roadAtPhase_eq_raw, PilotOutput.inputWorld_self I w r hw]

/-- Seed copies at positions differing by `Δ` plus whole periods are the shifted copy. -/
theorem seedCopy_eq_copyShift (r r' : RoadCopy I.periods I.plan.phaseSize) (h1 : r'.1 = r.1)
    (h2 : Gauges.copyOrientation I r' = Gauges.copyOrientation I r) (z z' Δ : ℤ × ℤ) (m : ℤ)
    (hz : z' = z + Δ + m • I.periods (Gauges.copyOrientation I r)) :
    Gauges.seedCopy I r' z' = Output.copyShift Output.KeyShift.fixed Δ (Gauges.seedCopy I r z) := by
  rcases r with ⟨t, q | q⟩ <;> rcases r' with ⟨t', q' | q'⟩
  · simp only at h1
    subst h1
    have hz0 : z' = z + Δ + m • I.periods 0 := hz
    refine Prod.ext rfl ?_
    change (Sum.inl (QuotientAddGroup.mk z' : RoadPosition (I.periods 0)) : _ ⊕ _) =
      Sum.inl ((QuotientAddGroup.mk z : RoadPosition (I.periods 0)) + QuotientAddGroup.mk Δ)
    rw [← QuotientAddGroup.mk_add, hz0]
    congr 1
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    have : z + Δ + m • I.periods 0 - (z + Δ) = m • I.periods 0 := by abel
    rw [this]
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  · exact absurd h2 (by simp [Gauges.copyOrientation])
  · exact absurd h2 (by simp [Gauges.copyOrientation])
  · simp only at h1
    subst h1
    have hz1 : z' = z + Δ + m • I.periods 1 := hz
    refine Prod.ext rfl ?_
    change (Sum.inr (QuotientAddGroup.mk z' : RoadPosition (I.periods 1)) : _ ⊕ _) =
      Sum.inr ((QuotientAddGroup.mk z : RoadPosition (I.periods 1)) + QuotientAddGroup.mk Δ)
    rw [← QuotientAddGroup.mk_add, hz1]
    congr 1
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
    have : z + Δ + m • I.periods 1 - (z + Δ) = m • I.periods 1 := by abel
    rw [this]
    exact AddSubgroup.zsmul_mem_zmultiples _ _

end Shift

/-! ### The template copies -/

section Copies

variable (I : Run P p S)

theorem siteCoord_relativeSite (o : Fin 2) (d : Site) (i : Fin 2) :
    siteCoord (RealizedAccess.relativeSite o d) i =
      siteCoord d (if i = 0 then o else Gauges.transverse o) := by
  unfold RealizedAccess.relativeSite
  rw [siteCoord_siteOfInt]

theorem siteDisplacement_split (d : Site) (o : Fin 2) :
    siteDisplacement I d = siteCoord d o • I.periods o +
      siteCoord d (Gauges.transverse o) • I.periods (Gauges.transverse o) := by
  unfold siteDisplacement
  fin_cases o
  · rfl
  · change _ = siteCoord d 1 • I.periods 1 + siteCoord d 0 • I.periods 0
    abel

theorem copy_fst (o : Fin 2) (l : RoadLabel) :
    (RealizedAccess.copy I o l).1 = (RealizedAccess.world o, ⟨0, I.plan.phaseSize.pos⟩,
      if l.family = 1 then RoadKind.wall else RoadKind.comparison) := by
  unfold RealizedAccess.copy
  split_ifs <;> rfl

theorem copyOrientation_copy (o : Fin 2) (l : RoadLabel) :
    Gauges.copyOrientation I (RealizedAccess.copy I o l) =
      if l.family = 1 then Gauges.transverse o else o := by
  unfold RealizedAccess.copy Gauges.wallCopy
  rw [show Gauges.orientation (RealizedAccess.world o) = o from Gauges.orientation_worldKey _ _ _]
  fin_cases o <;> by_cases h : l.family = 1 <;> simp [h, Gauges.copyOrientation, Gauges.transverse]

theorem nominalOrigin_copy (o : Fin 2) (l : RoadLabel) :
    Gauges.nominalOrigin I (RealizedAccess.copy I o l) =
      Gauges.copyOrigin I (RealizedAccess.copy I o l) := by
  unfold Gauges.nominalOrigin
  rw [copy_fst]
  simp [Gauges.offsetVector]

theorem copyOrigin_comparison_add (o : Fin 2) (J δ : ℤ) :
    Gauges.copyOrigin I (RealizedAccess.copy I o ⟨0, J + δ⟩) =
      Gauges.copyOrigin I (RealizedAccess.copy I o ⟨0, J⟩) +
        δ • I.periods (Gauges.transverse o) := by
  unfold Gauges.copyOrigin RealizedAccess.copy
  simp only [show ((0 : Fin 2) = 1) = False from by decide, ite_false]
  fin_cases o
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    obtain ⟨m₁, h₁⟩ := PilotOutput.out_mk_eq (I.periods 0) (J • I.periods 1)
    obtain ⟨m₂, h₂⟩ := PilotOutput.out_mk_eq (I.periods 0) ((J + δ) • I.periods 1)
    change _ = _ + δ • I.periods 1
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, h₁, h₂]
    have := PilotOutput.normalizedPosition_shift I 1 δ (o' := 0) (by decide)
      (J • I.periods 1 + m₁ • I.periods 0) (m₂ - m₁)
    rw [← this]
    congr 1
    rw [add_zsmul, sub_zsmul]
    abel
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    obtain ⟨m₁, h₁⟩ := PilotOutput.out_mk_eq (I.periods 1) (J • I.periods 0)
    obtain ⟨m₂, h₂⟩ := PilotOutput.out_mk_eq (I.periods 1) ((J + δ) • I.periods 0)
    change _ = _ + δ • I.periods 0
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, h₁, h₂]
    have := PilotOutput.normalizedPosition_shift I 0 δ (o' := 1) (by decide)
      (J • I.periods 0 + m₁ • I.periods 1) (m₂ - m₁)
    rw [← this]
    congr 1
    rw [add_zsmul, sub_zsmul]
    abel

theorem copyOrigin_wall_add (o : Fin 2) (J δ : ℤ) :
    Gauges.copyOrigin I (RealizedAccess.copy I o ⟨1, J + δ⟩) =
      Gauges.copyOrigin I (RealizedAccess.copy I o ⟨1, J⟩) + δ • I.periods o := by
  have h : ∀ J', RealizedAccess.copy I o ⟨1, J'⟩ =
      Gauges.wallCopy I (RealizedAccess.world o) J' := fun J' => by
    unfold RealizedAccess.copy
    simp only [ite_true]
  rw [h, h]
  exact PilotOutput.copyOrigin_wallCopy_add I o δ J (Gauges.orientation_worldKey _ _ _)
    (Gauges.orientation_worldKey _ _ _)

/-- **The normalized origin of the shifted label.** -/
theorem copyOrigin_copy_shiftLabel (o : Fin 2) (l : RoadLabel) (d : Site) :
    Gauges.copyOrigin I (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d))) =
      Gauges.copyOrigin I (RealizedAccess.copy I o l) + siteDisplacement I d -
        siteCoord (RealizedAccess.relativeSite o d) l.family •
          I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o l)) := by
  rcases l with ⟨fam, J⟩
  rw [copyOrientation_copy, siteDisplacement_split I d o]
  have hfam : fam = 0 ∨ fam = 1 := by fin_cases fam <;> simp
  rcases hfam with rfl | rfl
  · have hs : shiftLabel ⟨0, J⟩ (RealizedAccess.relativeSite o d) =
        ⟨0, J + siteCoord d (Gauges.transverse o)⟩ := by
      simp only [shiftLabel, siteVec, ite_true, siteCoord_relativeSite, one_ne_zero, ite_false]
    rw [hs, copyOrigin_comparison_add]
    simp only [show ((0 : Fin 2) = 1) = False from by decide, ite_false, siteCoord_relativeSite,
      ite_true]
    abel
  · have hs : shiftLabel ⟨1, J⟩ (RealizedAccess.relativeSite o d) = ⟨1, J + siteCoord d o⟩ := by
      simp only [shiftLabel, siteVec, one_ne_zero, ite_false, siteCoord_relativeSite, ite_true]
    rw [hs, copyOrigin_wall_add]
    simp only [ite_true, siteCoord_relativeSite, one_ne_zero, ite_false]
    abel

/-- **The phase of the shifted label is the phase after the shift.** -/
theorem phase_copy_completedCoarseShift (o : Fin 2) (l : RoadLabel) (d : Site) (ω : I.Ω) :
    Gauges.phase I (RealizedAccess.copy I o l)
        (completedCoarseShift I (RealizedAccess.world o) d ω) =
      Gauges.phase I (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d))) ω := by
  have hfam : (shiftLabel l (RealizedAccess.relativeSite o d)).family = l.family := rfl
  unfold Gauges.phase
  rw [copy_fst, copy_fst, hfam]
  by_cases h : l.family = 1
  · simp only [h, ite_true]
    rw [phases_completedCoarseShift, copyOrigin_copy_shiftLabel]
    congr 1
    rw [copyOrientation_copy, h]
    simp only [ite_true, wallLongitudinalDisplacement,
      show Gauges.orientation (RealizedAccess.world o) = o from Gauges.orientation_worldKey _ _ _,
      siteCoord_relativeSite, one_ne_zero, ite_false]
    abel
  · simp only [h, ite_false]
    rfl

end Copies

/-! ### The covariance of the access roads -/

section Covariance

/-- The covariance property of a road rule at one input, for all whole-period shifts. -/
def CovAt (I : Run P p S) {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {dir : Plane} {radius : ℝ}
    (R : AdmissibleRoad P n frame dir radius I.U) (q : Config × (I.U.Index → I.U.Sample)) : Prop :=
  ∀ (i : ℤ) (z : ℤ × ℤ), toPlane z = (n : ℝ) • ((i : ℝ) • dir) →
    ∃ k : ℤ,
      (∀ j : ℤ, (R.rule q).1.1 (j + k) =
        (R.rule (q.1 ∘ Bridge.edgeShift z, q.2 ∘ I.U.shift z)).1.1 j + z) ∧
      ∀ t : ℝ, (R.rule q).1.2 (t + k) = (R.rule (q.1 ∘ Bridge.edgeShift z, q.2 ∘ I.U.shift z)).1.2 t + i

/-- The nominal displacement of the label's copy at the phase value `a`. -/
def copyPoint (I : Run P p S) (o : Fin 2) (l : RoadLabel) (a : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  Gauges.nominalOrigin I (RealizedAccess.copy I o l) +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o l))) a

/-- The road input read at the shifted copy of the label at the phase value `a`. -/
def roadInput (I : Run P p S) (o : Fin 2) (d : Site) (l : RoadLabel)
    (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : Config × (I.U.Index → I.U.Sample) :=
  World.input (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
    (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d)
      (Gauges.seedCopy I (RealizedAccess.copy I o l) (copyPoint I o l a)))
    (copyPoint I o l a + siteDisplacement I d) ω

/-- Road inputs read no phase coordinate. -/
theorem roadInput_congr (I : Run P p S) (o : Fin 2) (d : Site) (l : RoadLabel)
    (a : Fin (I.plan.phaseSize : ℕ)) {ω ξ : I.Ω}
    (h : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → ξ i = ω i) :
    roadInput I o d l a ξ = roadInput I o d l a ω := by
  unfold roadInput World.input
  congr 2
  · funext e
    exact h _ fun ⟨_, _, he⟩ => by simp only [World.environmentCoordinate] at he; exact Sum.inl_ne_inr he
  · funext i
    exact h _ fun ⟨_, _, he⟩ => by
      simp only [Sum.inr.injEq] at he
      exact Sum.inl_ne_inr he

/-- The displacement of the shifted label: that of the label after the shift, plus `Δ`, minus
`m₀` longitudinal periods. -/
theorem displacement_shiftLabel (I : Run P p S) (o : Fin 2) (d : Site) (l : RoadLabel) (ξ : I.Ω) :
    Gauges.nominalOrigin I (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d))) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d)))))
        (Gauges.phase I (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d))) ξ) =
      copyPoint I o l (Gauges.phase I (RealizedAccess.copy I o l)
          (completedCoarseShift I (RealizedAccess.world o) d ξ)) + siteDisplacement I d +
        (-siteCoord (RealizedAccess.relativeSite o d) l.family) •
          I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o l)) := by
  have hori' : Gauges.copyOrientation I
      (RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d))) =
      Gauges.copyOrientation I (RealizedAccess.copy I o l) := by
    rw [copyOrientation_copy, copyOrientation_copy]
    rfl
  rw [← phase_copy_completedCoarseShift I o l d ξ, hori', nominalOrigin_copy,
    copyOrigin_copy_shiftLabel, ← nominalOrigin_copy]
  unfold copyPoint
  rw [neg_zsmul]
  abel

/-- **Covariance of one access road at one sample**, from the rule's covariance at the shifted
road input (deterministic). -/
theorem road_rel_of_cov (I : Run P p S) (o : Fin 2) (d : Site)
    (h077 : ∀ ω : I.Ω, Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (l : RoadLabel) (ξ : I.Ω)
    (hcov : CovAt I (Recipes.Integrator.LocalComparison.inputRoad I
      (Gauges.copyOrientation I (RealizedAccess.copy I o l)))
      (roadInput I o d l (Gauges.phase I (RealizedAccess.copy I o l)
        (completedCoarseShift I (RealizedAccess.world o) d ξ)) ξ)) :
    ∃ k : ℤ,
      (∀ j : ℤ, (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) ξ).1.1
          (j + k) =
        (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d ξ)).1.1 j +
          siteDisplacement I d) ∧
      ∀ u : ℝ, (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) ξ).1.2
          (u + k) =
        (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d ξ)).1.2 u +
          (siteCoord (RealizedAccess.relativeSite o d) l.family : ℝ) := by
  set w := RealizedAccess.world o with hw
  set Δ := siteDisplacement I d with hΔ
  set c := RealizedAccess.copy I o l with hc
  set c' := RealizedAccess.copy I o (shiftLabel l (RealizedAccess.relativeSite o d)) with hc'
  set ori := Gauges.copyOrientation I c with hori
  set m₀ := siteCoord (RealizedAccess.relativeSite o d) l.family with hm₀
  set R := Recipes.Integrator.LocalComparison.inputRoad I ori with hR
  set a := Gauges.phase I c (completedCoarseShift I w d ξ) with ha
  have hcw : c.1.1 = w := by rw [hc, copy_fst]
  have hcw' : c'.1.1 = w := by rw [hc', copy_fst]
  have hori' : Gauges.copyOrientation I c' = ori := by
    rw [hc', hori, hc, copyOrientation_copy, copyOrientation_copy]
    rfl
  have hz' := displacement_shiftLabel I o d l ξ
  have hseed : Gauges.seedCopy I c' (copyPoint I o l a + Δ + (-m₀) • I.periods ori) =
      Output.copyShift Output.KeyShift.fixed Δ (Gauges.seedCopy I c (copyPoint I o l a)) :=
    seedCopy_eq_copyShift I c c' (by rw [hc, hc', copy_fst, copy_fst]; rfl) hori'
      (copyPoint I o l a) _ Δ (-m₀) rfl
  have hroadT : RealizedAccess.road I o l (completedCoarseShift I w d ξ) =
      P1.translateRoad (R.rule (roadInput I o d l a ξ)) (copyPoint I o l a) := by
    change Gauges.road I w c (completedCoarseShift I w d ξ) = _
    rw [road_eq_worldRoad I w c hcw]
    unfold World.road
    rw [input_completedCoarseShift I w d h077]
    rfl
  have hroad' : RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) ξ =
      P1.translateRoad (R.rule (Roads.inputShift I.U ((-m₀) • I.periods ori)
        (roadInput I o d l a ξ))) (copyPoint I o l a + Δ + (-m₀) • I.periods ori) := by
    change Gauges.road I w c' ξ = _
    rw [road_eq_worldRoad I w c' hcw', hz', hseed, hori']
    unfold World.road World.input roadInput World.input
    rw [PilotOutput.inputShift_inputShift]
  obtain ⟨k, hv, hcl⟩ := hcov (-m₀) ((-m₀) • I.periods ori)
    (PilotReplacement.periods_toPlane_zsmul I ori (-m₀))
  set q := roadInput I o d l a ξ with hq
  have hsh : Roads.inputShift I.U ((-m₀) • I.periods ori) q =
      (q.1 ∘ Bridge.edgeShift ((-m₀) • I.periods ori), q.2 ∘ I.U.shift ((-m₀) • I.periods ori)) := by
    simp only [Roads.inputShift, Roads.privateShift, Shape.shift_apply]
  refine ⟨-k, fun j => ?_, fun u => ?_⟩
  · rw [hroad', hroadT, hsh]
    change (R.rule (q.1 ∘ Bridge.edgeShift ((-m₀) • I.periods ori),
        q.2 ∘ I.U.shift ((-m₀) • I.periods ori))).1.1 (j + -k) +
          (copyPoint I o l a + Δ + (-m₀) • I.periods ori) =
      (R.rule q).1.1 j + copyPoint I o l a + Δ
    have h := hv (j + -k)
    rw [neg_add_cancel_right] at h
    rw [h]
    abel
  · rw [hroad', hroadT, hsh, P1.translateRoad_clock, P1.translateRoad_clock]
    have h := hcl (u + -(k : ℝ))
    rw [neg_add_cancel_right] at h
    push_cast
    rw [h]
    push_cast
    ring

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The rule's covariance holds at every shifted road input, almost surely. -/
theorem ae_covAt (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2) (d : Site) (l : RoadLabel) :
    ∀ᵐ ω ∂I.Q F, ∀ a : Fin (I.plan.phaseSize : ℕ),
      CovAt I (Recipes.Integrator.LocalComparison.inputRoad I
        (Gauges.copyOrientation I (RealizedAccess.copy I o l))) (roadInput I o d l a ω) := by
  rw [ae_all_iff]
  intro a
  let := I.U.sampleMeasurable
  have hm := World.measurePreserving_translated_input (U := I.U) hPF
    (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
    (Output.copyShift Output.KeyShift.fixed (siteDisplacement I d)
      (Gauges.seedCopy I (RealizedAccess.copy I o l) (copyPoint I o l a)))
    (copyPoint I o l a + siteDisplacement I d)
  exact hm.quasiMeasurePreserving.ae (Recipes.Integrator.LocalComparison.inputRoad I
    (Gauges.copyOrientation I (RealizedAccess.copy I o l))).covariance

/-- **Access roads are covariant under the completed coarse shift**, given the covariance of the
environment under the completed lattice shift. -/
theorem ae_road_completedCoarseShift (hPF : IsIIDWeights P F) (I : Run P p S) (o : Fin 2) (d : Site)
    (h077 : ∀ ω : I.Ω, Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (l : RoadLabel) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∃ k : ℤ,
      (∀ j : ℤ, (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d))
          (withPhases I π ω)).1.1 (j + k) =
        (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d
          (withPhases I π ω))).1.1 j + siteDisplacement I d) ∧
      ∀ u : ℝ, (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d))
          (withPhases I π ω)).1.2 (u + k) =
        (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d
          (withPhases I π ω))).1.2 u + (siteCoord (RealizedAccess.relativeSite o d) l.family : ℝ) := by
  filter_upwards [ae_covAt hPF I o d l] with ω hω
  refine road_rel_of_cov I o d h077 l (withPhases I π ω) ?_
  rw [roadInput_congr I o d l _ (ξ := withPhases I π ω) (ω := ω)
    (fun i hi => withPhases_spatial I π ω fun k hk => hi ⟨k.1, k.2, hk⟩)]
  exact hω _

end Covariance

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited
