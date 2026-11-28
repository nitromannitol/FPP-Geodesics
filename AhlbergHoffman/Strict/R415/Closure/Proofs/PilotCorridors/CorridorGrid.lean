/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Corridors
public import AhlbergHoffman.Strict.R415.Closure.Defs.Collection
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.SpareMeetings
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.FixedPeriods
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # The corridor grid is valid

At fixed phases `π` the corridor roads of the template's primary world are
* relative family 0 (comparison roads, phase `0`): the improved input rule translated to `k B`,
  so road `k` tracks `t ↦ t A + k B` with clock `t` (`ae_comparison_tracking`);
* relative family 1 (canonical walls): wall `j` at its fixed phase `φ_j`, tracking
  `j A + (φ_j/m + t) B` (`ae_phasedWall_tracking`).

Their center levels are exact (`centerLevel_comparison`, `centerLevel_wall`): the windows of the
grid are centered at clock `j` on comparison road `k` and at clock `k − φ_j/m` on wall `j`, the
nominal intersection. The spare-meeting lemma (`spareMeetings_of_sourceTracking`, a road at
transverse height `k`) supplies a meeting within `s/125 < 4` of both centers, so the canonical
meeting pair lies in the `±4` windows. Consecutive centers differ by the spacing `Sp ≥ 200 > 8`
and clocks are monotone, so the meetings are strictly ordered (`corridorGrid_valid_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors

open Integrator Recipes Recipes.Access Deterministic.Slots Closure.Proofs.PilotPrimary

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Window meetings -/

/-- The canonical meeting pair is a window meeting whenever one exists. -/
theorem meetPair_window (R W : ParametrizedWalk) (a b c d : ℝ)
    (h : ∃ i j, P1.windowMeeting a b c d (R, W) i j) :
    P1.windowMeeting a b c d (R, W) (Recipes.Primary.meetPair R W a b c d).1
      (Recipes.Primary.meetPair R W a b c d).2 := by
  unfold Recipes.Primary.meetPair
  rw [dite_eq_left h]
  exact (P1.canonicalWindowPair_spec _ _ _ _ ⟨(R, W), h⟩).1

theorem windowMeeting_mono {a b c d a' b' c' d' : ℝ} {x : ParametrizedWalk × ParametrizedWalk}
    {i j : ℤ} (h : P1.windowMeeting a b c d x i j) (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c)
    (hd : d ≤ d') : P1.windowMeeting a' b' c' d' x i j :=
  ⟨ha.trans h.1, h.2.1.trans hb, hc.trans h.2.2.1, h.2.2.2.1.trans hd, h.2.2.2.2⟩

/-- Clock order gives index order. -/
theorem lt_of_clock_lt (R : ParametrizedWalk) {i j : ℤ} (h : R.1.2 i < R.1.2 j) : i < j := by
  by_contra hn
  have hle : (j : ℝ) ≤ i := by exact_mod_cast not_lt.mp hn
  exact absurd (P1.clock_monotone R hle) (not_le.mpr h)

/-! ### Coordinates in the template's world -/

theorem abFrame_directionA_geometry_transverse (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (Roads.directionA (Recipes.Primary.geometry I o)) (Gauges.transverse o) =
      0 := by
  fin_cases o
  · show abFrame I.plan.g (Roads.directionA (Recipes.Primary.geometry I 0)) 1 = 0
    simp only [Recipes.Primary.geometry, ↓reduceIte, abFrame_directionA]
    simp
  · show abFrame I.plan.g (Roads.directionA (Recipes.Primary.geometry I 1)) 0 = 0
    simp only [Recipes.Primary.geometry, one_ne_zero, ↓reduceIte,
      Recipes.Primary.directionA_swapGeometry, abFrame_directionB]
    simp

theorem abFrame_directionB_geometry_transverse (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I o)) (Gauges.transverse o) =
      1 := by
  fin_cases o
  · show abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I 0)) 1 = 1
    simp only [Recipes.Primary.geometry, ↓reduceIte, abFrame_directionB]
    simp
  · show abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I 1)) 0 = 1
    simp only [Recipes.Primary.geometry, one_ne_zero, ↓reduceIte,
      Recipes.Primary.directionB_swapGeometry, abFrame_directionA]
    simp

/-- Mesh points of the template's primary world (start `0`, orientation `o`). -/
theorem meshPoint_world (I : Run P p S) (o : Fin 2) (x : Plane) :
    Gauges.meshPoint I (RealizedAccess.world o) x =
      (abFrame I.plan.g ((1 / (I.n : ℝ)) • x) o,
        abFrame I.plan.g ((1 / (I.n : ℝ)) • x) (Gauges.transverse o)) := by
  unfold Gauges.meshPoint RealizedAccess.world
  rw [Gauges.origin_worldKey, Gauges.orientation_worldKey, R418.toPlane_zero', sub_zero]

/-- The nominal position of the comparison road of index `k`: `k B`. -/
theorem toPlane_comparisonOrigin (I : Run P p S) (o : Fin 2) (k : ℤ) :
    (1 / (I.n : ℝ)) • toPlane (k • I.periods o.rev) =
      (k : ℝ) • Roads.directionB (Recipes.Primary.geometry I o) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [show I.periods o.rev = Recipes.Primary.wallPeriod I o from rfl, R418.toPlane_zsmul,
    Recipes.Primary.toPlane_wallPeriod, smul_smul, smul_smul]
  congr 1
  field_simp

theorem abFrame_comparisonOrigin (I : Run P p S) (o : Fin 2) (k : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (k • I.periods o.rev)) o = 0 := by
  rw [toPlane_comparisonOrigin, map_smul, Pi.smul_apply, abFrame_directionB_geometry_self,
    smul_zero]

/-! ### The comparison roads (relative family 0) -/

theorem nominalOrigin_comparison (I : Run P p S) (o : Fin 2) (k : ℤ) :
    Gauges.nominalOrigin I (RealizedAccess.copy I o ⟨0, k⟩) = k • I.periods o.rev := by
  refine nominalOrigin_of_class_eq I o (k • I.periods o.rev) _ rfl ?_
    (abFrame_comparisonOrigin I o k)
  fin_cases o <;> rfl

theorem fixedPhase_comparison (I : Run P p S) (o : Fin 2) (k : ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Recipes.Integrator.Envelope.fixedPhase I (RealizedAccess.copy I o ⟨0, k⟩) π =
      ⟨0, I.plan.phaseSize.pos⟩ := by
  have h : (RealizedAccess.copy I o ⟨0, k⟩).1.2.2 ≠ RoadKind.wall := by
    change RoadKind.comparison ≠ RoadKind.wall
    decide
  unfold Recipes.Integrator.Envelope.fixedPhase
  simp only [h, ↓reduceIte]

/-- The comparison road of index `k` at phase `0` is the improved input rule on its world input,
translated to `k B`. -/
theorem comparison_roadAtPhase (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    Gauges.roadAtPhase I (RealizedAccess.world o) (RealizedAccess.copy I o ⟨0, k⟩)
        ⟨0, I.plan.phaseSize.pos⟩ ω =
      P1.translateRoad (Recipes.Primary.improvedRule I o
        (World.input (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
          (Gauges.seedCopy I (RealizedAccess.copy I o ⟨0, k⟩) (k • I.periods o.rev))
          (k • I.periods o.rev) ω)) (k • I.periods o.rev) := by
  have hw : Gauges.inputWorld I (RealizedAccess.world o) (RealizedAccess.copy I o ⟨0, k⟩) =
      RealizedAccess.world o := inputWorld_self I (RealizedAccess.copy I o ⟨0, k⟩)
  unfold Gauges.roadAtPhase
  rw [hw, nominalOrigin_comparison, PilotPrimary.offsetVector_zero, add_zero]
  fin_cases o
  · rfl
  · rfl

/-- The center level of a comparison road at fixed phases: `c.1 + 1/2`. -/
theorem centerLevel_comparison (I : Run P p S) (o : Fin 2) (l : RoadLabel) (hl : l.family = 0)
    (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    RealizedAccess.centerLevel I o l c (withPhases I π ω) = (c.1 : ℝ) + 1 / 2 := by
  obtain ⟨fam, k⟩ := l
  simp only at hl
  subst hl
  have hd : Gauges.displacement I (RealizedAccess.copy I o ⟨0, k⟩) (withPhases I π ω) =
      k • I.periods o.rev := by
    unfold Gauges.displacement
    rw [Recipes.Integrator.Envelope.phase_withPhases, fixedPhase_comparison,
      PilotPrimary.offsetVector_zero, add_zero, nominalOrigin_comparison]
  have hx : (Gauges.meshPoint I (RealizedAccess.world o) (toPlane (Gauges.displacement I
      (RealizedAccess.copy I o ⟨0, k⟩) (withPhases I π ω)))).1 = 0 := by
    rw [hd, meshPoint_world]
    exact abFrame_comparisonOrigin I o k
  change (c.1 : ℝ) + 1 / 2 - (Gauges.meshPoint I (RealizedAccess.world o) (toPlane
    (Gauges.displacement I (RealizedAccess.copy I o ⟨0, k⟩) (withPhases I π ω)))).1 = _
  rw [hx, sub_zero]

/-! ### The canonical walls (relative family 1) at fixed phases -/

/-- Wall `j` of the template's world at the fixed phases `π`. -/
def phasedWall (I : Run P p S) (o : Fin 2) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  Gauges.roadAtPhase I (RealizedAccess.world o) (Gauges.wallCopy I (RealizedAccess.world o) j)
    (Recipes.Integrator.Envelope.fixedPhase I (Gauges.wallCopy I (RealizedAccess.world o) j) π) ω

/-- The phase fraction `φ_j/m` of wall `j` under `π`. -/
def wallFraction (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : ℤ) : ℝ :=
  ((Recipes.Integrator.Envelope.fixedPhase I (Gauges.wallCopy I (RealizedAccess.world o) j) π :
    ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)

theorem road_wall_withPhases (I : Run P p S) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (j : ℤ) (ω : I.Ω) :
    RealizedAccess.road I o ⟨1, j⟩ (withPhases I π ω) = phasedWall I o π j ω :=
  Recipes.Integrator.Envelope.road_withPhases I _ (Gauges.wallCopy I (RealizedAccess.world o) j)
    π ω

theorem worldWallDisplacement_eq (I : Run P p S) (o : Fin 2) (j : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (a : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.nominalOrigin I (Gauges.wallCopy I (RealizedAccess.world o) j) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I (RealizedAccess.world o) j))) a =
      j • I.periods o + ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o :=
  wallDisplacement_eq I WorldKind.primary o 0 j h a

/-- The center level of a wall at fixed phases: `c.2 + 1/2 − φ_j/m`. -/
theorem centerLevel_wall (I : Run P p S) (o : Fin 2) (h : Recipes.Primary.PhaseExact I o)
    (l : RoadLabel) (hl : l.family = 1) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    RealizedAccess.centerLevel I o l c (withPhases I π ω) =
      (c.2 : ℝ) + 1 / 2 - wallFraction I o π l.index := by
  obtain ⟨fam, j⟩ := l
  simp only at hl
  subst hl
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  have hd : (1 / (I.n : ℝ)) • toPlane (Gauges.displacement I (RealizedAccess.copy I o ⟨1, j⟩)
      (withPhases I π ω)) = (j : ℝ) • Roads.directionA (Recipes.Primary.geometry I o) +
        wallFraction I o π j • Roads.directionB (Recipes.Primary.geometry I o) := by
    change (1 / (I.n : ℝ)) • toPlane (Gauges.nominalOrigin I
        (Gauges.wallCopy I (RealizedAccess.world o) j) +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
        (Gauges.wallCopy I (RealizedAccess.world o) j)))
        (Gauges.phase I (Gauges.wallCopy I (RealizedAccess.world o) j) (withPhases I π ω))) = _
    rw [Recipes.Integrator.Envelope.phase_withPhases, worldWallDisplacement_eq I o j h,
      R418.toPlane_add, R418.toPlane_zsmul, R418.toPlane_zsmul]
    change (1 / (I.n : ℝ)) • ((j : ℝ) • toPlane (Recipes.Primary.improvedPeriod I o) +
      (((Recipes.Integrator.Envelope.fixedPhase I
        (Gauges.wallCopy I (RealizedAccess.world o) j) π : ℕ) : ℤ) : ℝ) •
        toPlane (Recipes.Primary.phaseStep I o)) = _
    rw [Recipes.Primary.toPlane_improvedPeriod, Recipes.Primary.toPlane_phaseStep I o h]
    unfold wallFraction
    push_cast
    match_scalars
    · field_simp
    · field_simp
  have hx : (Gauges.meshPoint I (RealizedAccess.world o) (toPlane (Gauges.displacement I
      (RealizedAccess.copy I o ⟨1, j⟩) (withPhases I π ω)))).2 = wallFraction I o π j := by
    rw [meshPoint_world]
    change abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (Gauges.displacement I
      (RealizedAccess.copy I o ⟨1, j⟩) (withPhases I π ω))) (Gauges.transverse o) = _
    rw [hd, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      abFrame_directionA_geometry_transverse, abFrame_directionB_geometry_transverse, smul_zero,
      zero_add, smul_eq_mul, mul_one]
  change (c.2 : ℝ) + 1 / 2 - (Gauges.meshPoint I (RealizedAccess.world o) (toPlane
    (Gauges.displacement I (RealizedAccess.copy I o ⟨1, j⟩) (withPhases I π ω)))).2 = _
  rw [hx]

/-! ### Tracking at fixed phases -/

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- At fixed phases, every comparison road of the template's world tracks `t A + k B`. -/
theorem ae_comparison_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ (k : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (RealizedAccess.road I o ⟨0, k⟩ (withPhases I π ω)) u -
        ((RealizedAccess.road I o ⟨0, k⟩ (withPhases I π ω)).1.2 u •
            Roads.directionA (Recipes.Primary.geometry I o) +
          (k : ℝ) • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  have hall := ae_all_iff.mpr fun k : ℤ =>
    ae_improvedInput_tracking (F := F) I hPF o (RealizedAccess.world o)
      (Gauges.retained I (RealizedAccess.world o))
      (Gauges.seedCopy I (RealizedAccess.copy I o ⟨0, k⟩) (k • I.periods o.rev))
      (k • I.periods o.rev)
  filter_upwards [hall] with ω hω k u
  have hroad : RealizedAccess.road I o ⟨0, k⟩ (withPhases I π ω) =
      P1.translateRoad (Recipes.Primary.improvedRule I o
        (World.input (Gauges.retained I (RealizedAccess.world o)) (RealizedAccess.world o)
          (Gauges.seedCopy I (RealizedAccess.copy I o ⟨0, k⟩) (k • I.periods o.rev))
          (k • I.periods o.rev) ω)) (k • I.periods o.rev) := by
    unfold RealizedAccess.road
    rw [Recipes.Integrator.Envelope.road_withPhases, fixedPhase_comparison,
      comparison_roadAtPhase]
  rw [hroad, P1.walkPoint_translate, P1.translateRoad_clock, smul_add, toPlane_comparisonOrigin]
  have he : ∀ (x c d : Plane) (t : ℝ), x + c - (t • d + c) = x - t • d := by
    intro x c d t
    abel
  rw [he]
  exact hω k u

/-- Every wall of the template's world, at every fixed phase `a`, tracks `j A' + (j s + a/m) B`
along `B`. -/
theorem ae_wallAtPhase_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o) :
    ∀ᵐ ω ∂I.Q F, ∀ (j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
          walkPoint (Gauges.roadAtPhase I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j) a ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I + ((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (Gauges.roadAtPhase I (Gauges.worldKey WorldKind.primary o 0)
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j) a ω).1.2 u •
            Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  have hall := ae_all_iff.mpr fun j : ℤ => ae_all_iff.mpr fun a : Fin (I.plan.phaseSize : ℕ) =>
    ae_wallInput_tracking (F := F) I hPF o (Gauges.worldKey WorldKind.primary o 0)
      (Gauges.retained I (Gauges.worldKey WorldKind.primary o 0))
      (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j)
        (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j) +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
            (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j))) a))
      (Gauges.nominalOrigin I (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I (Gauges.worldKey WorldKind.primary o 0) j))) a)
  filter_upwards [hall] with ω hω j a u
  have hk := hω j a u
  rw [wall_roadAtPhase I WorldKind.primary o 0 j a ω, P1.walkPoint_translate,
    P1.translateRoad_clock, smul_add, wallDisplacement_nominal I WorldKind.primary o 0 j h a]
  have he : ∀ (x c d : Plane) (t : ℝ), x + c - (c + t • d) = x - t • d := by
    intro x c d t
    abel
  rw [he]
  exact hk

/-- The walls at the fixed phases `π` track `j A' + (j s + φ_j/m) B` along `B`. -/
theorem ae_phasedWall_tracking (I : Run P p S) (hPF : IsIIDWeights P F) (o : Fin 2)
    (h : Recipes.Primary.PhaseExact I o)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ (j : ℤ) (u : ℝ),
      ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) • walkPoint (phasedWall I o π j ω) u -
        ((j : ℝ) • (slopedFrame (Recipes.Primary.geometry I o)).symm (Pi.single 0 1) +
          ((j : ℝ) * Recipes.Primary.slope I + wallFraction I o π j) •
            Roads.directionB (Recipes.Primary.geometry I o) +
          (phasedWall I o π j ω).1.2 u • Roads.directionB (Recipes.Primary.geometry I o)))‖ ≤
        Recipes.Primary.slope I / 1000 := by
  filter_upwards [ae_wallAtPhase_tracking I hPF o h] with ω hω j u
  exact hω j _ u

/-! ### The grid -/

theorem corridorLabel_index_succ (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (family : Fin 2) (k : ℤ) :
    (RealizedAccess.corridorLabel Sp v family (k + 1)).index =
      (RealizedAccess.corridorLabel Sp v family k).index + ((Sp : ℕ) : ℤ) := by
  simp only [RealizedAccess.corridorLabel]
  ring

theorem le_corridorSpacing (D : AccessDesign) (H : ℕ) :
    200 ≤ ((Closure.corridorSpacing D H : ℕ+) : ℕ) :=
  Nat.le_mul_of_pos_right 200 (Nat.succ_pos _)

/-- **The corridor grid is valid** at fixed phases, for every spacing `Sp ≥ 200`. -/
theorem corridorGrid_valid_of (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (Sp : ℕ+)
    (hSp : 200 ≤ (Sp : ℕ)) (v : Fin 2 → Fin (Sp : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F,
      (RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v).Valid (withPhases I π ω) := by
  have h := Recipes.Primary.phaseExact_of_dvd I hdiv o
  have hn : (0 : ℝ) < (I.n : ℝ) := by exact_mod_cast I.n.pos
  have hs0 : 0 ≤ Recipes.Primary.slope I := Recipes.Primary.slope_nonneg I
  have hs1 : Recipes.Primary.slope I < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hδ : (1 + Recipes.Primary.slope I) * (8 * (Recipes.Primary.slope I / 1000)) ≤ 4 := by
    nlinarith
  have hSp' : (200 : ℝ) ≤ ((Sp : ℕ) : ℝ) := by exact_mod_cast hSp
  filter_upwards [ae_comparison_tracking I hPF o π, ae_phasedWall_tracking I hPF o h π]
    with ω hA hW
  -- every comparison road meets every wall near the nominal intersection
  have hmeet : ∀ kA jB : ℤ, ∃ a b, P1.windowMeeting ((jB : ℝ) - 4) ((jB : ℝ) + 4)
      ((kA : ℝ) - wallFraction I o π jB - 4) ((kA : ℝ) - wallFraction I o π jB + 4)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω),
        RealizedAccess.road I o ⟨1, jB⟩ (withPhases I π ω)) a b := by
    intro kA jB
    obtain ⟨a, b, hab⟩ := (spareMeetings_of_sourceTracking (Recipes.Primary.geometry I o)
      (RealizedAccess.road I o ⟨0, kA⟩ (withPhases I π ω)) (fun j => phasedWall I o π j ω)
      (I.n : ℝ) (Recipes.Primary.slope I / 1000) (kA : ℝ) hn
      (fun j => (j : ℝ) * Recipes.Primary.slope I + wallFraction I o π j) (hA kA) hW).nonempty jB
    rw [Recipes.Primary.geometry_s_real, abs_of_nonneg hs0] at hab
    refine ⟨a, b, ?_⟩
    rw [road_wall_withPhases]
    exact windowMeeting_mono hab (by linarith) (by linarith) (by linarith) (by linarith)
  -- the grid's windows are centered at the nominal intersections
  have hca : ∀ k l, RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) := by
    intro k l
    rw [centerLevel_comparison I o _ rfl]
    ring
  have hcb : ∀ k l, RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
      ((RealizedAccess.corridorLabel Sp v 1 l).index,
        (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 =
      ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
        wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index := by
    intro k l
    rw [centerLevel_wall I o h _ rfl]
    ring
  set C := RealizedAccess.corridorGrid hPF hp hMoment hμ I o Sp v with hCdef
  have hwin : ∀ k l, P1.windowMeeting
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 0 k)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 + 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 - 4)
      (RealizedAccess.centerLevel I o (RealizedAccess.corridorLabel Sp v 1 l)
        ((RealizedAccess.corridorLabel Sp v 1 l).index,
          (RealizedAccess.corridorLabel Sp v 0 k).index) (withPhases I π ω) - 1 / 2 + 4)
      (C.A k (withPhases I π ω), C.B l (withPhases I π ω))
      (C.mA k l (withPhases I π ω)) (C.mB k l (withPhases I π ω)) := by
    intro k l
    refine meetPair_window _ _ _ _ _ _ ?_
    rw [hca, hcb]
    exact hmeet _ _
  refine ⟨fun k l => (hwin k l).2.2.2.2, fun k l => ?_, fun k l => ?_⟩
  · apply lt_of_clock_lt (C.A k (withPhases I π ω))
    have h1 : (C.A k (withPhases I π ω)).1.2 (C.mA k l (withPhases I π ω)) ≤
        ((RealizedAccess.corridorLabel Sp v 1 l).index : ℝ) + 4 := by
      have := (hwin k l).2.1
      rw [hca] at this
      exact this
    have h2 : ((RealizedAccess.corridorLabel Sp v 1 (l + 1)).index : ℝ) - 4 ≤
        (C.A k (withPhases I π ω)).1.2 (C.mA k (l + 1) (withPhases I π ω)) := by
      have := (hwin k (l + 1)).1
      rw [hca] at this
      exact this
    have hidx : ((RealizedAccess.corridorLabel Sp v 1 (l + 1)).index : ℝ) =
        (RealizedAccess.corridorLabel Sp v 1 l).index + ((Sp : ℕ) : ℝ) := by
      exact_mod_cast corridorLabel_index_succ Sp v 1 l
    linarith
  · apply lt_of_clock_lt (C.B l (withPhases I π ω))
    have h1 : (C.B l (withPhases I π ω)).1.2 (C.mB k l (withPhases I π ω)) ≤
        ((RealizedAccess.corridorLabel Sp v 0 k).index : ℝ) -
          wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index + 4 := by
      have := (hwin k l).2.2.2.1
      rw [hcb] at this
      exact this
    have h2 : ((RealizedAccess.corridorLabel Sp v 0 (k + 1)).index : ℝ) -
          wallFraction I o π (RealizedAccess.corridorLabel Sp v 1 l).index - 4 ≤
        (C.B l (withPhases I π ω)).1.2 (C.mB (k + 1) l (withPhases I π ω)) := by
      have := (hwin (k + 1) l).2.2.1
      rw [hcb] at this
      exact this
    have hidx : ((RealizedAccess.corridorLabel Sp v 0 (k + 1)).index : ℝ) =
        (RealizedAccess.corridorLabel Sp v 0 k).index + ((Sp : ℕ) : ℝ) := by
      exact_mod_cast corridorLabel_index_succ Sp v 0 k
    linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors
