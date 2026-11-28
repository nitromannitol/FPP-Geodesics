/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
public import AhlbergHoffman.Strict.R415.Recipes.Gauges
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Bands
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Frames

/-! # The physical roads of the primary construction on the common world

The construction uses independent baselines, completed worlds and a phase convention,
with spatial private inputs, uniform wall phases and their absolute heights
`θ_j = js + φ_j`, and the walls `W_j`.

Everything is a function on the ONE world `I.Ω` of `Integrator/Data.lean`; no
other probability space occurs. Direction `o = 0` improves the input `A`-road with
the canonical `B`-walls; direction `o = 1` interchanges the two families,
realized by the coordinate swap `swapGeometry`, under
which `directionA` and `directionB` are exchanged.

Conventions fixed here (to be shared with the label/potential recipes):
* a road copy of family `k` with nominal origin `z` has position class
  `position k z`;
* the common primary and spare baselines are copies in the two baseline
  completions `(primaryBaseline, 0)` and `(spareBaseline, 0)`, each generated
  once from the actual weights in its narrow tube, its own exterior and its own
  seeds;
* wall `j` of world `w` is the copy `wallCopy o w j` (offset `0`, role `wall`,
  origin `j • improvedPeriod o`), translated by its origin plus its phase
  `φ_j = wallPhase/m` times the phase step `wallPeriod/m`; its phase is stored at
  the site `j • improvedPeriod o` of world `w`.
The phase step and `s = sNumerator/m` are exact under the divisibility conditions
of `Closure.Improvement.Side`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Primary

open Integrator Deterministic.Slots

variable {μ : PlaneNorm} {f : FlatFace μ}

/-! ### The second direction: swapping the two road families -/

/-- Exchange of the two frame coordinates. -/
def swapCoordinates : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun x := fun i => x (Equiv.swap 0 1 i)
  invFun x := fun i => x (Equiv.swap 0 1 i)
  left_inv x := by
    funext i
    simp only [Equiv.swap_apply_self]
  right_inv x := by
    funext i
    simp only [Equiv.swap_apply_self]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

theorem swapCoordinates_symm_single (i : Fin 2) :
    swapCoordinates.symm (Pi.single i 1) = Pi.single (Equiv.swap 0 1 i) 1 := by
  funext k
  change (Pi.single i (1 : ℝ) : Fin 2 → ℝ) (Equiv.swap 0 1 k) =
    (Pi.single (Equiv.swap 0 1 i) (1 : ℝ) : Fin 2 → ℝ) k
  simp only [Pi.single_apply, Equiv.swap_apply_eq_iff]

theorem norm_swapCoordinates (x : Fin 2 → ℝ) : ‖swapCoordinates x‖ = ‖x‖ := by
  have h1 : ‖swapCoordinates x‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x _
  have h2 : ‖x‖ ≤ ‖swapCoordinates x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have hi := norm_le_pi_norm (swapCoordinates x) (Equiv.swap 0 1 i)
    change ‖x (Equiv.swap 0 1 (Equiv.swap 0 1 i))‖ ≤ _ at hi
    rwa [Equiv.swap_apply_self] at hi
  exact le_antisymm h1 h2

/-- The road geometry with the two families interchanged. -/
def swapGeometry (g : RoadGeometry f) : RoadGeometry f where
  frame := g.frame.trans swapCoordinates
  rational_basis i j := by
    obtain ⟨q, hq⟩ := g.rational_basis (Equiv.swap 0 1 i) j
    refine ⟨q, ?_⟩
    change (g.frame.symm (swapCoordinates.symm (Pi.single i 1))) j = _
    rw [swapCoordinates_symm_single, hq]
  in_cone i := by
    obtain ⟨α, β, hα, hβ, h⟩ := g.in_cone (Equiv.swap 0 1 i)
    refine ⟨α, β, hα, hβ, ?_⟩
    change g.frame.symm (swapCoordinates.symm (Pi.single i 1)) = _
    rw [swapCoordinates_symm_single, h]
  s := g.s
  s_pos := g.s_pos
  s_lt := g.s_lt

theorem swapGeometry_frame_symm (g : RoadGeometry f) (i : Fin 2) :
    (swapGeometry g).frame.symm (Pi.single i 1) = g.frame.symm (Pi.single (Equiv.swap 0 1 i) 1) := by
  change g.frame.symm (swapCoordinates.symm (Pi.single i 1)) = _
  rw [swapCoordinates_symm_single]

theorem directionA_swapGeometry (g : RoadGeometry f) :
    Roads.directionA (swapGeometry g) = Roads.directionB g := by
  simp only [Roads.directionA, Roads.directionB, swapGeometry_frame_symm,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rfl

theorem directionB_swapGeometry (g : RoadGeometry f) :
    Roads.directionB (swapGeometry g) = Roads.directionA g := by
  simp only [Roads.directionA, Roads.directionB, swapGeometry_frame_symm,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rfl

theorem norm_swapGeometry_frame (g : RoadGeometry f) (x : Plane) :
    ‖(swapGeometry g).frame x‖ = ‖g.frame x‖ :=
  norm_swapCoordinates (g.frame x)

/-! ### Run data for one direction -/

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ} (I : Run P p S)

/-- The geometry of direction `o`: the improved family runs along `directionA`
and the walls along `directionB` of this geometry. -/
def geometry (o : Fin 2) : RoadGeometry I.f :=
  if o = 0 then I.plan.g else swapGeometry I.plan.g

/-- The slope `s` of the run, as a real number. -/
def slope : ℝ := (I.plan.g.s : ℝ)

/-- The input road rule of the improved family. -/
def improvedRule (o : Fin 2) : Config × (I.U.Index → I.U.Sample) → ParametrizedWalk :=
  if o = 0 then I.roads.2.1.rule else I.roads.2.2.rule

/-- The input road rule of the wall family. -/
def wallRule (o : Fin 2) : Config × (I.U.Index → I.U.Sample) → ParametrizedWalk :=
  if o = 0 then I.roads.2.2.rule else I.roads.2.1.rule

/-- Microscopic period of the improved family (`n • directionA (geometry o)`). -/
def improvedPeriod (o : Fin 2) : ℤ × ℤ := I.periods o

/-- Microscopic period of the wall family (`n • directionB (geometry o)`). -/
def wallPeriod (o : Fin 2) : ℤ × ℤ := I.periods o.rev

/-- The lattice displacement of one phase unit `1/m` along the walls. -/
def phaseStep (o : Fin 2) : ℤ × ℤ :=
  ((wallPeriod I o).1 / ((I.plan.phaseSize : ℕ) : ℤ),
    (wallPeriod I o).2 / ((I.plan.phaseSize : ℕ) : ℤ))

/-- The numerator of `s` over the phase denominator, `s = sNumerator / m`. -/
def sNumerator : ℤ := ⌊I.plan.g.s * ((I.plan.phaseSize : ℕ) : ℚ)⌋

/-- The canonical transverse coordinate `z` in direction `o`. -/
def transverse (o : Fin 2) : Plane → ℝ :=
  transverseCoordinate (slopedFrame (geometry I o)) 1 (slope I)

/-! ### World keys, positions and copies -/

abbrev Copy := RoadCopy I.periods I.plan.phaseSize

/-- The position class of a road of family `k` with nominal origin `z`. -/
def position (k : Fin 2) (z : ℤ × ℤ) :
    RoadPosition (I.periods 0) ⊕ RoadPosition (I.periods 1) :=
  if k = 0 then Sum.inl (QuotientAddGroup.mk z) else Sum.inr (QuotientAddGroup.mk z)

/-- The primary world. -/
def primaryWorld : WorldKey := (WorldKind.primary, 0)

/-- The completion generating the common primary baseline. -/
def primaryBaselineWorld : WorldKey := (WorldKind.primaryBaseline, 0)

/-- The completion generating the common spare baseline. -/
def spareBaselineWorld : WorldKey := (WorldKind.spareBaseline, 0)

/-- The joint world of the incoming (`side = 0`) or outgoing (`side = 1`)
transition indexed by `k`, with its translated start. -/
def transitionWorld (o side : Fin 2) (k : ℤ) : WorldKey :=
  Gauges.transitionWorld I o side k

/-- The physical copy of the common primary baseline. -/
def baselineCopy (o : Fin 2) : Copy I :=
  ((primaryBaselineWorld, 0, RoadKind.primary), position I o 0)

/-- The nominal origin of the spare baseline: the transverse offset `10 s` along the walls. -/
def spareOrigin (o : Fin 2) : ℤ × ℤ := (10 * sNumerator I) • phaseStep I o

/-- The physical copy of the common spare baseline. -/
def spareCopy (o : Fin 2) : Copy I :=
  ((spareBaselineWorld, 0, RoadKind.spare), position I o (spareOrigin I o))

/-- The physical copy of wall `j` in world `w`. -/
def wallCopy (o : Fin 2) (w : WorldKey) (j : ℤ) : Copy I :=
  ((w, 0, RoadKind.wall), position I o.rev (j • improvedPeriod I o))

/-! ### Deterministic retained edge sets -/

/-- The narrow tube `|z| ≤ s` of the primary baseline. -/
def baselineTube (o : Fin 2) : Set Edge :=
  retainedBand (transverse I o) (I.n : ℝ) (-(slope I)) (slope I)

/-- The narrow tube `9s ≤ z ≤ 11s` of the spare baseline. -/
def spareTube (o : Fin 2) : Set Edge := spareBand (transverse I o) (I.n : ℝ) (slope I) (slope I)

/-- The retained primary band `T_p = {|z| ≤ 3s}`. -/
def primaryRetained (o : Fin 2) : Set Edge := primaryBand (transverse I o) (I.n : ℝ) (slope I)

/-- The retained transition band `T_t = {-3s ≤ z ≤ 13s}`. -/
def transitionRetained (o : Fin 2) : Set Edge := transitionBand (transverse I o) (I.n : ℝ) (slope I)

/-! ### Physical roads on the common world -/

/-- The common primary baseline: the improved rule on the actual weights in its
narrow tube, its own private exterior and its own seeds.
The same path, with the same inputs, is inserted in every world that uses it. -/
def baselineRoad (o : Fin 2) (ω : I.Ω) : ParametrizedWalk :=
  improvedRule I o (World.environment (baselineTube I o) primaryBaselineWorld ω,
    World.seeds (baselineCopy I o) ω)

/-- The common spare baseline, at transverse offset `10 s`. -/
def spareRoad (o : Fin 2) (ω : I.Ω) : ParametrizedWalk :=
  P1.translateRoad (improvedRule I o
    (World.input (spareTube I o) spareBaselineWorld (spareCopy I o) (spareOrigin I o) ω))
    (spareOrigin I o)

/-- The relative phase `φ_j = wallPhase/m` of wall `j` in world `w`, stored at a site
of that world (no phase is shared by all slots). -/
def wallPhase (o : Fin 2) (w : WorldKey) (j : ℤ) (ω : I.Ω) : Fin (I.plan.phaseSize : ℕ) :=
  World.phases w ω (j • improvedPeriod I o)

/-- The lattice translation of wall `j`: its origin `jA` plus `φ_j B`. -/
def wallShift (o : Fin 2) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ℤ × ℤ :=
  j • improvedPeriod I o + ((wallPhase I o w j ω : ℕ) : ℤ) • phaseStep I o

/-- The absolute height offset `θ_j = js + φ_j` of wall `j` (improvement:worlds:eq1). -/
def wallOffset (o : Fin 2) (w : WorldKey) (j : ℤ) (ω : I.Ω) : ℝ :=
  (j : ℝ) * (slope I) + ((wallPhase I o w j ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)

/-- Wall `j` of world `w` retaining the actual weights on `T`: the wall rule on the
translated world input, translated back (`World.road` with a phase-dependent shift). -/
def wall (o : Fin 2) (w : WorldKey) (T : Set Edge) (j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  P1.translateRoad (wallRule I o (World.input T w (wallCopy I o w j) (wallShift I o w j ω) ω))
    (wallShift I o w j ω)

/-- The environment of the primary world: actual weights on `T_p`, the primary
world's exterior elsewhere. -/
def primaryEnvironment (o : Fin 2) (ω : I.Ω) : Config :=
  World.environment (primaryRetained I o) primaryWorld ω

/-- The environment of a transition world: actual weights on `T_t`. -/
def transitionEnvironment (o side : Fin 2) (k : ℤ) (ω : I.Ω) : Config :=
  World.environment (transitionRetained I o) (transitionWorld I o side k) ω

/-- Wall `j` of the primary world. -/
def primaryWall (o : Fin 2) (j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  wall I o primaryWorld (primaryRetained I o) j ω

/-- Wall `j` of the transition world `(o, side, k)`. -/
def transitionWall (o side : Fin 2) (k j : ℤ) (ω : I.Ω) : ParametrizedWalk :=
  wall I o (transitionWorld I o side k) (transitionRetained I o) j ω

end AhlbergHoffman.Strict.R415.Recipes.Primary
