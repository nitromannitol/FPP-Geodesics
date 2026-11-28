/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionGeometry
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.WorldKeys
import Mathlib.Tactic

/-! # The slot shift on world environments, seeds and walls

`θ = slotShift I o k` translates every coordinate by `δ = k • I.periods o` and the transition world keys
by `κ = transitionKeyShift.act δ`. Every retained region depends only on the transverse mesh
coordinate, which `δ` does not change, so the environment of world `w` after the shift is the shifted
environment of `κ w` (`environment_slotShift`); seeds and phases move with their copies. A wall of an
orientation-`o` world is transverse to `δ`, so its input after the shift is wall `j + k`'s input of `κ w`
and the two walls differ by the translation `δ` (`wall_slotShift_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The transition-kind test of the key shift. -/
abbrev transKinds : Set WorldKind := {WorldKind.incoming, WorldKind.outgoing}

theorem worldKey_of_orientation (w : WorldKey) {o : Fin 2} (hw : Gauges.orientation w = o) :
    w = Gauges.worldKey w.1 o (Gauges.origin w) := by
  obtain ⟨kind, a, b⟩ := w
  have ho : ((a % 2).toNat : ℕ) = o.val := by
    have := congrArg Fin.val hw
    simpa only [Gauges.orientation] using this
  have hmod : a % 2 = (o.val : ℤ) := by
    have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num)
    rw [← ho, Int.toNat_of_nonneg h0]
  simp only [Gauges.worldKey, Gauges.origin, Prod.mk.injEq, true_and, and_true]
  omega

theorem keyShift_worldKey (kind : WorldKind) (o : Fin 2) (x z : ℤ × ℤ) :
    transitionKeyShift.act z (Gauges.worldKey kind o x) =
      Gauges.worldKey kind o (if kind ∈ transKinds then x + z else x) := by
  unfold transitionKeyShift
  rw [KeyShift.ofEncodedKinds_worldKey]
  split_ifs <;> rfl

theorem meshPoint_general (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (q : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o z) q =
      (slabCoord I o (q - toPlane z), transCoord I o (q - toPlane z)) := by
  rw [meshPoint_shiftKey]
  exact meshPoint_zero_key I kind o _

/-- The mesh point of the shifted key at the shifted point has the same transverse coordinate. -/
theorem meshPoint_snd_keyShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k : ℤ)
    (q : Plane) :
    (Gauges.meshPoint I (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x))
      (q + toPlane (k • I.periods o))).2 = (Gauges.meshPoint I (Gauges.worldKey kind o x) q).2 := by
  rw [keyShift_worldKey, meshPoint_general, meshPoint_general]
  simp only
  split_ifs with hk
  · rw [R418.toPlane_add]
    congr 1
    abel
  · rw [show q + toPlane (k • I.periods o) - toPlane x = (q - toPlane x) + toPlane (k • I.periods o)
      by abel, transCoord_add, R418.toPlane_zsmul, transCoord_smul, transCoord_periods, mul_zero,
      add_zero]

theorem retainedRegion_keyShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k : ℤ)
    (q : Plane) :
    q + toPlane (k • I.periods o) ∈
        Gauges.retainedRegion I (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)) ↔
      q ∈ Gauges.retainedRegion I (Gauges.worldKey kind o x) := by
  have hkind : (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)).1 = kind := by
    rw [keyShift_worldKey]; rfl
  have hm := meshPoint_snd_keyShift I kind o x k q
  simp only [Gauges.retainedRegion, hkind]
  have hk0 : (Gauges.worldKey kind o x).1 = kind := rfl
  rw [hk0]
  split_ifs <;> simp only [Set.mem_ofPred_eq, hm, Set.mem_univ]

theorem retained_keyShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k : ℤ)
    (e : Edge) :
    Bridge.edgeShift (k • I.periods o) e ∈
        Gauges.retained I (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)) ↔
      e ∈ Gauges.retained I (Gauges.worldKey kind o x) := by
  set δ := k • I.periods o
  have hreg (y : ℤ × ℤ) := retainedRegion_keyShift I kind o x k (toPlane y)
  constructor
  · intro h y y' hyy
    have h2 := h (y + δ) (y' + δ) (by rw [Bridge.coe_edgeShift, hyy]; rfl)
    rw [R418.toPlane_add, R418.toPlane_add, hreg, hreg] at h2
    exact h2
  · intro h y y' hyy
    have hm : e.1 = s(y - δ, y' - δ) := by
      have h3 : Sym2.map (· + δ) e.1 = s(y, y') := by rw [← Bridge.coe_edgeShift]; exact hyy
      have hinj : Function.Injective (· + δ : ℤ × ℤ → ℤ × ℤ) := add_left_injective δ
      have h4 : Sym2.map (· + δ) s(y - δ, y' - δ) = s(y, y') := by
        simp only [Sym2.map_mk, sub_add_cancel]
      exact Sym2.map.injective hinj (h3.trans h4.symm)
    have h2 := h (y - δ) (y' - δ) hm
    rw [← hreg, ← hreg, ← R418.toPlane_add, ← R418.toPlane_add, sub_add_cancel, sub_add_cancel] at h2
    exact h2

theorem environment_exterior {U : PrivateField} {d : Fin 2 → ℤ × ℤ} {m : ℕ+} (T : Set Edge)
    (w : WorldKey) (ω : World U d m) {e : Edge} (he : e ∉ T) :
    World.environment T w ω e = ω (.inl (some w, e)) := by
  change ω (.inl (if e ∈ T then none else some w, e)) = ω (.inl (some w, e))
  rw [ite_eq_right_of_eq_false _ _ (eq_false he)]

/-- **The environment of world `w` after the slot shift is the shifted environment of `κ w`.** -/
theorem environment_slotShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k : ℤ)
    (ω : I.Ω) :
    World.environment (Gauges.retained I (Gauges.worldKey kind o x)) (Gauges.worldKey kind o x)
        (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (World.environment
        (Gauges.retained I (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)))
        (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)) ω) := by
  funext e
  rw [Shape.shift_apply_apply]
  have hr := retained_keyShift I kind o x k e
  by_cases he : e ∈ Gauges.retained I (Gauges.worldKey kind o x)
  · have he' := hr.mpr he
    rw [World.environment_retained _ _ _ he, World.environment_retained _ _ _ he']
    rfl
  · have he' : Bridge.edgeShift (k • I.periods o) e ∉
        Gauges.retained I (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)) :=
      fun h => he (hr.mp h)
    rw [environment_exterior _ _ _ he, environment_exterior _ _ _ he']
    rfl

theorem seeds_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (r : RoadCopy I.periods I.plan.phaseSize)
    (ω : I.Ω) :
    World.seeds r (slotShift I o k ω) =
      Roads.privateShift I.U (k • I.periods o)
        (World.seeds (copyShift transitionKeyShift (k • I.periods o) r) ω) := rfl

theorem phase_slotShift_wall (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k j : ℤ)
    (ω : I.Ω) :
    Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) (slotShift I o k ω) =
      Gauges.phase I (Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o)
        (Gauges.worldKey kind o x)) (j + k)) ω := by
  set w' := transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)
  have hw1 : (Gauges.wallCopy I (Gauges.worldKey kind o x) j).1.2.2 = RoadKind.wall := rfl
  have hw2 : (Gauges.wallCopy I w' (j + k)).1.2.2 = RoadKind.wall := rfl
  have h1 : Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) (slotShift I o k ω) =
      ω (.inr (.inr (w', Gauges.copyOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) +
        k • I.periods o))) := by
    simp only [Gauges.phase, hw1, ite_true]
    rfl
  have h2 : Gauges.phase I (Gauges.wallCopy I w' (j + k)) ω =
      ω (.inr (.inr (w', Gauges.copyOrigin I (Gauges.wallCopy I w' (j + k))))) := by
    simp only [Gauges.phase, hw2, ite_true]
    rfl
  have ho' : Gauges.orientation w' = o := by
    simp only [w', keyShift_worldKey, Gauges.orientation_worldKey]
  rw [h1, h2, copyOrigin_wallCopy, copyOrigin_wallCopy, Gauges.orientation_worldKey, ho', add_zsmul]

theorem copyShift_seedCopy_wall (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k j : ℤ)
    (z : ℤ × ℤ) :
    copyShift transitionKeyShift (k • I.periods o)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o x) j) z) =
      Gauges.seedCopy I (Gauges.wallCopy I (transitionKeyShift.act (k • I.periods o)
        (Gauges.worldKey kind o x)) (j + k)) (z + k • I.periods o) := by
  rw [keyShift_worldKey]
  have ho := Gauges.orientation_worldKey kind o x
  have ho' := Gauges.orientation_worldKey kind o (if kind ∈ transKinds then x + k • I.periods o else x)
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · simp only [Gauges.seedCopy, Gauges.wallCopy, ho, ho', ite_true, copyShift, positionShift,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_addRight,
      Equiv.coe_refl, id_eq, keyShift_worldKey, QuotientAddGroup.mk_add]
  · have h1 : Gauges.orientation (Gauges.worldKey kind 1 x) ≠ 0 := by rw [ho]; decide
    have h1' : Gauges.orientation (Gauges.worldKey kind 1
        (if kind ∈ transKinds then x + k • I.periods 1 else x)) ≠ 0 := by rw [ho']; decide
    simp only [Gauges.seedCopy, Gauges.wallCopy, h1, h1', ite_false, copyShift, positionShift,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_addRight,
      Equiv.coe_refl, id_eq, keyShift_worldKey, QuotientAddGroup.mk_add]

theorem wallPhaseOrigin_keyShift (I : Run P p S) (kind : WorldKind) (o : Fin 2) (x : ℤ × ℤ) (k j : ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) :
    wallPhaseOrigin I (Gauges.worldKey kind o x) j b + k • I.periods o =
      wallPhaseOrigin I (transitionKeyShift.act (k • I.periods o) (Gauges.worldKey kind o x)) (j + k) b := by
  rw [keyShift_worldKey]
  simp only [wallPhaseOrigin, nominalOrigin_wallCopy, copyOrientation_wallCopy,
    Gauges.orientation_worldKey, add_zsmul]
  abel

/-- **A wall of an orientation-`o` world after the slot shift.** -/
theorem wall_slotShift_eq (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j : ℤ) (ω : I.Ω) :
    Links.wall I w j (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k) ω)
        (-(k • I.periods o)) := by
  rw [worldKey_of_orientation w hw]
  set x := Gauges.origin w
  set kind := w.1
  set δ := k • I.periods o
  unfold Links.wall Gauges.road
  rw [phase_slotShift_wall]
  set b := Gauges.phase I (Gauges.wallCopy I (transitionKeyShift.act δ (Gauges.worldKey kind o x))
    (j + k)) ω
  rw [roadAtPhase_wall_eq', keyShift_worldKey, roadAtPhase_wall_eq', ← keyShift_worldKey]
  simp only [World.road, World.input]
  rw [environment_slotShift, seeds_slotShift, copyShift_seedCopy_wall, P1.translateRoad_add]
  have hz := wallPhaseOrigin_keyShift I kind o x k j b
  rw [← hz]
  have hin : Roads.inputShift I.U (wallPhaseOrigin I (Gauges.worldKey kind o x) j b)
      (Shape.shift δ (World.environment (Gauges.retained I (transitionKeyShift.act δ
        (Gauges.worldKey kind o x))) (transitionKeyShift.act δ (Gauges.worldKey kind o x)) ω),
        Roads.privateShift I.U δ (World.seeds (Gauges.seedCopy I (Gauges.wallCopy I
          (transitionKeyShift.act δ (Gauges.worldKey kind o x)) (j + k))
          (wallPhaseOrigin I (Gauges.worldKey kind o x) j b + δ)) ω)) =
      Roads.inputShift I.U (wallPhaseOrigin I (Gauges.worldKey kind o x) j b + δ)
        (World.environment (Gauges.retained I (transitionKeyShift.act δ (Gauges.worldKey kind o x)))
          (transitionKeyShift.act δ (Gauges.worldKey kind o x)) ω,
          World.seeds (Gauges.seedCopy I (Gauges.wallCopy I
            (transitionKeyShift.act δ (Gauges.worldKey kind o x)) (j + k))
            (wallPhaseOrigin I (Gauges.worldKey kind o x) j b + δ)) ω) := by
    apply Prod.ext
    · change Shape.shift _ (Shape.shift δ _) = Shape.shift _ _
      rw [Shape.shift_shift, add_comm]
    · funext i
      simp only [Roads.inputShift, Roads.privateShift, Function.comp_apply]
      rw [← I.U.shift_add, add_comm δ]
  rw [hin, add_neg_cancel_right]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
