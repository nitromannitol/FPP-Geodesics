/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Gauges
public import AhlbergHoffman.Strict.R415.Recipes.Output.Realization

/-! # Physical translations of the orientation-encoded world keys

The start of a
transition world translates by the physical displacement. Global primary
and baseline keys stay fixed. The orientation parity is structural and
must not change. Only the action on WORLD KEYS is encoded: spatial edge,
seed and phase-site indices still shift by the original displacement in
`Output.worldShift`. No covariance of a random field is assumed here.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

/-- The displacement in a world key that represents physical translation z. -/
def encodedDisplacement (z : ℤ × ℤ) : ℤ × ℤ := (2 * z.1, z.2)

theorem encodedDisplacement_zero : encodedDisplacement 0 = 0 := rfl

theorem encodedDisplacement_add (z z' : ℤ × ℤ) :
    encodedDisplacement (z + z') = encodedDisplacement z + encodedDisplacement z' := by
  apply Prod.ext
  · change 2 * (z.1 + z'.1) = 2 * z.1 + 2 * z'.1
    ring
  · rfl

/-- `ofKinds` for the shared orientation-encoded keys. Physical position
classes and spatial private indices still translate by z, not by this encoding. -/
def KeyShift.ofEncodedKinds (T : Set WorldKind) [DecidablePred (· ∈ T)] : KeyShift where
  act z := (KeyShift.ofKinds T).act (encodedDisplacement z)
  act_zero w := by rw [encodedDisplacement_zero]; exact (KeyShift.ofKinds T).act_zero w
  act_add z z' w := by
    rw [encodedDisplacement_add]
    exact (KeyShift.ofKinds T).act_add _ _ w

theorem KeyShift.ofEncodedKinds_worldKey (T : Set WorldKind) [DecidablePred (· ∈ T)]
    (kind : WorldKind) (o : Fin 2) (x z : ℤ × ℤ) :
    (KeyShift.ofEncodedKinds T).act z (Gauges.worldKey kind o x) =
      if kind ∈ T then Gauges.worldKey kind o (x + z) else Gauges.worldKey kind o x := by
  by_cases h : kind ∈ T
  · simp only [KeyShift.ofEncodedKinds, KeyShift.ofKinds, Gauges.worldKey,
      h, ite_true, encodedDisplacement, Equiv.coe_fn_mk]
    congr 1
    apply Prod.ext
    · change 2 * x.1 + (o.val : ℤ) + 2 * z.1 = 2 * (x.1 + z.1) + (o.val : ℤ)
      ring
    · rfl
  · simp only [KeyShift.ofEncodedKinds, KeyShift.ofKinds, Gauges.worldKey,
      h, ite_false, Equiv.coe_fn_mk]

/-- Translate incoming/outgoing starts; keep all primary, baseline and access
worlds global. Access tests use the global access world and absolute road positions. -/
def transitionKeyShift : KeyShift :=
  KeyShift.ofEncodedKinds {WorldKind.incoming, WorldKind.outgoing}

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Integrator.Schedule μ}

theorem transitionKeyShift_transitionWorld (I : Integrator.Run P p S)
    (o side : Fin 2) (k l : ℤ) :
    transitionKeyShift.act (l • I.periods o) (Gauges.transitionWorld I o side k) =
      Gauges.transitionWorld I o side (k + l) := by
  unfold transitionKeyShift Gauges.transitionWorld
  rw [KeyShift.ofEncodedKinds_worldKey]
  have h : (if side = 0 then WorldKind.incoming else WorldKind.outgoing) ∈
      ({WorldKind.incoming, WorldKind.outgoing} : Set WorldKind) := by
    split_ifs <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  simp only [h, ite_true, add_zsmul]

theorem transitionKeyShift_global (kind : WorldKind)
    (h : kind ∉ ({WorldKind.incoming, WorldKind.outgoing} : Set WorldKind))
    (o : Fin 2) (x z : ℤ × ℤ) :
    transitionKeyShift.act z (Gauges.worldKey kind o x) = Gauges.worldKey kind o x := by
  unfold transitionKeyShift
  simp only [KeyShift.ofEncodedKinds_worldKey, h, ite_false]

/-- The physical slot shift depends on the output direction, since its two
microscopic periods differ. -/
def slotShift (I : Integrator.Run P p S) (o : Fin 2) (k : ℤ) : I.Ω → I.Ω :=
  worldShift I.U I.periods I.plan.phaseSize transitionKeyShift (k • I.periods o)

theorem measurePreserving_slotShift {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (I : Integrator.Run P p S) (o : Fin 2) (k : ℤ) :
    MeasurePreserving (slotShift I o k) (I.Q F) (I.Q F) :=
  measurePreserving_worldShift I.U I.periods I.plan.phaseSize F hPF transitionKeyShift (k • I.periods o)

theorem weights_slotShift (I : Integrator.Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    World.weights (slotShift I o k ω) = Shape.shift (k • I.periods o) (World.weights ω) := by
  funext e
  simp only [slotShift, weights_worldShift, Function.comp_apply, Shape.shift_apply]

end AhlbergHoffman.Strict.R415.Recipes.Output
