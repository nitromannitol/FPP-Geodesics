/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CompletedWorldShift
public import AhlbergHoffman.Strict.R415.Integrator.JointTranslation
import Mathlib.Tactic

/-! # The completed lattice shift

`completedLatticeShift I w z` reads every coordinate at `completedIndex I w z`: an edge at the
translated edge with its key re-paired (`none ↔ some w` exactly when translation changes membership
of the retained set, an involution of the keys), seeds at the shifted copy and private index, phases
at the translated position. The index map is injective, and each coordinate is read at a coordinate
of the same law, so the product law is preserved (`measurePreserving_completedLatticeShift'`, the
argument of `Integrator.measurePreserving_phaseSiteShift`). In the environment of world `w` the
re-pairing exactly undoes the change of membership (`environment_completedLatticeShift'`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- On one edge the key re-pairing is an involution. -/
theorem completedWeightKey_involutive (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) (e : Edge) :
    Function.Involutive (completedWeightKey T w z e) := by
  intro k
  by_cases hC : (e ∈ T ↔ Bridge.edgeShift z e ∈ T)
  · simp only [completedWeightKey, eq_true hC, ↓reduceIte]
  · simp only [completedWeightKey, eq_false hC, ↓reduceIte]
    by_cases h1 : k = none
    · subst h1
      simp
    · by_cases h2 : k = some w
      · subst h2
        simp
      · simp [h1, h2]

/-- The coordinate read by the completed lattice shift. -/
def completedIndex (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) : I.Coord → I.Coord
  | .inl (k, e) => .inl (completedWeightKey (Gauges.retained I w) w z e k, Bridge.edgeShift z e)
  | .inr (.inl (r, i)) => .inr (.inl (Output.copyShift Output.KeyShift.fixed z r, I.U.shift z i))
  | .inr (.inr (v, x)) => .inr (.inr (Output.KeyShift.fixed.act z v, x + z))

/-- The (trivial) identification of the sample spaces of a coordinate and the one it reads. -/
def completedCast (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) (i : I.Coord) :
    Sample I.U (completedIndex I w z i) ≃ᵐ Sample I.U i := by
  rcases i with q | q | q <;> exact MeasurableEquiv.refl _

theorem completedLatticeShift_eq (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) :
    completedLatticeShift I w z =
      fun ω i => completedCast I w z i (ω (completedIndex I w z i)) := by
  funext ω i
  rcases i with ⟨k, e⟩ | ⟨r, j⟩ | ⟨v, x⟩ <;> rfl

theorem completedIndex_injective (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) :
    Function.Injective (completedIndex I w z) := by
  rintro (⟨k, e⟩ | ⟨r, j⟩ | ⟨v, x⟩) (⟨k', e'⟩ | ⟨r', j'⟩ | ⟨v', x'⟩) h <;>
    simp only [completedIndex, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at h ⊢
  · obtain ⟨h1, h2⟩ := h
    have he : e = e' := (Bridge.edgeShift z).injective h2
    subst he
    exact ⟨(completedWeightKey_involutive _ w z e).injective h1, rfl⟩
  · obtain ⟨h1, h2⟩ := h
    exact ⟨(Output.copyShift Output.KeyShift.fixed z).injective h1, (I.U.shift z).injective h2⟩
  · obtain ⟨h1, h2⟩ := h
    exact ⟨(Output.KeyShift.fixed.act z).injective h1, add_right_cancel h2⟩

/-- **The completed lattice shift preserves the law.** -/
theorem measurePreserving_completedLatticeShift' {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) :
    MeasurePreserving (completedLatticeShift I w z) (I.Q F) (I.Q F) := by
  rw [completedLatticeShift_eq]
  have hm (i : I.Coord) :
      Measurable (fun ω : I.Ω => completedCast I w z i (ω (completedIndex I w z i))) :=
    (completedCast I w z i).measurable.comp (measurable_pi_apply _)
  have hi := (iIndepFun_infinitePi
    (P := World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    (X := fun _ x => x) (fun _ => measurable_id)).precomp (completedIndex_injective I w z)
  have hc := hi.comp (fun i => completedCast I w z i) (fun i => (completedCast I w z i).measurable)
  refine ⟨measurable_pi_iff.mpr hm, ?_⟩
  have he : (I.Q F).map (fun ω i => completedCast I w z i (ω (completedIndex I w z i))) =
      Measure.infinitePi
        (fun i => (I.Q F).map (fun ω => completedCast I w z i (ω (completedIndex I w z i)))) :=
    hc.map_fun_eq_infinitePi_map hm
  rw [he]
  change Measure.infinitePi _ = Measure.infinitePi _
  congr 1
  funext i
  rcases i with ⟨k, e⟩ | ⟨r, j⟩ | ⟨v, x⟩
  · change (I.Q F).map (fun ω => ω (.inl (completedWeightKey (Gauges.retained I w) w z e k,
      Bridge.edgeShift z e))) = World.coordinateLaw I.U I.periods I.plan.phaseSize F (.inl (k, e))
    exact Measure.infinitePi_map_eval _ _
  · change (I.Q F).map (fun ω => ω (.inr (.inl (Output.copyShift Output.KeyShift.fixed z r,
      I.U.shift z j)))) = I.U.law j
    rw [show (I.Q F).map (fun ω => ω (.inr (.inl (Output.copyShift Output.KeyShift.fixed z r,
        I.U.shift z j)))) = I.U.law (I.U.shift z j) from Measure.infinitePi_map_eval _ _]
    exact I.U.law_shift z j
  · change (I.Q F).map (fun ω => ω (.inr (.inr (Output.KeyShift.fixed.act z v, x + z)))) =
      World.phaseLaw I.plan.phaseSize
    exact Measure.infinitePi_map_eval _ _

/-- The re-pairing of the key of world `w`'s environment coordinate. -/
theorem completedWeightKey_environment (T : Set Edge) (w : WorldKey) (z : ℤ × ℤ) (e : Edge) :
    completedWeightKey T w z e (if e ∈ T then none else some w) =
      if Bridge.edgeShift z e ∈ T then none else some w := by
  by_cases he : e ∈ T <;> by_cases he' : Bridge.edgeShift z e ∈ T <;>
    simp [completedWeightKey, he, he']

/-- **The environment under the completed lattice shift** is the shifted environment. -/
theorem environment_completedLatticeShift' (I : Run P p S) (w : WorldKey) (z : ℤ × ℤ) (ω : I.Ω) :
    Gauges.environment I w (completedLatticeShift I w z ω) =
      Gauges.environment I w ω ∘ Bridge.edgeShift z := by
  funext e
  change ω (.inl (completedWeightKey (Gauges.retained I w) w z e
      (if e ∈ Gauges.retained I w then none else some w), Bridge.edgeShift z e)) =
    ω (.inl (if Bridge.edgeShift z e ∈ Gauges.retained I w then none else some w,
      Bridge.edgeShift z e))
  rw [completedWeightKey_environment]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
