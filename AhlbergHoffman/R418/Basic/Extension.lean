/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Statements.AssumptionA1

/-!
# Stationary extensions of the environment

The `cshape` lemma, the existence proposition (`R418/Exist`) and the `equal` lemma work on *stationary extensions* of the
environment `(Config, P)`: a space `(Ω, Q)` with an action `τ` of `ℤ²` by `Q`-preserving maps and a
measure-preserving factor map `π : Ω → Config` intertwining `τ z` with the lattice shift of
configurations.

Sign convention (as in `Bridge.edgeShift`, `Infra/MassTransport` and `R418/Back`):
`envAct z ω = ω ∘ Bridge.edgeShift z`, so `T(envAct z ω)(x, y) = T(ω)(x + z, y + z)`.

* `AhlbergHoffman.R418.envAct`: the lattice action on configurations;
* `AhlbergHoffman.R418.IsStationaryExtension`: the predicate;
* `AhlbergHoffman.R418.isStationaryExtension_self`: the environment is a stationary extension of
  itself (the extension used for environment-measurable objects).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

/-- The lattice action on configurations: `envAct z ω = ω ∘ Bridge.edgeShift z`, so that
`passageTime (envAct z ω) x y = passageTime ω (x + z) (y + z)`. -/
noncomputable abbrev envAct (z : ℤ × ℤ) : Config → Config := Shape.shift z

/-- **Stationary extension** of the environment `(Config, P)`: `τ` is an action of `ℤ²` on `Ω` by
`Q`-preserving maps, and `π : Ω → Config` is a measure-preserving factor map (`Q.map π = P`) that
intertwines `τ z` with the lattice shift `envAct z` of configurations. -/
structure IsStationaryExtension {Ω : Type*} [MeasurableSpace Ω] (P : Measure Config)
    (Q : Measure Ω) (τ : ℤ × ℤ → Ω → Ω) (π : Ω → Config) : Prop where
  measurePreserving_act : ∀ z, MeasurePreserving (τ z) Q Q
  act_zero : ∀ ω, τ 0 ω = ω
  act_add : ∀ z w ω, τ (z + w) ω = τ z (τ w ω)
  measurePreserving_factor : MeasurePreserving π Q P
  factor_act : ∀ z ω, π (τ z ω) = envAct z (π ω)

theorem passageTime_envAct (z : ℤ × ℤ) (ω : Config) (x y : ℤ × ℤ) :
    passageTime (envAct z ω) x y = passageTime ω (x + z) (y + z) :=
  Shape.passageTime_shift z ω x y

/-- The environment `(Config, P, envAct, id)` is a stationary extension of itself. -/
theorem isStationaryExtension_self {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) : IsStationaryExtension P P envAct id where
  measurePreserving_act z := Shape.measurePreserving_shift hP z
  act_zero ω := Shape.shift_zero ω
  act_add z w ω := by
    show Shape.shift (z + w) ω = Shape.shift z (Shape.shift w ω)
    rw [Shape.shift_shift, add_comm]
  measurePreserving_factor := MeasurePreserving.id P
  factor_act _ _ := rfl

theorem isStationaryExtension_self_of_assumptionA1 {P : Measure Config} (hP : AssumptionA1 P) :
    IsStationaryExtension P P envAct id := by
  obtain ⟨F, _, hiid, -, -⟩ := hP
  exact isStationaryExtension_self hiid

namespace IsStationaryExtension

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}

theorem isProbabilityMeasure [IsProbabilityMeasure P] (hE : IsStationaryExtension P Q τ π) :
    IsProbabilityMeasure Q := by
  constructor
  rw [← preimage_univ (f := π),
    hE.measurePreserving_factor.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    measure_univ]

theorem measurable_act (hE : IsStationaryExtension P Q τ π) (z : ℤ × ℤ) : Measurable (τ z) :=
  (hE.measurePreserving_act z).measurable

theorem measurable_factor (hE : IsStationaryExtension P Q τ π) : Measurable π :=
  hE.measurePreserving_factor.measurable

theorem act_neg_act (hE : IsStationaryExtension P Q τ π) (z : ℤ × ℤ) (ω : Ω) :
    τ (-z) (τ z ω) = ω := by
  rw [← hE.act_add, neg_add_cancel, hE.act_zero]

theorem act_act_neg (hE : IsStationaryExtension P Q τ π) (z : ℤ × ℤ) (ω : Ω) :
    τ z (τ (-z) ω) = ω := by
  rw [← hE.act_add, add_neg_cancel, hE.act_zero]

theorem iterate_act (hE : IsStationaryExtension P Q τ π) (z : ℤ × ℤ) (n : ℕ) (ω : Ω) :
    (τ z)^[n] ω = τ (n • z) ω := by
  induction n with
  | zero => rw [Function.iterate_zero, id_eq, zero_nsmul, hE.act_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul', hE.act_add]

theorem passageTime_factor_act (hE : IsStationaryExtension P Q τ π) (z : ℤ × ℤ) (ω : Ω)
    (x y : ℤ × ℤ) : passageTime (π (τ z ω)) x y = passageTime (π ω) (x + z) (y + z) := by
  rw [hE.factor_act, passageTime_envAct]

/-- Almost sure properties of the environment lift to the extension. -/
theorem ae_factor (hE : IsStationaryExtension P Q τ π) {p : Config → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂Q, p (π ω) :=
  hE.measurePreserving_factor.quasiMeasurePreserving.ae h

/-- Almost sure properties are preserved by each translation. -/
theorem ae_act (hE : IsStationaryExtension P Q τ π) (z : ℤ × ℤ) {p : Ω → Prop}
    (h : ∀ᵐ ω ∂Q, p ω) : ∀ᵐ ω ∂Q, p (τ z ω) :=
  (hE.measurePreserving_act z).quasiMeasurePreserving.ae h

/-- Almost sure properties hold simultaneously along all translations. -/
theorem ae_forall_act (hE : IsStationaryExtension P Q τ π) {p : Ω → Prop}
    (h : ∀ᵐ ω ∂Q, p ω) : ∀ᵐ ω ∂Q, ∀ z, p (τ z ω) :=
  ae_all_iff.2 fun z => hE.ae_act z h

end IsStationaryExtension

end AhlbergHoffman.R418
