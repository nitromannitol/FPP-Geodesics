/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Covariance
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.CutPotentials

/-! # Translation of preserved completions

Both the comparison environment and the original road input are shifted
on the same world. A marginal law of the road alone is not a joint law.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- Spatial translation with every completion key fixed. -/
def fixedWorldShift (I : Run P p S) (z : ℤ × ℤ) : I.Ω → I.Ω :=
  Output.worldShift I.U I.periods I.plan.phaseSize Output.KeyShift.fixed z

theorem measurePreserving_fixedWorldShift (hPF : IsIIDWeights P F)
    (I : Run P p S) (z : ℤ × ℤ) :
    MeasurePreserving (fixedWorldShift I z) (I.Q F) (I.Q F) :=
  Output.measurePreserving_worldShift I.U I.periods I.plan.phaseSize F hPF Output.KeyShift.fixed z

/-- Edge coordinates with their scalar codomain explicit. -/
def edgeValue (I : Run P p S) (ω : I.Ω) (w : Option WorldKey) (e : Edge) : ℝ≥0 :=
  ω (.inl (w, e))

theorem edgeValue_fixedWorldShift (I : Run P p S) (z : ℤ × ℤ) (ω : I.Ω)
    (w : Option WorldKey) (e : Edge) :
    edgeValue I (fixedWorldShift I z ω) w e = edgeValue I ω w (Bridge.edgeShift z e) := by
  cases w <;> rfl

theorem environment_edgeValue (I : Run P p S) (T : Set Edge) (w : WorldKey)
    (ω : I.Ω) (e : Edge) :
    World.environment T w ω e = edgeValue I ω (if e ∈ T then none else some w) e := rfl

/-- A completion whose retained set is invariant translates together with
the original weights. The hypothesis is a deterministic set identity. -/
theorem environment_fixedWorldShift (I : Run P p S) (T : Set Edge)
    (w : WorldKey) (z : ℤ × ℤ)
    (hT : ∀ e, Bridge.edgeShift z e ∈ T ↔ e ∈ T) (ω : I.Ω) :
    World.environment T w (fixedWorldShift I z ω) = Shape.shift z (World.environment T w ω) := by
  funext e
  rw [Shape.shift_apply_apply, environment_edgeValue, environment_edgeValue,
    edgeValue_fixedWorldShift]
  by_cases he : e ∈ T
  · have hs := (hT e).mpr he
    simp only [he, hs, ite_true]
  · have hs : Bridge.edgeShift z e ∉ T := fun h => he ((hT e).mp h)
    simp only [he, hs, ite_false]

theorem copyShift_fixed_period (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) (k : ℤ) :
    Output.copyShift Output.KeyShift.fixed (k • I.periods (Gauges.copyOrientation I r)) r = r := by
  have hz (d : ℤ × ℤ) : (QuotientAddGroup.mk d : RoadPosition d) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩)
  rcases r with ⟨t, q | q⟩ <;>
    simp [Output.copyShift, Output.positionShift, Output.KeyShift.fixed,
      Gauges.copyOrientation, hz]

theorem seeds_fixedWorldShift (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (hr : Output.copyShift Output.KeyShift.fixed z r = r) (ω : I.Ω) :
    World.seeds r (fixedWorldShift I z ω) = Roads.privateShift I.U z (World.seeds r ω) := by
  funext i
  change ω (.inr (.inl (Output.copyShift Output.KeyShift.fixed z r, I.U.shift z i))) = _
  rw [hr]
  rfl

theorem inputShift_comm (I : Run P p S) (a b : ℤ × ℤ)
    (q : Config × (I.U.Index → I.U.Sample)) :
    inputShift I.U a (inputShift I.U b q) = inputShift I.U b (inputShift I.U a q) := by
  apply Prod.ext
  · change Shape.shift a (Shape.shift b q.1) = Shape.shift b (Shape.shift a q.1)
    rw [Shape.shift_shift, Shape.shift_shift, add_comm a b]
  · funext i
    change q.2 (I.U.shift b (I.U.shift a i)) = q.2 (I.U.shift a (I.U.shift b i))
    rw [← I.U.shift_add, ← I.U.shift_add, add_comm a b]

theorem input_fixedWorldShift (I : Run P p S) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z δ : ℤ × ℤ)
    (hT : ∀ e, Bridge.edgeShift δ e ∈ T ↔ e ∈ T)
    (hr : Output.copyShift Output.KeyShift.fixed δ r = r) (ω : I.Ω) :
    World.input T w r z (fixedWorldShift I δ ω) =
      inputShift I.U δ (World.input T w r z ω) := by
  unfold World.input
  rw [environment_fixedWorldShift I T w δ hT ω, seeds_fixedWorldShift I r δ hr ω]
  exact inputShift_comm I z δ (World.environment T w ω, World.seeds r ω)

/-- The original road covariance, transported jointly with its completed
environment and its private seed copy on the common world. -/
theorem ae_worldRoad_covariance (hPF : IsIIDWeights P F) (I : Run P p S)
    {d : Plane} {ρ : ℝ} (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z δ : ℤ × ℤ) (i : ℤ) (hδ : toPlane δ = (I.n : ℝ) • ((i : ℝ) • d))
    (hT : ∀ e, Bridge.edgeShift δ e ∈ T ↔ e ∈ T)
    (hr : Output.copyShift Output.KeyShift.fixed δ r = r) :
    ∀ᵐ ω ∂I.Q F, ∃ k : ℤ,
      (∀ j, (World.road R T w r z ω).1.1 (j+k) =
        (World.road R T w r z (fixedWorldShift I δ ω)).1.1 j + δ) ∧
      ∀ t : ℝ, (World.road R T w r z ω).1.2 (t+k) =
        (World.road R T w r z (fixedWorldShift I δ ω)).1.2 t + i := by
  let := I.U.sampleMeasurable
  have hm := World.measurePreserving_translated_input (U := I.U) hPF T w r z
  filter_upwards [hm.quasiMeasurePreserving.ae R.covariance] with ω hω
  let q := World.input (U := I.U) T w r z ω
  obtain ⟨k, hv, hc⟩ := hω i δ hδ
  have he : World.input (U := I.U) T w r z (fixedWorldShift I δ ω) =
      (q.1 ∘ Bridge.edgeShift δ, q.2 ∘ I.U.shift δ) := by
    simpa only [inputShift, privateShift, Shape.shift_apply, q] using
      input_fixedWorldShift I T w r z δ hT hr ω
  refine ⟨k, ?_, ?_⟩
  · intro j
    change (R.rule q).1.1 (j+k) + z =
      (R.rule (World.input T w r z (fixedWorldShift I δ ω))).1.1 j + z + δ
    rw [he, hv]
    abel
  · intro t
    change (R.rule q).1.2 (t+k) =
      (R.rule (World.input T w r z (fixedWorldShift I δ ω))).1.2 t + i
    rw [he]
    exact hc t

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
