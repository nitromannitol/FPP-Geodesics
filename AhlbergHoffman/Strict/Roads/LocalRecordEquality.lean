/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.TubeGeometry
public import AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
public import AhlbergHoffman.Strict.Roads.ListSeparation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Pointwise invariance of local records when their inputs agree

The locality of the record gives
pointwise equality on every fibre of its edge/private restriction map. No almost-sure
factorization is substituted.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Roads

theorem eq_of_measurable_comap {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {c : α → β} {f : α → γ}
    (hf : Measurable[MeasurableSpace.comap c inferInstance] f)
    {x y : α} (hxy : c x = c y) : f x = f y := by
  have hs := hf (measurableSet_singleton (f x))
  obtain ⟨S, _, hS⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hx : x ∈ c ⁻¹' S := by rw [hS]; exact mem_singleton _
  have hy : y ∈ c ⁻¹' S := by change c y ∈ S; rw [← hxy]; exact hx
  rw [hS] at hy
  exact (mem_singleton_iff.mp hy).symm

theorem roadRecord_eq_of_tube_inputs_eq {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) {a b : ℝ} (hab : a ≤ b)
    (ω ω' : Config) (u u' : U.Index → U.Sample)
    (hω : ∀ e ∈ nominalTubeEdges n frame d a b, ω e = ω' e)
    (hu : ∀ i : U.Index, (1 / (n : ℝ)) • U.location i ∈ nominalTube frame d a b → u i = u' i) :
    roadRecord (R.rule (ω, u)) a b hab = roadRecord (R.rule (ω', u')) a b hab := by
  let := U.sampleMeasurable
  let E := nominalTubeEdges n frame d a b
  let J : Set U.Index := {i | (1 / (n : ℝ)) • U.location i ∈ nominalTube frame d a b}
  let c (q : Config × (U.Index → U.Sample)) :=
    ((fun e : E => q.1 e.val), fun i : J => q.2 i.val)
  let Result := (Plane × Plane) × List (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ))
  let : T1Space (List (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ))) := list_t1Space
  let : MeasurableSpace Result := borel Result
  let : BorelSpace Result := ⟨rfl⟩
  have hf : Measurable[MeasurableSpace.comap c inferInstance, borel _]
      (fun q => roadRecord (R.rule q) a b hab) := R.locality a b hab
  have hsingle : MeasurableSingletonClass Result := ⟨fun _ => isClosed_singleton.measurableSet⟩
  have hc : c (ω, u) = c (ω', u') := by
    apply Prod.ext
    · funext e
      exact hω e.val e.property
    · funext i
      exact hu i.val i.property
  exact @eq_of_measurable_comap _ _ Result _ (borel Result) hsingle _ _ hf _ _ hc

end AhlbergHoffman.Strict.Roads
