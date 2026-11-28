/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Auxiliary
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Selection_RecordInterval

/-! # First-cut costs to the two occurrences of a selected meeting

These are pure measurable
computations on records; a tracked subset is not given a probability law.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open Roads

theorem measurable_firstCutCost {Ω : Type*} [MeasurableSpace Ω]
    (h : Plane →L[ℝ] ℝ) (env obs : Ω → Config) (ho : Measurable obs) (k l : ℝ)
    (x : Ω → P1.WindowPair ((k : ℝ)-8) (k+8) ((l : ℝ)-8) (l+8))
    (hR : Measurable (fun ω => (roadRecord (x ω).1.1 ((k : ℝ)-9) (k+9) (by linarith)).2))
    (hR' : Measurable (fun ω => (roadRecord (x ω).1.1 (k : ℝ) (k+9) (by linarith)).2))
    (hS : Measurable (fun ω => (roadRecord (x ω).1.2 ((l : ℝ)-9) (l+9) (by linarith)).2))
    (hx : ∀ ω, ∀ e ∈ (roadRecord (x ω).1.1 ((k : ℝ)-9) (k+9) (by linarith)).2,
      P1.labelWeight (env ω) e.1 = P1.labelWeight (obs ω) e.1)
    (hy : ∀ ω, ∀ e ∈ (roadRecord (x ω).1.1 (k : ℝ) (k+9) (by linarith)).2,
      P1.labelWeight (env ω) e.1 = P1.labelWeight (obs ω) e.1) :
    Measurable (fun ω => signedCost h (env ω) (x ω).1.1 (cutParameter (x ω).1.1 k)
      ((P1.canonicalWindowPair _ _ _ _ (x ω)).1 : ℝ)) := by
  let p := fun ω => P1.recordPairOfRoads
    (by linarith : (k : ℝ)-9 < k+9) (by linarith : (l : ℝ)-9 < l+9)
    (by linarith) (by linarith) (by linarith) (by linarith) (x ω)
  have hp : Measurable p := (hR.prodMk hS).subtype_mk
  let i := fun ω => (P1.canonicalRecordPair _ _ _ _ (p ω)).1
  have hi : Measurable i := measurable_fst.comp ((P1.measurable_canonicalRecordPair _ _ _ _).comp hp)
  have hel (ω : Ω) : P1.recordEligible ((k : ℝ)-8) (k+8)
      (roadRecord (x ω).1.1 ((k : ℝ)-9) (k+9) (by linarith)).2 (i ω) :=
    (P1.canonicalRecordPair_spec _ _ _ _ (p ω)).1.1
  have hm := P2.measurable_signed_cut_to_vertex_of_records h env obs ho (fun ω => (x ω).1.1)
    (by linarith : (k : ℝ)-9 < k+9) (by linarith : (k : ℝ) < k+9)
    hR hR' i hi hel hx hy
  have heq (ω : Ω) : i ω+⌊cutParameter (x ω).1.1 ((k : ℝ)-9)⌋ =
      (P1.canonicalWindowPair _ _ _ _ (x ω)).1 := by
    dsimp only [i,p]
    rw [P1.canonicalRecordPair_of_roads, sub_add_cancel]
  simp only [heq] at hm
  exact hm

theorem measurable_secondCutCost {Ω : Type*} [MeasurableSpace Ω]
    (h : Plane →L[ℝ] ℝ) (env obs : Ω → Config) (ho : Measurable obs) (k l : ℝ)
    (x : Ω → P1.WindowPair ((k : ℝ)-8) (k+8) ((l : ℝ)-8) (l+8))
    (hR : Measurable (fun ω => (roadRecord (x ω).1.1 ((k : ℝ)-9) (k+9) (by linarith)).2))
    (hS : Measurable (fun ω => (roadRecord (x ω).1.2 ((l : ℝ)-9) (l+9) (by linarith)).2))
    (hS' : Measurable (fun ω => (roadRecord (x ω).1.2 (l : ℝ) (l+9) (by linarith)).2))
    (hx : ∀ ω, ∀ e ∈ (roadRecord (x ω).1.2 ((l : ℝ)-9) (l+9) (by linarith)).2,
      P1.labelWeight (env ω) e.1 = P1.labelWeight (obs ω) e.1)
    (hy : ∀ ω, ∀ e ∈ (roadRecord (x ω).1.2 (l : ℝ) (l+9) (by linarith)).2,
      P1.labelWeight (env ω) e.1 = P1.labelWeight (obs ω) e.1) :
    Measurable (fun ω => signedCost h (env ω) (x ω).1.2 (cutParameter (x ω).1.2 l)
      ((P1.canonicalWindowPair _ _ _ _ (x ω)).2 : ℝ)) := by
  let p := fun ω => P1.recordPairOfRoads
    (by linarith : (k : ℝ)-9 < k+9) (by linarith : (l : ℝ)-9 < l+9)
    (by linarith) (by linarith) (by linarith) (by linarith) (x ω)
  have hp : Measurable p := (hR.prodMk hS).subtype_mk
  let i := fun ω => (P1.canonicalRecordPair _ _ _ _ (p ω)).2
  have hi : Measurable i := measurable_snd.comp ((P1.measurable_canonicalRecordPair _ _ _ _).comp hp)
  have hel (ω : Ω) : P1.recordEligible ((l : ℝ)-8) (l+8)
      (roadRecord (x ω).1.2 ((l : ℝ)-9) (l+9) (by linarith)).2 (i ω) :=
    (P1.canonicalRecordPair_spec _ _ _ _ (p ω)).1.2.1
  have hm := P2.measurable_signed_cut_to_vertex_of_records h env obs ho (fun ω => (x ω).1.2)
    (by linarith : (l : ℝ)-9 < l+9) (by linarith : (l : ℝ) < l+9)
    hS hS' i hi hel hx hy
  have heq (ω : Ω) : i ω+⌊cutParameter (x ω).1.2 ((l : ℝ)-9)⌋ =
      (P1.canonicalWindowPair _ _ _ _ (x ω)).2 := by
    dsimp only [i,p]
    rw [P1.canonicalRecordPair_of_roads, sub_add_cancel]
  simp only [heq] at hm
  exact hm

theorem signedCost_sub_start (h : Plane →L[ℝ] ℝ) (e : Config) (R : ParametrizedWalk)
    (a u v : ℝ) : signedCost h e R a v - signedCost h e R a u = signedCost h e R u v := by
  simp only [signedCost, map_sub]
  ring

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
