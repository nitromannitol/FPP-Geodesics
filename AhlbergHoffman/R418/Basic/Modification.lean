/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.R418.Basic.Family

/-!
# Covariant modifications

The API asks for measurable families and cocycles that are covariant at *every* point. Objects
built pathwise (in the `trap` lemma: "take Borel versions and a countable intersection of their
agreement events under lattice shifts") are a priori only almost everywhere measurable and almost
everywhere covariant. The set where a measurable version is covariant is measurable and exactly
invariant under the action, so redefining the version off it by a covariant default (straight rays,
the zero cocycle) gives an everywhere covariant modification.

* `AhlbergHoffman.R418.IsStationaryExtension.exists_covariant_family`
* `AhlbergHoffman.R418.IsStationaryExtension.exists_covariant_cocycle`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418.IsStationaryExtension

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}

/-- **Covariant modification of a family of paths.** An almost everywhere measurable family that
is almost everywhere covariant agrees almost everywhere with a measurable family that is covariant
at every point. -/
theorem exists_covariant_family (hE : IsStationaryExtension P Q τ π)
    {G : Ω → ℤ × ℤ → ℕ → ℤ × ℤ} (hm : ∀ x n, AEMeasurable (fun ω => G ω x n) Q)
    (hcov : ∀ z, ∀ᵐ ω ∂Q, ∀ x n, G (τ z ω) x n = G ω (x + z) n - z) :
    ∃ G' : Ω → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x n, Measurable fun ω => G' ω x n) ∧
      (∀ ω z x n, G' (τ z ω) x n = G' ω (x + z) n - z) ∧ ∀ᵐ ω ∂Q, G' ω = G ω := by
  classical
  set G₁ : Ω → ℤ × ℤ → ℕ → ℤ × ℤ := fun ω x n => (hm x n).mk _ ω with hG₁
  have hG₁m : ∀ x n, Measurable fun ω => G₁ ω x n := fun x n => (hm x n).measurable_mk
  have h1 : ∀ᵐ ω ∂Q, ∀ x n, G₁ ω x n = G ω x n :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun n => (hm x n).ae_eq_mk.symm
  set E : Set Ω := {ω | ∀ z x n, G₁ (τ z ω) x n = G₁ ω (x + z) n - z} with hEdef
  have hEm : MeasurableSet E := by
    simp only [hEdef, ofPred_forall]
    refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun x =>
      MeasurableSet.iInter fun n => measurableSet_eq_fun ((hG₁m x n).comp (hE.measurable_act z)) ?_
    exact (Measurable.of_discrete (f := fun p : ℤ × ℤ => p - z)).comp (hG₁m (x + z) n)
  have hEae : ∀ᵐ ω ∂Q, ω ∈ E := by
    refine ae_all_iff.2 fun z => ?_
    filter_upwards [hE.ae_act z h1, hcov z, h1] with ω ha hb hc x n
    rw [ha, hb, hc]
  have hEfwd : ∀ w ω, ω ∈ E → τ w ω ∈ E := by
    intro w ω hω z x n
    rw [← hE.act_add, hω, hω w (x + z) n, add_assoc x z w, sub_sub, add_comm w z]
  have hEinv : ∀ w ω, τ w ω ∈ E ↔ ω ∈ E := fun w ω =>
    ⟨fun h => by simpa only [hE.act_neg_act] using hEfwd (-w) _ h, hEfwd w ω⟩
  refine ⟨fun ω x n => if ω ∈ E then G₁ ω x n else x + ((n : ℤ), 0), fun x n => ?_, ?_, ?_⟩
  · exact Measurable.ite hEm (hG₁m x n) measurable_const
  · intro ω z x n
    by_cases hω : ω ∈ E
    · simp only [hEinv, hω, ite_true]
      exact hω z x n
    · simp only [hEinv, hω, ite_false]
      abel
  · filter_upwards [hEae, h1] with ω hω h
    funext x n
    simp only [hω, ite_true, h]

/-- **Covariant modification of a cocycle.** An almost everywhere measurable cocycle that is almost
everywhere covariant agrees almost everywhere with a measurable cocycle that is covariant at every
point. -/
theorem exists_covariant_cocycle (hE : IsStationaryExtension P Q τ π)
    {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ} (hm : ∀ x y, AEMeasurable (fun ω => b ω x y) Q)
    (hcov : ∀ z, ∀ᵐ ω ∂Q, ∀ x y, b (τ z ω) x y = b ω (x + z) (y + z)) :
    ∃ b' : Ω → ℤ × ℤ → ℤ × ℤ → ℝ, (∀ x y, Measurable fun ω => b' ω x y) ∧
      (∀ ω z x y, b' (τ z ω) x y = b' ω (x + z) (y + z)) ∧ ∀ᵐ ω ∂Q, b' ω = b ω := by
  classical
  set b₁ : Ω → ℤ × ℤ → ℤ × ℤ → ℝ := fun ω x y => (hm x y).mk _ ω with hb₁
  have hb₁m : ∀ x y, Measurable fun ω => b₁ ω x y := fun x y => (hm x y).measurable_mk
  have h1 : ∀ᵐ ω ∂Q, ∀ x y, b₁ ω x y = b ω x y :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun y => (hm x y).ae_eq_mk.symm
  set E : Set Ω := {ω | ∀ z x y, b₁ (τ z ω) x y = b₁ ω (x + z) (y + z)} with hEdef
  have hEm : MeasurableSet E := by
    simp only [hEdef, ofPred_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun x => MeasurableSet.iInter
      fun y => measurableSet_eq_fun ((hb₁m x y).comp (hE.measurable_act z)) (hb₁m _ _)
  have hEae : ∀ᵐ ω ∂Q, ω ∈ E := by
    refine ae_all_iff.2 fun z => ?_
    filter_upwards [hE.ae_act z h1, hcov z, h1] with ω ha hb hc x y
    rw [ha, hb, hc]
  have hEfwd : ∀ w ω, ω ∈ E → τ w ω ∈ E := by
    intro w ω hω z x y
    rw [← hE.act_add, hω, hω w (x + z) (y + z), add_assoc, add_assoc]
  have hEinv : ∀ w ω, τ w ω ∈ E ↔ ω ∈ E := fun w ω =>
    ⟨fun h => by simpa only [hE.act_neg_act] using hEfwd (-w) _ h, hEfwd w ω⟩
  refine ⟨fun ω x y => if ω ∈ E then b₁ ω x y else 0, fun x y => ?_, ?_, ?_⟩
  · exact Measurable.ite hEm (hb₁m x y) measurable_const
  · intro ω z x y
    by_cases hω : ω ∈ E
    · simp only [hEinv, hω, ite_true]
      exact hω z x y
    · simp only [hEinv, hω, ite_false]
  · filter_upwards [hEae, h1] with ω hω h
    funext x y
    simp only [hω, ite_true, h]

end AhlbergHoffman.R418.IsStationaryExtension
