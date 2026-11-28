/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Kernel
public import AhlbergHoffman.Strict.R415.Recipes.Access.Sparse
import Mathlib.Tactic

/-! # Deterministic phase templates on the world

Compatible deterministic phase templates give the domination
`Y_z ≤ ∑_t Y_z^t` in one common coupling, only the phase arguments being overridden.
Finite templates serve selected-path estimates.

`withPhases π ω` keeps every spatial input of `ω` (all weights and private seeds) and
replaces every phase coordinate by the deterministic assignment `π`. A field that depends
on the phases only through a finite key set `K` equals its template field at any
assignment agreeing with the sample on `K`; hence it is dominated by the finite sum of its
template fields. A template field no longer depends on any phase.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- The phase coordinate of a key. -/
def phaseCoord (I : Run P p S) (k : WorldKey × (ℤ × ℤ)) : I.Coord := .inr (.inr k)

/-- The phase value of a sample at a key. -/
def phaseValue (I : Run P p S) (ω : I.Ω) (k : WorldKey × (ℤ × ℤ)) : Fin (I.plan.phaseSize : ℕ) :=
  ω (phaseCoord I k)

/-- Keep all spatial inputs and override every phase by the assignment `π`. -/
def withPhases (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) : I.Ω := fun i =>
  match i with
  | .inl e => ω (.inl e)
  | .inr (.inl r) => ω (.inr (.inl r))
  | .inr (.inr k) => π k

theorem withPhases_spatial (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) {i : I.Coord} (hi : ∀ k, i ≠ phaseCoord I k) : withPhases I π ω i = ω i := by
  rcases i with e | r | k
  · rfl
  · rfl
  · exact absurd rfl (hi k)

theorem withPhases_phase (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) (k : WorldKey × (ℤ × ℤ)) : withPhases I π ω (phaseCoord I k) = π k := rfl

theorem measurable_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) : Measurable (withPhases I π) := by
  refine measurable_pi_iff.2 fun i => ?_
  rcases i with e | r | k
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _
  · exact measurable_const

/-- `f` depends only on the coordinates in `M`. -/
def DependsOn (I : Run P p S) {β : Type*} (f : I.Ω → β) (M : Set I.Coord) : Prop :=
  ∀ x y : I.Ω, (∀ i ∈ M, x i = y i) → f x = f y

/-- The spatial coordinates (weights and private seeds). -/
def spatialSet (I : Run P p S) : Set I.Coord := {i | ∀ k, i ≠ phaseCoord I k}

/-- A field depending on spatial inputs in `M` and phases in `K` equals its template field
at every assignment agreeing with the sample on `K`. -/
theorem eq_withPhases_of_agree (I : Run P p S) {β : Type*} {f : I.Ω → β} {M : Set I.Coord}
    {K : Set (WorldKey × (ℤ × ℤ))} (hf : DependsOn I f (M ∩ spatialSet I ∪ phaseCoord I '' K))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω)
    (hπ : ∀ k ∈ K, π k = phaseValue I ω k) : f (withPhases I π ω) = f ω := by
  apply hf
  rintro i (⟨-, hi⟩ | ⟨k, hk, rfl⟩)
  · exact withPhases_spatial I π ω hi
  · rw [withPhases_phase]
    exact hπ k hk

/-- A template field depends on the spatial inputs in `M` only. -/
theorem dependsOn_withPhases (I : Run P p S) {β : Type*} {f : I.Ω → β} {M : Set I.Coord}
    {K : Set (WorldKey × (ℤ × ℤ))} (hf : DependsOn I f (M ∩ spatialSet I ∪ phaseCoord I '' K))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    DependsOn I (fun ω => f (withPhases I π ω)) (M ∩ spatialSet I) := by
  intro x y hxy
  apply hf
  rintro i (⟨hM, hi⟩ | ⟨k, hk, rfl⟩)
  · rw [withPhases_spatial I π x hi, withPhases_spatial I π y hi]
    exact hxy i ⟨hM, hi⟩
  · rfl

/-- The extension of a template on a finite key set, by the phase `0` elsewhere. -/
def extendTemplate (I : Run P p S) (K : Finset (WorldKey × (ℤ × ℤ)))
    (a : K → Fin (I.plan.phaseSize : ℕ)) : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ) :=
  fun k => if h : k ∈ K then a ⟨k, h⟩ else ⟨0, I.plan.phaseSize.pos⟩

/-- A measurable function depending only on the coordinates in `M` is measurable for the
observation of `M` (provided the world is inhabited). -/
theorem measurable_observation_of_dependsOn (I : Run P p S) {β : Type*} [MeasurableSpace β]
    {f : I.Ω → β} (hfm : Measurable f) {M : Set I.Coord} (hf : DependsOn I f M) (y₀ : I.Ω) :
    Measurable[World.observation M] f := by
  have hmerge : Measurable[World.observation M] (fun x : I.Ω => merge M x y₀) := by
    refine @measurable_pi_iff _ _ _ (World.observation M) _ _ |>.2 fun i => ?_
    by_cases hi : i ∈ M
    · simp only [merge, hi, ite_true]
      exact World.measurable_coordinate hi
    · simp only [merge, hi, ite_false]
      exact @measurable_const _ _ _ (World.observation M) _
  have heq : f = fun x => f (merge M x y₀) := by
    funext x
    apply hf
    intro i hi
    simp only [merge, hi, ite_true]
  rw [heq]
  exact hfm.comp hmerge

/-- **Template domination by a covering family** of assignments: if for every sample some
assignment of the finite family agrees with it on `K`, a nonnegative field depending on
the phases only through `K` is at most the sum of its template fields. -/
theorem le_sum_of_cover (I : Run P p S) {A : Type*} [Fintype A] {f : I.Ω → ℝ≥0}
    {M : Set I.Coord} {K : Set (WorldKey × (ℤ × ℤ))}
    (hf : DependsOn I f (M ∩ spatialSet I ∪ phaseCoord I '' K))
    (π : A → WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hcover : ∀ ω : I.Ω, ∃ a, ∀ k ∈ K, π a k = phaseValue I ω k) (ω : I.Ω) :
    f ω ≤ ∑ a, f (withPhases I (π a) ω) := by
  obtain ⟨a, ha⟩ := hcover ω
  rw [← eq_withPhases_of_agree I hf (π a) ω ha]
  exact Finset.single_le_sum (f := fun a => f (withPhases I (π a) ω)) (fun _ _ => zero_le)
    (Finset.mem_univ a)

/-- The template assignment given by values `a` on a finite index family of keys `key`;
keys outside the family get the phase `0`. The number of templates `m^{|ι|}` does not
depend on the run's lattice periods. -/
def indexedTemplate (I : Run P p S) {ι : Type*} (key : ι → WorldKey × (ℤ × ℤ))
    (a : ι → Fin (I.plan.phaseSize : ℕ)) : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ) :=
  fun k => if h : ∃ i, key i = k then a (Classical.choose h) else ⟨0, I.plan.phaseSize.pos⟩

theorem indexedTemplate_cover (I : Run P p S) {ι : Type*} (key : ι → WorldKey × (ℤ × ℤ))
    (ω : I.Ω) : ∃ a : ι → Fin (I.plan.phaseSize : ℕ),
      ∀ k ∈ Set.range key, indexedTemplate I key a k = phaseValue I ω k := by
  refine ⟨fun i => phaseValue I ω (key i), fun k hk => ?_⟩
  have h : ∃ i, key i = k := hk
  simp only [indexedTemplate, h, dite_true]
  rw [Classical.choose_spec h]

end AhlbergHoffman.Strict.R415.Recipes.Access
