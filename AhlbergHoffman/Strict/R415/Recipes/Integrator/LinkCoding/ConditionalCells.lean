/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ConditionalProjection

/-! # Intersections of spatial windows with all phases retained

The cell
coordinates are subsets of the original primitive product, not a second
probability space. Every conditioning window also retains all phases.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem observation_union (I : Run P p S) (A B : Set I.Coord) :
    World.observation (A ∪ B) = World.observation A ⊔ World.observation B :=
  P2.cellSigma_union (fun i (ω : I.Ω) => ω i) A B

theorem observation_mono (I : Run P p S) {A B : Set I.Coord} (h : A ⊆ B) :
    World.observation A ≤ World.observation B :=
  P2.cellSigma_mono (fun i (ω : I.Ω) => ω i) h

theorem independent_coordinates (I : Run P p S) :
    iIndepFun (fun i (ω : I.Ω) => ω i) (I.Q F) :=
  iIndepFun_infinitePi (P := World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    (X := fun _ x => x) (fun _ => measurable_id)

@[instance_reducible] def windowSigma (I : Run P p S) (cell : I.Coord → ℤ × ℤ)
    (J : Set (ℤ × ℤ)) : MeasurableSpace I.Ω :=
  World.observation {i | cell i ∈ J} ⊔ Fields.phaseSigma (I := I)

theorem windowSigma_eq (I : Run P p S) (cell : I.Coord → ℤ × ℤ) (J : Set (ℤ × ℤ)) :
    windowSigma I cell J = World.observation ({i | cell i ∈ J} ∪ phaseCoordinates I) :=
  (observation_union I _ _).symm

theorem windowSigma_le (I : Run P p S) (cell : I.Coord → ℤ × ℤ) (J : Set (ℤ × ℤ)) :
    windowSigma I cell J ≤ inferInstanceAs (MeasurableSpace I.Ω) :=
  sup_le (observation_le I _) (observation_le I _)

theorem windowSigma_mono (I : Run P p S) (cell : I.Coord → ℤ × ℤ)
    {J K : Set (ℤ × ℤ)} (h : J ⊆ K) : windowSigma I cell J ≤ windowSigma I cell K :=
  sup_le_sup (observation_mono I fun _ hi => h hi) le_rfl

theorem condExp_window_inter (I : Run P p S) (cell : I.Coord → ℤ × ℤ)
    (J N : Set (ℤ × ℤ)) {f : I.Ω → ℝ} (hf : Measurable[windowSigma I cell N] f)
    (hfi : Integrable f (I.Q F)) :
    (I.Q F)[f | windowSigma I cell J] =ᵐ[I.Q F]
      (I.Q F)[f | windowSigma I cell (J ∩ N)] := by
  rw [windowSigma_eq] at hf ⊢
  have h := P2.condExp_cellSigma_inter (I.Q F) (fun i (ω : I.Ω) => ω i)
    (fun i => measurable_pi_apply i) (independent_coordinates I)
    ({i | cell i ∈ J} ∪ phaseCoordinates I) ({i | cell i ∈ N} ∪ phaseCoordinates I) hf hfi
  have he : ({i | cell i ∈ J} ∪ phaseCoordinates I) ∩
      ({i | cell i ∈ N} ∪ phaseCoordinates I) = {i | cell i ∈ J ∩ N} ∪ phaseCoordinates I := by
    ext i
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    tauto
  rw [he] at h
  simpa only [windowSigma_eq, P2.cellSigma, World.observation] using h

theorem phaseProjection_eq_zero_of_disjoint (I : Run P p S) (cell : I.Coord → ℤ × ℤ)
    {J N : Set (ℤ × ℤ)} (hJN : Disjoint J N) {f : I.Ω → ℝ}
    (hf : Measurable[windowSigma I cell N] f) (hfi : Integrable f (I.Q F)) :
    phaseProjection (F := F) I (windowSigma I cell J) f =ᵐ[I.Q F] fun _ => 0 := by
  have h := condExp_window_inter I cell J N hf hfi
  rw [Set.disjoint_iff_inter_eq_empty.mp hJN] at h
  have hempty : windowSigma I cell ∅ = Fields.phaseSigma (I := I) := by
    simp only [windowSigma, Set.mem_empty_iff_false, Set.ofPred_false, World.observation,
      Set.mem_empty_iff_false, iSup_false, iSup_bot, bot_sup_eq]
  rw [hempty] at h
  filter_upwards [h] with ω hω
  exact sub_eq_zero.mpr hω

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
