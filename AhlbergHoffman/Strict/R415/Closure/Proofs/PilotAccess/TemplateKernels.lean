/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WorldLocal
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
public import AhlbergHoffman.Strict.R415.Recipes.Access.PhaseTemplates
import Mathlib.Tactic

/-! # Product kernels and integrability at a phase template

At a phase template `withPhases I π`, a function reading only spatial coordinates and finitely many
phases is integrable as soon as it is integrable under the product law
(`integrable_comp_withPhases`: on the positive-probability event that the sample has the template's
phases on those keys the two functions agree, and the template function is independent of the phase
coordinates). The potentials are such functions (`integrable_potential_withPhases`). The kernels of
the phased gauge at a template are spatial kernels of the template functions
(`signedKernel_union_withPhases`, `signedKernel_phase_withPhases`), and they agree with the conditional
expectations onto window and phase σ-algebras (`condExp_window_withPhases`, `condExp_phase_withPhases`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Merges at a template -/

theorem not_mem_phaseCoordinates_inl (I : Run P p S) (e : Option WorldKey × Edge) :
    (.inl e : I.Coord) ∉ Fields.phaseCoordinates (I := I) := by
  rintro ⟨w, x, h⟩
  cases h

theorem not_mem_phaseCoordinates_seed (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize × I.U.Index) :
    (.inr (.inl r) : I.Coord) ∉ Fields.phaseCoordinates (I := I) := by
  rintro ⟨w, x, h⟩
  cases h

theorem mem_phaseCoordinates_phase (I : Run P p S) (k : WorldKey × (ℤ × ℤ)) :
    (.inr (.inr k) : I.Coord) ∈ Fields.phaseCoordinates (I := I) :=
  ⟨k.1, k.2, rfl⟩

theorem withPhases_of_not_mem (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) {i : I.Coord} (hi : i ∉ Fields.phaseCoordinates (I := I)) : withPhases I π ω i = ω i := by
  rcases i with e | r | k
  · rfl
  · rfl
  · exact absurd (mem_phaseCoordinates_phase I k) hi

theorem withPhases_merge_union (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : Set I.Coord) (ω y : I.Ω) :
    withPhases I π (merge (A ∪ Fields.phaseCoordinates (I := I)) ω y) =
      withPhases I π (merge A ω y) := by
  funext i
  rcases i with e | r | k
  · simp only [withPhases, merge, mem_union, not_mem_phaseCoordinates_inl, or_false]
  · simp only [withPhases, merge, mem_union, not_mem_phaseCoordinates_seed, or_false]
  · rfl

theorem withPhases_merge_phase (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω y : I.Ω) :
    withPhases I π (merge (Fields.phaseCoordinates (I := I)) ω y) = withPhases I π y := by
  funext i
  rcases i with e | r | k
  · simp only [withPhases, merge, not_mem_phaseCoordinates_inl, ite_false]
  · simp only [withPhases, merge, not_mem_phaseCoordinates_seed, ite_false]
  · rfl

theorem merge_union_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : Set I.Coord) (ω y : I.Ω) :
    merge (A ∪ Fields.phaseCoordinates (I := I)) (withPhases I π ω) y =
      withPhases I π (merge A ω y) := by
  funext i
  rcases i with e | r | k
  · simp only [withPhases, merge, mem_union, not_mem_phaseCoordinates_inl, or_false]
  · simp only [withPhases, merge, mem_union, not_mem_phaseCoordinates_seed, or_false]
  · simp only [withPhases, merge]
    exact ite_eq_left (Or.inr (mem_phaseCoordinates_phase I k))

theorem merge_phase_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω y : I.Ω) :
    merge (Fields.phaseCoordinates (I := I)) (withPhases I π ω) y = withPhases I π y := by
  funext i
  rcases i with e | r | k
  · simp only [withPhases, merge, not_mem_phaseCoordinates_inl, ite_false]
  · simp only [withPhases, merge, not_mem_phaseCoordinates_seed, ite_false]
  · simp only [withPhases, merge]
    exact ite_eq_left (mem_phaseCoordinates_phase I k)

/-! ### Kernels at a template -/

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem signedKernel_union_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (A : Set I.Coord) (f : I.Ω → ℝ) (ω : I.Ω) :
    signedKernel (I.Q F) (A ∪ Fields.phaseCoordinates (I := I)) f (withPhases I π ω) =
      signedKernel (I.Q F) (A ∪ Fields.phaseCoordinates (I := I))
        (fun x => f (withPhases I π x)) ω := by
  unfold signedKernel
  congr 1
  funext y
  simp only [merge_union_withPhases, withPhases_merge_union]

omit [IsProbabilityMeasure F] in
theorem signedKernel_phase_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (f : I.Ω → ℝ) (ω : I.Ω) :
    signedKernel (I.Q F) (Fields.phaseCoordinates (I := I)) f (withPhases I π ω) =
      ∫ x, f (withPhases I π x) ∂I.Q F := by
  unfold signedKernel
  simp_rw [merge_phase_withPhases]

omit [IsProbabilityMeasure F] in
theorem Q_eq_infinitePi (I : Run P p S) :
    I.Q F = Measure.infinitePi (World.coordinateLaw I.U I.periods I.plan.phaseSize F) := rfl

/-- **Phase conditioning of a template function is its mean.** -/
theorem condExp_phase_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {f : I.Ω → ℝ} (hfm : Measurable f)
    (hfi : Integrable (fun x => f (withPhases I π x)) (I.Q F)) :
    (I.Q F)[fun x => f (withPhases I π x) | Fields.phaseSigma (I := I)] =ᵐ[I.Q F]
      fun _ => ∫ x, f (withPhases I π x) ∂I.Q F := by
  have hm : Measurable (fun x => f (withPhases I π x)) := hfm.comp (measurable_withPhases I π)
  have h := signedKernel_ae_condExp (World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    (Fields.phaseCoordinates (I := I)) hm hfi
  have hk : signedKernel (Measure.infinitePi (World.coordinateLaw I.U I.periods I.plan.phaseSize F))
      (Fields.phaseCoordinates (I := I)) (fun x => f (withPhases I π x)) =
      fun _ => ∫ x, f (withPhases I π x) ∂I.Q F := by
    funext ω
    unfold signedKernel
    simp_rw [withPhases_merge_phase]
    rfl
  rw [hk] at h
  exact h.symm

/-- **Window conditioning of a template function is its spatial kernel.** -/
theorem condExp_window_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (cell : I.Coord → ℤ × ℤ)
    (J : Set (ℤ × ℤ)) {f : I.Ω → ℝ} (hfm : Measurable f)
    (hfi : Integrable (fun x => f (withPhases I π x)) (I.Q F)) :
    (I.Q F)[fun x => f (withPhases I π x) |
        Recipes.Integrator.LinkCoding.MomentEstimates.windowSigma I cell J] =ᵐ[I.Q F]
      signedKernel (I.Q F) ({i | cell i ∈ J} ∪ Fields.phaseCoordinates (I := I))
        (fun x => f (withPhases I π x)) := by
  have hm : Measurable (fun x => f (withPhases I π x)) := hfm.comp (measurable_withPhases I π)
  have h := signedKernel_ae_condExp (World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    ({i | cell i ∈ J} ∪ Fields.phaseCoordinates (I := I)) hm hfi
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.windowSigma_eq]
  exact h.symm

/-! ### Integrability at a template -/

theorem measurable_withPhases_spatial (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Measurable[World.observation (Fields.phaseCoordinates (I := I))ᶜ] (withPhases I π) := by
  refine (@measurable_pi_iff _ _ _ (World.observation (Fields.phaseCoordinates (I := I))ᶜ) _
    (withPhases I π)).mpr fun i => ?_
  rcases i with e | r | k
  · exact World.measurable_coordinate (not_mem_phaseCoordinates_inl I e)
  · exact World.measurable_coordinate (not_mem_phaseCoordinates_seed I r)
  · exact measurable_const

theorem measure_phasePattern_ne_zero (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (K : Finset (WorldKey × (ℤ × ℤ))) :
    (I.Q F) {ω | ∀ k ∈ K, ω (.inr (.inr k)) = π k} ≠ 0 := by
  classical
  let s : Finset I.Coord := K.image (fun k => .inr (.inr k))
  let t : (i : I.Coord) → Set (Sample I.U i) := fun i =>
    match i with
    | .inl _ => univ
    | .inr (.inl _) => univ
    | .inr (.inr k) => {π k}
  have hset : {ω : I.Ω | ∀ k ∈ K, ω (.inr (.inr k)) = π k} = Set.pi (↑s) t := by
    ext ω
    simp only [mem_ofPred_eq, mem_pi, Finset.coe_image, mem_image, Finset.mem_coe,
      forall_exists_index, and_imp, s]
    constructor
    · rintro h i k hk rfl
      exact h k hk
    · intro h k hk
      exact h _ k hk rfl
  have hmt : ∀ i ∈ s, MeasurableSet (t i) := by
    intro i _
    rcases i with e | r | k
    · exact MeasurableSet.univ
    · exact MeasurableSet.univ
    · exact measurableSet_singleton _
  have hpi := Measure.infinitePi_pi (μ := World.coordinateLaw I.U I.periods I.plan.phaseSize F) hmt
  rw [hset, Q_eq_infinitePi, hpi]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
  change World.phaseLaw I.plan.phaseSize {π k} ≠ 0
  unfold World.phaseLaw
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  simp

/-- **Integrability at a template.** A function reading only spatial coordinates and the phases of
finitely many keys, integrable under the product law, is integrable at every phase template. -/
theorem integrable_comp_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {f : I.Ω → ℝ} (hfm : Measurable f)
    (hfi : Integrable f (I.Q F)) (K : Finset (WorldKey × (ℤ × ℤ)))
    (hdep : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) →
      (∀ k ∈ K, x (.inr (.inr k)) = y (.inr (.inr k))) → f x = f y) :
    Integrable (fun ω => f (withPhases I π ω)) (I.Q F) := by
  set E : Set I.Ω := {ω | ∀ k ∈ K, ω (.inr (.inr k)) = π k} with hE
  have hEm : MeasurableSet[World.observation (Fields.phaseCoordinates (I := I))] E := by
    rw [hE]
    have : {ω : I.Ω | ∀ k ∈ K, ω (.inr (.inr k)) = π k} =
        ⋂ k ∈ K, (fun ω : I.Ω => ω (.inr (.inr k))) ⁻¹' {π k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
      exact Iff.rfl
    rw [this]
    exact Finset.measurableSet_biInter K fun k _ =>
      (World.measurable_coordinate (mem_phaseCoordinates_phase I k)) (measurableSet_singleton _)
  have hagree : ∀ ω ∈ E, f (withPhases I π ω) = f ω := fun ω hω =>
    hdep _ _ (fun i hi => withPhases_of_not_mem I π ω hi) (fun k hk => (hω k hk).symm)
  have hg : Measurable[World.observation (Fields.phaseCoordinates (I := I))ᶜ]
      (fun ω => ‖f (withPhases I π ω)‖ₑ) :=
    measurable_enorm.comp (hfm.comp (measurable_withPhases_spatial I π))
  have hind : Indep (World.observation (Fields.phaseCoordinates (I := I))ᶜ)
      (World.observation (Fields.phaseCoordinates (I := I))) (I.Q F) :=
    World.indep_of_disjoint F disjoint_compl_left
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (Recipes.Integrator.observation_le I _) (Recipes.Integrator.observation_le I _) hind hg
    ((measurable_const.indicator hEm) : Measurable[World.observation (Fields.phaseCoordinates (I := I))]
      (E.indicator fun _ => (1 : ℝ≥0∞)))
  have hleft : ∫⁻ ω, ‖f (withPhases I π ω)‖ₑ * E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂I.Q F ≤
      ∫⁻ ω, ‖f ω‖ₑ ∂I.Q F := by
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ E
    · simp only [indicator_of_mem hω, mul_one, hagree ω hω, le_refl]
    · simp only [indicator_of_notMem hω, mul_zero, zero_le]
  have hind1 : ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂I.Q F = (I.Q F) E := by
    rw [lintegral_indicator_const (Recipes.Integrator.observation_le I _ E hEm), one_mul]
  rw [hind1] at hprod
  have hfin : (∫⁻ ω, ‖f (withPhases I π ω)‖ₑ ∂I.Q F) * (I.Q F) E ≠ ∞ := by
    rw [← hprod]
    exact (hleft.trans_lt hfi.2).ne
  refine ⟨(hfm.comp (measurable_withPhases I π)).aestronglyMeasurable, ?_⟩
  exact ENNReal.lt_top_of_mul_ne_top_left hfin (measure_phasePattern_ne_zero I π K)

/-! ### Potentials at a template -/

section Gauged

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem roadAtPhase_congr_spatial (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) {x y : I.Ω}
    (hs : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) :
    Gauges.roadAtPhase I w r a x = Gauges.roadAtPhase I w r a y := by
  have he : ∀ (T : Set Edge) (w' : WorldKey), World.environment T w' x = World.environment T w' y :=
    fun T w' => funext fun e => hs _ (not_mem_phaseCoordinates_inl I _)
  have hsd : ∀ r' : RoadCopy I.periods I.plan.phaseSize, World.seeds r' x = World.seeds r' y :=
    fun r' => funext fun i => hs _ (not_mem_phaseCoordinates_seed I _)
  unfold Gauges.roadAtPhase
  obtain ⟨r1, r2⟩ := r
  cases r2 with
  | inl q => simp only [World.road, World.input, he, hsd]
  | inr q => simp only [World.road, World.input, he, hsd]

theorem potential_congr_spatial (I : Run P p S) (l : I.Λ) {x y : I.Ω}
    (hs : ∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i)
    (hph : x (PilotReplacement.copyPhaseCoord I l.2.1) = y (PilotReplacement.copyPhaseCoord I l.2.1)) :
    Gauges.potential hPF hp hMoment hμ I l x = Gauges.potential hPF hp hMoment hμ I l y := by
  have hE : Gauges.environment I (labelWorld l) x = Gauges.environment I (labelWorld l) y :=
    funext fun e => hs _ (not_mem_phaseCoordinates_inl I _)
  have hR : Gauges.road I (labelWorld l) l.2.1 x = Gauges.road I (labelWorld l) l.2.1 y := by
    unfold Gauges.road
    rw [PilotReplacement.phase_congr I l.2.1 hph]
    exact roadAtPhase_congr_spatial I _ _ _ hs
  have ha : Gauges.anchor I l x = Gauges.anchor I l y := by
    unfold Gauges.anchor Gauges.anchorParameter
    rw [hR]
  simp only [Gauges.potential, hE, ha]

theorem integrable_potential_withPhases (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l : I.Λ) :
    Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) (I.Q F) :=
  integrable_comp_withPhases I π (Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l)
    (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I l)
    {(l.2.1.1.1, Gauges.copyOrigin I l.2.1)}
    (fun _ _ hs hK => potential_congr_spatial hPF hp hMoment hμ I l hs
      (hK _ (Finset.mem_singleton_self _)))

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
