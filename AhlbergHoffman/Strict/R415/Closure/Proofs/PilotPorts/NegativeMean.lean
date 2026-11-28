/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.PhaseAverage
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.FixedPhaseComparison
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RegisteredIncrements
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RadiusComparison
import Mathlib.Tactic

/-! # The mean of the phased negative-link envelope

The bound on the mean of the negative-link envelope, with the bound on the increments of the
registered gauge and the local increment approximation, for the phased gauge.

* At a fixed phase pattern `π` every product kernel of the phased gauge keeps the phases, so the
  phased gauge of a marked label is, a.s., the offset average of the old `conditionalGauge`s of a
  fixed-phase family (`phasedGauge_withPhases_ae`). The family's labels at a mesh index are the
  marked labels within one cell and the phased reference of the index, which is the marked cut of
  the same wall within one row (`phasedReference_row`).
* Each such pair of labels is joined by at most six neighbouring marked labels, each step being a
  fixed-phase radius comparison of mean `≤ 51 β` measurable within `H + 3` cells; the
  conditional-gauge increments of `conditionalGauge_increment_le`
  and `conditionalGauge_two_steps` then bound the fixed-phase gauge increment of neighbouring
  marked labels, whose phased registrations are at most three steps apart.
* The finite phase choice (`phase_average_increment`) removes the fixed phases, and the anchor
  and wall-defect envelopes give the budget `10 · negativeMeanConstant (H + 3)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Product kernels at a fixed phase pattern -/

theorem merge_withPhases (I : Run P p S) {A : Set I.Coord}
    (hA : Fields.phaseCoordinates (I := I) ⊆ A)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω) :
    Access.merge A (Access.withPhases I π x) y = Access.withPhases I π (Access.merge A x y) := by
  funext i
  rcases i with e | r | k
  · rfl
  · rfl
  · have hk : (Sum.inr (Sum.inr k) : I.Coord) ∈ A := hA ⟨k.1, k.2, rfl⟩
    simp only [Access.merge, Access.withPhases]
    exact ite_eq_left hk

theorem signedKernel_withPhases (I : Run P p S) {F : Measure ℝ≥0} {A : Set I.Coord}
    (hA : Fields.phaseCoordinates (I := I) ⊆ A)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (f : I.Ω → ℝ) (x : I.Ω) :
    Access.signedKernel (I.Q F) A f (Access.withPhases I π x) =
      Access.signedKernel (I.Q F) A (fun ω => f (Access.withPhases I π ω)) x := by
  unfold Access.signedKernel
  congr 1
  funext y
  rw [merge_withPhases I hA]

/-! ### Integer steps -/

theorem exists_box_step {z q q' : ℤ × ℤ} {n : ℕ} (hq1 : |q.1 - z.1| ≤ 2) (hq2 : |q.2 - z.2| ≤ 2)
    (hq1' : |q'.1 - z.1| ≤ 2) (hq2' : |q'.2 - z.2| ≤ 2)
    (h : |q.1 - q'.1| + |q.2 - q'.2| ≤ (n : ℤ) + 1) :
    ∃ q₁ : ℤ × ℤ, |q₁.1 - z.1| ≤ 2 ∧ |q₁.2 - z.2| ≤ 2 ∧ |q.1 - q₁.1| + |q.2 - q₁.2| ≤ 1 ∧
      |q₁.1 - q'.1| + |q₁.2 - q'.2| ≤ n := by
  rw [abs_le] at hq1 hq2 hq1' hq2'
  have a1 := le_abs_self (q.2 - q'.2)
  have a2 := neg_le_abs (q.2 - q'.2)
  have a3 := le_abs_self (q.1 - q'.1)
  have a4 := neg_le_abs (q.1 - q'.1)
  have hn := Int.natCast_nonneg n
  rcases lt_trichotomy q.1 q'.1 with h1 | h1 | h1
  · refine ⟨(q.1 + 1, q.2), ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · simp
    · rw [abs_of_nonpos (by omega : q.1 + 1 - q'.1 ≤ 0)]
      rw [abs_of_neg (by omega : q.1 - q'.1 < 0)] at h
      omega
  · rcases lt_trichotomy q.2 q'.2 with h2 | h2 | h2
    · refine ⟨(q.1, q.2 + 1), ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · simp
      · rw [abs_of_nonpos (by omega : q.2 + 1 - q'.2 ≤ 0), h1, sub_self, abs_zero]
        rw [abs_of_neg (by omega : q.2 - q'.2 < 0), h1, sub_self, abs_zero] at h
        omega
    · refine ⟨q, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · simp
      · simp only [h1, h2, sub_self, abs_zero, add_zero]
        exact hn
    · refine ⟨(q.1, q.2 - 1), ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · exact abs_le.mpr ⟨by omega, by omega⟩
      · simp
      · rw [abs_of_nonneg (by omega : 0 ≤ q.2 - 1 - q'.2), h1, sub_self, abs_zero]
        rw [abs_of_pos (by omega : 0 < q.2 - q'.2), h1, sub_self, abs_zero] at h
        omega
  · refine ⟨(q.1 - 1, q.2), ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · simp
    · rw [abs_of_nonneg (by omega : 0 ≤ q.1 - 1 - q'.1)]
      rw [abs_of_pos (by omega : 0 < q.1 - q'.1)] at h
      omega

theorem exists_three_split {u v : ℤ × ℤ} (h : |u.1 - v.1| + |u.2 - v.2| ≤ 3) :
    ∃ t : ℤ × ℤ, |u.1 - t.1| + |u.2 - t.2| ≤ 1 ∧ |t.1 - v.1| + |t.2 - v.2| ≤ 2 := by
  have a1 := le_abs_self (u.2 - v.2)
  have a2 := neg_le_abs (u.2 - v.2)
  have a3 := le_abs_self (u.1 - v.1)
  have a4 := neg_le_abs (u.1 - v.1)
  rcases lt_trichotomy u.1 v.1 with h1 | h1 | h1
  · refine ⟨(u.1 + 1, u.2), ?_, ?_⟩ <;> dsimp only
    · simp
    · rw [abs_of_nonpos (by omega : u.1 + 1 - v.1 ≤ 0)]
      rw [abs_of_neg (by omega : u.1 - v.1 < 0)] at h
      omega
  · rcases le_or_gt u.2 v.2 with h2 | h2
    · refine ⟨(u.1, u.2 + 1), ?_, ?_⟩ <;> dsimp only
      · simp
      · rw [h1, sub_self, abs_zero, zero_add, abs_le]
        rw [h1, sub_self, abs_zero, zero_add] at h
        constructor <;> omega
    · refine ⟨(u.1, u.2 - 1), ?_, ?_⟩ <;> dsimp only
      · simp
      · rw [h1, sub_self, abs_zero, zero_add, abs_le]
        rw [h1, sub_self, abs_zero, zero_add] at h
        constructor <;> omega
  · refine ⟨(u.1 - 1, u.2), ?_, ?_⟩ <;> dsimp only
    · simp
    · rw [abs_of_nonneg (by omega : 0 ≤ u.1 - 1 - v.1)]
      rw [abs_of_pos (by omega : 0 < u.1 - v.1)] at h
      omega

/-! ### Marked labels of the canonical worlds -/

theorem phasedReference_eq_marked (I : Run P p S) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) :
    Closure.Improvement.phasedReference I (Gauges.worldKey kind o 0) a z ω =
      Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0)
        (z.1, (Closure.Improvement.phasedReference I (Gauges.worldKey kind o 0) a z ω).2.2.1) := by
  simp only [Closure.Improvement.phasedReference,
    Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel,
    Gauges.absoluteStartColumn_worldKey_zero, add_zero]

/-- The phased reference of a mesh index is the marked cut of the same wall within one row. -/
theorem phasedReference_row (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) :
    |(Closure.Improvement.phasedReference I (Gauges.worldKey kind o 0) a z ω).2.2.1 - z.2| ≤ 1 := by
  have hn := phasedReference_nearest I (Gauges.worldKey kind o 0) a z ω
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Closure.Improvement.phasedReference I (Gauges.worldKey kind o 0) a z ω =
      Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0)
        (z.1, k) := ⟨_, phasedReference_eq_marked I kind o a z ω⟩
  rw [hk] at hn ⊢
  obtain ⟨δ₁, δ₂, -, -, h2, h2', hm⟩ := meshPoint_phasedNominalPoint I hdiv
    (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0)
      (z.1, k)) ω
  have hm' : Gauges.meshPoint I (Gauges.worldKey kind o 0) (Closure.Improvement.phasedNominalPoint I
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0)
        (z.1, k)) ω) =
      ((Gauges.meshPoint I (Gauges.worldKey kind o 0) (Gauges.nominalPoint I
          (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0)
            (z.1, k)))).1 + δ₁,
        (Gauges.meshPoint I (Gauges.worldKey kind o 0) (Gauges.nominalPoint I
          (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0)
            (z.1, k)))).2 + δ₂) := hm
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.meshPoint_markedLabel] at hm'
  rw [hm'] at hn
  have hφ := Recipes.Integrator.LinkCoding.MomentEstimates.phaseFraction_bounds I a
  have hn' := abs_le.mp hn
  simp only at hn'
  change |k - z.2| ≤ 1
  have hlt : ((k - z.2 : ℤ) : ℝ) < 2 := by push_cast; linarith [hn'.1, hn'.2, hφ.1, hφ.2]
  have hgt : (-2 : ℝ) < ((k - z.2 : ℤ) : ℝ) := by push_cast; linarith [hn'.1, hn'.2, hφ.1, hφ.2]
  have hlt' : k - z.2 < 2 := by exact_mod_cast hlt
  have hgt' : -2 < k - z.2 := by exact_mod_cast hgt
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The phased registration of a marked label: the old registration or one more in each
coordinate. -/
theorem phasedRegistration_marked (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (x : ℤ × ℤ) (ω : I.Ω) :
    x.1 ≤ (Closure.Improvement.phasedRegistration I a
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
        ω).1 ∧
      (Closure.Improvement.phasedRegistration I a
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
        ω).1 ≤ x.1 + 1 ∧
      x.2 + Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift I a ≤
        (Closure.Improvement.phasedRegistration I a
          (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
          ω).2 ∧
      (Closure.Improvement.phasedRegistration I a
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
        ω).2 ≤ x.2 + Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift I a + 1 := by
  have hb := phasedRegistration_bounds I hdiv a
    (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x) ω
  rw [Recipes.Integrator.LinkCoding.MomentEstimates.registration_markedLabel] at hb
  exact hb

theorem phasedReference_withPhases (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (x y : I.Ω) :
    Closure.Improvement.phasedReference I w a z (Access.withPhases I π x) =
      Closure.Improvement.phasedReference I w a z (Access.withPhases I π y) := by
  have hph := phase_eq_of_key I (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w))
    (Access.withPhases I π x) (Access.withPhases I π y) rfl
  simp only [Closure.Improvement.phasedReference, Gauges.displacement, hph]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### The fixed-phase family of a mesh -/

/-- Offsets of the marked labels used around a mesh index. -/
abbrev MarkOffset := {d : ℤ × ℤ // |d.1| ≤ 1 ∧ |d.2| ≤ 1}

/-- The fixed-phase potential of the marked label at `x`. -/
def fixedMarked (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (w : WorldKey) (x : ℤ × ℤ) : I.Ω → ℝ :=
  fun ω => Gauges.potential hPF hp hMoment hμ I
    (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x) (Access.withPhases I π ω)

/-- The comparison family of the mesh `a` at fixed phases `π`: at the index `z`, the marked
labels at the offsets `d`, and (`none`) the phased reference of `z`. -/
def phasedFamily (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (kind : WorldKind) (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) :
    Option MarkOffset → I.Ω → ℝ
  | some d => fixedMarked hPF hp hMoment hμ I π (Gauges.worldKey kind o 0) (z + d.1)
  | none => fun ω => Gauges.potential hPF hp hMoment hμ I
      (Closure.Improvement.phasedReference I (Gauges.worldKey kind o 0) a z
        (Access.withPhases I π ω)) (Access.withPhases I π ω)

theorem integrable_fixedMarked (I : Run P p S)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (w : WorldKey) (x : ℤ × ℤ) :
    Integrable (fixedMarked hPF hp hMoment hμ I π w x) (I.Q F) := by
  refine (integrable_phasePotential hPF hp hMoment hμ I
    (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x)
    (Recipes.Integrator.Envelope.fixedPhase I
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x).2.1 π)).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [fixedMarked, potential_withPhases]

/-- Every member of the family is a fixed-phase marked potential within one cell of its index. -/
theorem phasedFamily_pos (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (c : Option MarkOffset) :
    ∃ q : ℤ × ℤ, |q.1 - z.1| ≤ 1 ∧ |q.2 - z.2| ≤ 1 ∧
      phasedFamily hPF hp hMoment hμ I π kind o a z c =
        fixedMarked hPF hp hMoment hμ I π (Gauges.worldKey kind o 0) q := by
  rcases c with _ | d
  · let ω₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
    refine ⟨(z.1, (Closure.Improvement.phasedReference I (Gauges.worldKey kind o 0) a z
      (Access.withPhases I π ω₀)).2.2.1), by simp, phasedReference_row I hdiv kind o a z _, ?_⟩
    funext ω
    simp only [phasedFamily, fixedMarked]
    rw [phasedReference_withPhases I _ a z π ω ω₀, phasedReference_eq_marked I kind o a z]
    rfl
  · refine ⟨z + d.1, ?_, ?_, rfl⟩
    · simpa only [Prod.fst_add, add_sub_cancel_left] using d.2.1
    · simpa only [Prod.snd_add, add_sub_cancel_left] using d.2.2

theorem integrable_phasedFamily (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (c : Option MarkOffset) :
    Integrable (phasedFamily hPF hp hMoment hμ I π kind o a z c) (I.Q F) := by
  obtain ⟨q, -, -, hq⟩ := phasedFamily_pos hPF hp hMoment hμ I hdiv π kind o a z c
  rw [hq]
  exact integrable_fixedMarked hPF hp hMoment hμ I π _ q

/-! ### Local increments of the family -/

theorem localSpatial_subset_square (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ))
    (H d : ℕ) (ρ z : ℤ × ℤ) (h1 : |ρ.1 - z.1| ≤ d) (h2 : |ρ.2 - z.2| ≤ d) :
    Recipes.Integrator.LocalComparison.localSpatial I w a H ρ ⊆
      {i | Gauges.cell I w a i ∈ Fields.square (H + d) z} := by
  rintro i ⟨-, hi1, hi2⟩
  refine ⟨?_, ?_⟩
  · rw [abs_le] at h1 hi1 ⊢
    push_cast at hi1 ⊢
    constructor <;> linarith [h1.1, h1.2, hi1.1, hi1.2]
  · rw [abs_le] at h2 hi2 ⊢
    push_cast at hi2 ⊢
    constructor <;> linarith [h2.1, h2.2, hi2.1, hi2.2]

/-- One fixed-phase radius comparison of neighbouring marked labels near the index `z`. -/
theorem exists_fixedMarked_step (I : Run P p S)
    (hside : Recipes.Integrator.LinkCoding.MomentEstimates.MeanSide I I.plan.H)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (z q q' : ℤ × ℤ) (hq1 : |q.1 - z.1| ≤ 2)
    (hq2 : |q.2 - z.2| ≤ 2) (hqq : |q.1 - q'.1| + |q.2 - q'.2| ≤ 1) :
    ∃ e : I.Ω → ℝ,
      Measurable[Recipes.Integrator.LinkCoding.MomentEstimates.windowSigma I
        (Gauges.cell I (Gauges.worldKey kind o 0) a)
        (Recipes.Integrator.LinkCoding.MomentEstimates.cellSquare (I.plan.H + 3) z)] e ∧
      Integrable e (I.Q F) ∧
      (∫ ω, |e ω - (fixedMarked hPF hp hMoment hμ I π (Gauges.worldKey kind o 0) q' ω -
        fixedMarked hPF hp hMoment hμ I π (Gauges.worldKey kind o 0) q ω)| ∂I.Q F) ≤
          51 * I.β := by
  set w := Gauges.worldKey kind o 0
  set l := Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w q
  set l' := Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w q'
  have hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := hside.phase
  have hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1 := by
    simp only [l, l', w, Recipes.Integrator.LinkCoding.MomentEstimates.registration_markedLabel,
      Recipes.Integrator.LinkCoding.MomentEstimates.registeredIndex, add_sub_add_right_eq_sub]
    exact hqq
  set b := Recipes.Integrator.Envelope.fixedPhase I l.2.1 π
  set b' := Recipes.Integrator.Envelope.fixedPhase I l'.2.1 π
  obtain ⟨e, hem, he⟩ := Recipes.Integrator.LinkCoding.MomentEstimates.exists_radius_phaseComparison
    hPF hp hMoment hμ I I.plan.H hside I.plan.H (by have := hside.radius; omega) l l' rfl a hz b b'
  have hsub : Recipes.Integrator.LocalComparison.localSpatial I (labelWorld l) a I.plan.H
      (Gauges.registration I a l) ⊆
      {i | Gauges.cell I w a i ∈ Fields.square (I.plan.H + 3) z} := by
    have hs := Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift_bounds I a
    refine localSpatial_subset_square I w a I.plan.H 3 _ z ?_ ?_
    · simp only [l, w, Recipes.Integrator.LinkCoding.MomentEstimates.registration_markedLabel,
        Recipes.Integrator.LinkCoding.MomentEstimates.registeredIndex]
      rw [abs_le] at hq1 ⊢
      push_cast
      constructor <;> omega
    · simp only [l, w, Recipes.Integrator.LinkCoding.MomentEstimates.registration_markedLabel,
        Recipes.Integrator.LinkCoding.MomentEstimates.registeredIndex]
      rw [abs_le] at hq2 ⊢
      push_cast
      constructor <;> omega
  have hm : Measurable[Recipes.Integrator.LinkCoding.MomentEstimates.windowSigma I
      (Gauges.cell I w a)
      (Recipes.Integrator.LinkCoding.MomentEstimates.cellSquare (I.plan.H + 3) z)] e :=
    hem.mono (le_sup_of_le_left
      (Recipes.Integrator.LinkCoding.MomentEstimates.observation_mono I hsub)) le_rfl
  have hle := Recipes.Integrator.LinkCoding.MomentEstimates.windowSigma_le I (Gauges.cell I w a)
    (Recipes.Integrator.LinkCoding.MomentEstimates.cellSquare (I.plan.H + 3) z)
  set Δ : I.Ω → ℝ := fun ω =>
    Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l' b' ω -
      Recipes.Integrator.LocalComparison.phasePotential hPF hp hMoment hμ I l b ω with hΔ
  have hΔi : Integrable Δ (I.Q F) :=
    (integrable_phasePotential hPF hp hMoment hμ I l' b').sub
      (integrable_phasePotential hPF hp hMoment hμ I l b)
  have htarget (ω : I.Ω) : fixedMarked hPF hp hMoment hμ I π w q' ω -
      fixedMarked hPF hp hMoment hμ I π w q ω = Δ ω := by
    simp only [fixedMarked, potential_withPhases, hΔ, l, l', b, b']
  have hGi := Recipes.Integrator.LocalComparison.integrable_comparisonEnvelope hPF hp hMoment hμ I
    hdiv l l' b b'
  have hdiff : Integrable (fun ω => e ω - Δ ω) (I.Q F) :=
    hGi.mono' ((hm.mono hle le_rfl).aestronglyMeasurable.sub hΔi.aestronglyMeasurable)
      (by filter_upwards [he] with ω hω; rw [Real.norm_eq_abs]; exact hω)
  refine ⟨e, hm, (hdiff.add hΔi).congr (Filter.Eventually.of_forall fun ω => by simp), ?_⟩
  calc (∫ ω, |e ω - (fixedMarked hPF hp hMoment hμ I π w q' ω -
        fixedMarked hPF hp hMoment hμ I π w q ω)| ∂I.Q F)
      = ∫ ω, |e ω - Δ ω| ∂I.Q F := by simp only [htarget]
    _ ≤ ∫ ω, Recipes.Integrator.LocalComparison.comparisonEnvelope hPF hp hMoment hμ I l l' b b' ω
          ∂I.Q F := integral_mono_ae hdiff.abs hGi he
    _ ≤ 51 * I.β := Recipes.Integrator.LocalComparison.integral_comparisonEnvelope_le hPF hp hMoment
          hμ I hdiv l l' b b'

omit [IsProbabilityMeasure F] in
/-- Chains of neighbouring comparisons inside the box of radius two around `z`. -/
theorem exists_chain_approx (I : Run P p S) {m : MeasurableSpace I.Ω}
    (Wf : ℤ × ℤ → I.Ω → ℝ) (hWi : ∀ q, Integrable (Wf q) (I.Q F)) (z : ℤ × ℤ) (c : ℝ)
    (hstep : ∀ q q' : ℤ × ℤ, |q.1 - z.1| ≤ 2 → |q.2 - z.2| ≤ 2 →
      |q.1 - q'.1| + |q.2 - q'.2| ≤ 1 →
      ∃ e : I.Ω → ℝ, Measurable[m] e ∧ Integrable e (I.Q F) ∧
        (∫ ω, |e ω - (Wf q' ω - Wf q ω)| ∂I.Q F) ≤ c) :
    ∀ n : ℕ, ∀ q q' : ℤ × ℤ, |q.1 - z.1| ≤ 2 → |q.2 - z.2| ≤ 2 → |q'.1 - z.1| ≤ 2 →
      |q'.2 - z.2| ≤ 2 → |q.1 - q'.1| + |q.2 - q'.2| ≤ n →
      ∃ e : I.Ω → ℝ, Measurable[m] e ∧ Integrable e (I.Q F) ∧
        (∫ ω, |e ω - (Wf q' ω - Wf q ω)| ∂I.Q F) ≤ n * c := by
  intro n
  induction n with
  | zero =>
    intro q q' _ _ _ _ h
    have h1 := abs_nonneg (q.1 - q'.1)
    have h2 := abs_nonneg (q.2 - q'.2)
    have he1 : q.1 = q'.1 := by
      have : |q.1 - q'.1| = 0 := by push_cast at h; linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    have he2 : q.2 = q'.2 := by
      have : |q.2 - q'.2| = 0 := by push_cast at h; linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    have hqq : q = q' := Prod.ext he1 he2
    subst hqq
    refine ⟨0, measurable_const, integrable_zero _ _ _, ?_⟩
    simp
  | succ n ih =>
    intro q q' hq1 hq2 hq1' hq2' h
    obtain ⟨q₁, h1, h2, hstep₁, hrest⟩ := exists_box_step hq1 hq2 hq1' hq2'
      (by push_cast at h; exact h)
    obtain ⟨e₁, hm₁, hi₁, he₁⟩ := hstep q q₁ hq1 hq2 hstep₁
    obtain ⟨e₂, hm₂, hi₂, he₂⟩ := ih q₁ q' h1 h2 hq1' hq2' hrest
    have hA := hi₁.sub ((hWi q₁).sub (hWi q))
    have hB := hi₂.sub ((hWi q').sub (hWi q₁))
    refine ⟨fun ω => e₁ ω + e₂ ω, hm₁.add hm₂, hi₁.add hi₂, ?_⟩
    calc (∫ ω, |(e₁ ω + e₂ ω) - (Wf q' ω - Wf q ω)| ∂I.Q F)
        ≤ ∫ ω, (|e₁ ω - (Wf q₁ ω - Wf q ω)| + |e₂ ω - (Wf q' ω - Wf q₁ ω)|) ∂I.Q F := by
          refine integral_mono (((hi₁.add hi₂).sub ((hWi q').sub (hWi q))).abs)
            (hA.abs.add hB.abs) fun ω => ?_
          have : (e₁ ω + e₂ ω) - (Wf q' ω - Wf q ω) =
              (e₁ ω - (Wf q₁ ω - Wf q ω)) + (e₂ ω - (Wf q' ω - Wf q₁ ω)) := by ring
          rw [this]
          exact abs_add_le _ _
      _ = (∫ ω, |e₁ ω - (Wf q₁ ω - Wf q ω)| ∂I.Q F) +
            ∫ ω, |e₂ ω - (Wf q' ω - Wf q₁ ω)| ∂I.Q F := integral_add hA.abs hB.abs
      _ ≤ c + n * c := add_le_add he₁ he₂
      _ = ((n + 1 : ℕ) : ℝ) * c := by push_cast; ring

/-- **The local increment approximation of the fixed-phase family**, at radius `H + 3`. -/
theorem phasedFamily_localIncrement (I : Run P p S)
    (hside : Recipes.Integrator.LinkCoding.MomentEstimates.MeanSide I I.plan.H)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (kind : WorldKind) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    Recipes.Integrator.LinkCoding.MomentEstimates.LocalIncrementApproximation (F := F) I
      (Gauges.cell I (Gauges.worldKey kind o 0) a) (phasedFamily hPF hp hMoment hμ I π kind o a)
      (I.plan.H + 3) (6 * (51 * I.β)) := by
  have hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := hside.phase
  intro z z' c c' hz
  obtain ⟨q, hq1, hq2, hq⟩ := phasedFamily_pos hPF hp hMoment hμ I hdiv π kind o a z c
  obtain ⟨q', hq1', hq2', hq'⟩ := phasedFamily_pos hPF hp hMoment hμ I hdiv π kind o a z' c'
  rw [hq, hq']
  have hz1 := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hz)
  have hz2 := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hz)
  rw [abs_le] at hq1 hq2 hq1' hq2'
  have hβ := I.β_pos
  have h := exists_chain_approx (F := F) I
    (fixedMarked hPF hp hMoment hμ I π (Gauges.worldKey kind o 0))
    (integrable_fixedMarked hPF hp hMoment hμ I π _) z (51 * I.β)
    (fun q₀ q₁ h1 h2 h12 => exists_fixedMarked_step hPF hp hMoment hμ I hside π kind o a z q₀ q₁
      h1 h2 h12) 6 q q' (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩) (by
        have e1 : |q.1 - q'.1| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
        have e2 : |q.2 - q'.2| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
        push_cast
        linarith)
  obtain ⟨e, hem, hei, he⟩ := h
  exact ⟨e, hem, hei, by simpa only [Nat.cast_ofNat] using he⟩

/-! ### The phased gauge at fixed phases -/

/-- At fixed phases a kernel keeping the phases is a conditional expectation of the fixed-phase
function. -/
theorem signedKernel_withPhases_ae (I : Run P p S) {A : Set I.Coord}
    (hA : Fields.phaseCoordinates (I := I) ⊆ A)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) {f : I.Ω → ℝ} (hfm : Measurable f)
    (hfi : Integrable (fun ω => f (Access.withPhases I π ω)) (I.Q F)) :
    (fun x => Access.signedKernel (I.Q F) A f (Access.withPhases I π x)) =ᵐ[I.Q F]
      (I.Q F)[fun ω => f (Access.withPhases I π ω) | World.observation A] := by
  have h : Access.signedKernel (I.Q F) A (fun ω => f (Access.withPhases I π ω)) =ᵐ[I.Q F]
      (I.Q F)[fun ω => f (Access.withPhases I π ω) | World.observation A] :=
    Access.signedKernel_ae_condExp (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A
      (hfm.comp (Access.measurable_withPhases I π)) hfi
  filter_upwards [h] with x hx
  rw [signedKernel_withPhases I hA π f x]
  exact hx

/-- **At fixed phases the phased gauge of a marked label is the offset average of the
conditional gauges of the fixed-phase family**, a.s. -/
theorem phasedGauge_withPhases_ae (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (kind : WorldKind) (o : Fin 2)
    (x : ℤ × ℤ) (u : Fin (I.plan.phaseSize : ℕ) → ℤ × ℤ)
    (c : Fin (I.plan.phaseSize : ℕ) → Option MarkOffset)
    (hu : ∀ a ω, Closure.Improvement.phasedRegistration I a
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
      (Access.withPhases I π ω) = u a)
    (hc : ∀ a, phasedFamily hPF hp hMoment hμ I π kind o a (u a) (c a) =
      fixedMarked hPF hp hMoment hμ I π (Gauges.worldKey kind o 0) x) :
    (fun ω => Closure.Improvement.phasedGauge hPF hp hMoment hμ I
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
        (Access.withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
        Recipes.Integrator.LinkCoding.MomentEstimates.conditionalGauge (F := F) I
          (Gauges.cell I (Gauges.worldKey kind o 0) a) (phasedFamily hPF hp hMoment hμ I π kind o a)
          none (Closure.Improvement.phasedRadius I) (u a) (c a) ω) / (I.plan.phaseSize : ℝ) := by
  set w := Gauges.worldKey kind o 0
  set l := Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x
  set R := Closure.Improvement.phasedRadius I
  have hq : Recipes.Integrator.LinkCoding.MomentEstimates.referenceOffset R =
      (4 * (R : ℤ), 4 * (R : ℤ)) := by
    simp only [Recipes.Integrator.LinkCoding.MomentEstimates.referenceOffset, Nat.cast_mul,
      Nat.cast_ofNat]
  have hr (a : Fin (I.plan.phaseSize : ℕ)) :
      (fun ω => refIncrement hPF hp hMoment hμ I l a (u a) (Access.withPhases I π ω)) =
        phasedFamily hPF hp hMoment hμ I π kind o a (u a) (c a) -
          phasedFamily hPF hp hMoment hμ I π kind o a
            (u a + Recipes.Integrator.LinkCoding.MomentEstimates.referenceOffset R) none := by
    rw [hc a, hq]
    rfl
  have hV : Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I l (Access.withPhases I π ω))
      (I.Q F) := integrable_fixedMarked hPF hp hMoment hμ I π w x
  have hRi (a : Fin (I.plan.phaseSize : ℕ)) : Integrable
      (fun ω => refIncrement hPF hp hMoment hμ I l a (u a) (Access.withPhases I π ω)) (I.Q F) := by
    rw [hr a]
    exact (integrable_phasedFamily hPF hp hMoment hμ I hdiv π kind o a _ _).sub
      (integrable_phasedFamily hPF hp hMoment hμ I hdiv π kind o a _ _)
  have h1 := signedKernel_withPhases_ae (F := F) I (subset_refl _) π
    (Recipes.Integrator.measurable_potential hPF hp hMoment hμ I l) hV
  have h2 (a : Fin (I.plan.phaseSize : ℕ)) := signedKernel_withPhases_ae (F := F) I
    (A := {i | Gauges.cell I w a i ∈ Fields.square R (u a)} ∪ Fields.phaseCoordinates (I := I))
    subset_union_right π (measurable_refIncrement hPF hp hMoment hμ I l a (u a)) (hRi a)
  have h3 (a : Fin (I.plan.phaseSize : ℕ)) := signedKernel_withPhases_ae (F := F) I
    (subset_refl _) π (measurable_refIncrement hPF hp hMoment hμ I l a (u a)) (hRi a)
  filter_upwards [h1, ae_all_iff.mpr fun a => h2 a, ae_all_iff.mpr fun a => h3 a] with ω e1 e2 e3
  change (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _ = (∑ a : Fin (I.plan.phaseSize : ℕ), _) / _
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : Recipes.Integrator.LinkCoding.MomentEstimates.conditionalGauge (F := F) I
      (Gauges.cell I w a) (phasedFamily hPF hp hMoment hμ I π kind o a) none R (u a) (c a) ω =
      (I.Q F)[fun ω => Gauges.potential hPF hp hMoment hμ I l (Access.withPhases I π ω) |
          World.observation (Fields.phaseCoordinates (I := I))] ω +
        ((I.Q F)[fun ω => refIncrement hPF hp hMoment hμ I l a (u a) (Access.withPhases I π ω) |
            World.observation ({i | Gauges.cell I w a i ∈ Fields.square R (u a)} ∪
              Fields.phaseCoordinates (I := I))] ω -
          (I.Q F)[fun ω => refIncrement hPF hp hMoment hμ I l a (u a) (Access.withPhases I π ω) |
            World.observation (Fields.phaseCoordinates (I := I))] ω) := by
    simp only [Recipes.Integrator.LinkCoding.MomentEstimates.conditionalGauge,
      Recipes.Integrator.LinkCoding.MomentEstimates.phaseProjection]
    rw [← hr a, hc a, Recipes.Integrator.LinkCoding.MomentEstimates.windowSigma_eq]
    rfl
  rw [key]
  simp only []
  rw [hu a ω]
  refine (congrArg₂ (fun b d : ℝ => b - d) (congrArg₂ (· + ·) e1 (e2 a)) (e3 a)).trans ?_
  ring

/-- **The fixed-phase increment of neighbouring marked labels.** -/
theorem fixed_marked_increment (I : Run P p S)
    (hside : Recipes.Integrator.LinkCoding.MomentEstimates.MeanSide I I.plan.H)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (kind : WorldKind) (o : Fin 2)
    (x x' : ℤ × ℤ) (hx : |x.1 - x'.1| + |x.2 - x'.2| ≤ 1) :
    Integrable (fun ω => gaugeIncrement hPF hp hMoment hμ I
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x')
        (Access.withPhases I π ω)) (I.Q F) ∧
      (∫ ω, |gaugeIncrement hPF hp hMoment hμ I
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x)
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I (Gauges.worldKey kind o 0) x')
        (Access.withPhases I π ω)| ∂I.Q F) ≤
        3 * (16 * (Closure.Improvement.phasedRadius I : ℝ) + 6) * (6 * (51 * I.β)) := by
  have hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) := hside.phase
  set w := Gauges.worldKey kind o 0
  set R := Closure.Improvement.phasedRadius I
  let ω₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
  let u : Fin (I.plan.phaseSize : ℕ) → ℤ × ℤ := fun a => Closure.Improvement.phasedRegistration I a
    (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x) (Access.withPhases I π ω₀)
  let v : Fin (I.plan.phaseSize : ℕ) → ℤ × ℤ := fun a => Closure.Improvement.phasedRegistration I a
    (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x') (Access.withPhases I π ω₀)
  have hu (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : Closure.Improvement.phasedRegistration I a
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x) (Access.withPhases I π ω) =
      u a := phasedRegistration_eq_of_key I a _ _ _ rfl
  have hv (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : Closure.Improvement.phasedRegistration I a
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x') (Access.withPhases I π ω) =
      v a := phasedRegistration_eq_of_key I a _ _ _ rfl
  have hbu (a : Fin (I.plan.phaseSize : ℕ)) : x.1 ≤ (u a).1 ∧ (u a).1 ≤ x.1 + 1 ∧
      x.2 + Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift I a ≤ (u a).2 ∧
      (u a).2 ≤ x.2 + Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift I a + 1 :=
    phasedRegistration_marked I hdiv kind o a x (Access.withPhases I π ω₀)
  have hbv (a : Fin (I.plan.phaseSize : ℕ)) : x'.1 ≤ (v a).1 ∧ (v a).1 ≤ x'.1 + 1 ∧
      x'.2 + Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift I a ≤ (v a).2 ∧
      (v a).2 ≤ x'.2 + Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift I a + 1 :=
    phasedRegistration_marked I hdiv kind o a x' (Access.withPhases I π ω₀)
  have hs (a : Fin (I.plan.phaseSize : ℕ)) :=
    Recipes.Integrator.LinkCoding.MomentEstimates.registrationShift_bounds I a
  let c : Fin (I.plan.phaseSize : ℕ) → Option MarkOffset := fun a => some ⟨x - u a, by
    obtain ⟨b1, b2, b3, b4⟩ := hbu a
    obtain ⟨s1, s2⟩ := hs a
    exact ⟨abs_le.mpr ⟨by simp only [Prod.fst_sub]; omega, by simp only [Prod.fst_sub]; omega⟩,
      abs_le.mpr ⟨by simp only [Prod.snd_sub]; omega, by simp only [Prod.snd_sub]; omega⟩⟩⟩
  let c' : Fin (I.plan.phaseSize : ℕ) → Option MarkOffset := fun a => some ⟨x' - v a, by
    obtain ⟨b1, b2, b3, b4⟩ := hbv a
    obtain ⟨s1, s2⟩ := hs a
    exact ⟨abs_le.mpr ⟨by simp only [Prod.fst_sub]; omega, by simp only [Prod.fst_sub]; omega⟩,
      abs_le.mpr ⟨by simp only [Prod.snd_sub]; omega, by simp only [Prod.snd_sub]; omega⟩⟩⟩
  have hc (a : Fin (I.plan.phaseSize : ℕ)) : phasedFamily hPF hp hMoment hμ I π kind o a (u a) (c a) =
      fixedMarked hPF hp hMoment hμ I π w x := by
    show fixedMarked hPF hp hMoment hμ I π w (u a + (x - u a)) = _
    rw [add_sub_cancel]
  have hc' (a : Fin (I.plan.phaseSize : ℕ)) :
      phasedFamily hPF hp hMoment hμ I π kind o a (v a) (c' a) =
        fixedMarked hPF hp hMoment hμ I π w x' := by
    show fixedMarked hPF hp hMoment hμ I π w (v a + (x' - v a)) = _
    rw [add_sub_cancel]
  have hG := phasedGauge_withPhases_ae hPF hp hMoment hμ I hdiv π kind o x u c hu hc
  have hG' := phasedGauge_withPhases_ae hPF hp hMoment hμ I hdiv π kind o x' v c' hv hc'
  set CG := fun (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (d : Option MarkOffset) =>
    Recipes.Integrator.LinkCoding.MomentEstimates.conditionalGauge (F := F) I (Gauges.cell I w a)
      (phasedFamily hPF hp hMoment hμ I π kind o a) none R z d with hCG
  set f : Fin (I.plan.phaseSize : ℕ) → I.Ω → ℝ := fun a ω =>
    CG a (v a) (c' a) ω - CG a (u a) (c a) ω -
      phasedFamily hPF hp hMoment hμ I π kind o a (v a) (c' a) ω +
      phasedFamily hPF hp hMoment hμ I π kind o a (u a) (c a) ω with hf
  have hfi (a : Fin (I.plan.phaseSize : ℕ)) : Integrable (f a) (I.Q F) :=
    (((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_conditionalGauge I _ _ _ _ _ _).sub
      (Recipes.Integrator.LinkCoding.MomentEstimates.integrable_conditionalGauge I _ _ _ _ _ _)).sub
      (integrable_phasedFamily hPF hp hMoment hμ I hdiv π kind o a _ _)).add
      (integrable_phasedFamily hPF hp hMoment hμ I hdiv π kind o a _ _)
  have hm : (I.plan.phaseSize : ℝ) ≠ 0 := by positivity
  have heq : (fun ω => gaugeIncrement hPF hp hMoment hμ I
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x)
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x')
      (Access.withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ), f a ω) / (I.plan.phaseSize : ℝ) := by
    filter_upwards [hG, hG'] with ω h h'
    simp only [gaugeIncrement]
    rw [h, h']
    simp only [hf, hc, hc', fixedMarked, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hB (a : Fin (I.plan.phaseSize : ℕ)) :
      (∫ ω, |f a ω| ∂I.Q F) ≤ 3 * (16 * (R : ℝ) + 6) * (6 * (51 * I.β)) := by
    obtain ⟨b1, b2, b3, b4⟩ := hbu a
    obtain ⟨d1, d2, d3, d4⟩ := hbv a
    have a1 := le_abs_self (x.1 - x'.1)
    have a2 := neg_le_abs (x.1 - x'.1)
    have a3 := le_abs_self (x.2 - x'.2)
    have a4 := neg_le_abs (x.2 - x'.2)
    have hd1 : |(u a).1 - (v a).1| ≤ |x.1 - x'.1| + 1 := abs_le.mpr ⟨by omega, by omega⟩
    have hd2 : |(u a).2 - (v a).2| ≤ |x.2 - x'.2| + 1 := abs_le.mpr ⟨by omega, by omega⟩
    obtain ⟨t, ht1, ht2⟩ := exists_three_split (u := u a) (v := v a) (by omega)
    have hloc := phasedFamily_localIncrement hPF hp hMoment hμ I hside π kind o a
    have hVi := integrable_phasedFamily hPF hp hMoment hμ I hdiv π kind o a
    have e1 := Recipes.Integrator.LinkCoding.MomentEstimates.conditionalGauge_increment_le I
      (Gauges.cell I w a) (phasedFamily hPF hp hMoment hμ I π kind o a) hVi none (I.plan.H + 3)
      (6 * (51 * I.β)) hloc (u a) t (c a) none ht1
    have e2 := Recipes.Integrator.LinkCoding.MomentEstimates.conditionalGauge_two_steps I
      (Gauges.cell I w a) (phasedFamily hPF hp hMoment hμ I π kind o a) hVi none (I.plan.H + 3)
      (6 * (51 * I.β)) hloc t (v a) none (c' a) ht2
    simp only [] at e1 e2
    set A : I.Ω → ℝ := fun ω => CG a (v a) (c' a) ω - CG a t none ω -
      phasedFamily hPF hp hMoment hμ I π kind o a (v a) (c' a) ω +
      phasedFamily hPF hp hMoment hμ I π kind o a t none ω with hA
    set B : I.Ω → ℝ := fun ω => CG a t none ω - CG a (u a) (c a) ω -
      phasedFamily hPF hp hMoment hμ I π kind o a t none ω +
      phasedFamily hPF hp hMoment hμ I π kind o a (u a) (c a) ω with hB'
    have hAi : Integrable A (I.Q F) :=
      (((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_conditionalGauge I _ _ _ _ _ _).sub
        (Recipes.Integrator.LinkCoding.MomentEstimates.integrable_conditionalGauge I _ _ _ _ _ _)).sub
        (hVi _ _)).add (hVi _ _)
    have hBi : Integrable B (I.Q F) :=
      (((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_conditionalGauge I _ _ _ _ _ _).sub
        (Recipes.Integrator.LinkCoding.MomentEstimates.integrable_conditionalGauge I _ _ _ _ _ _)).sub
        (hVi _ _)).add (hVi _ _)
    have eA : (∫ ω, |A ω| ∂I.Q F) ≤ 2 * (16 * (R : ℝ) + 6) * (6 * (51 * I.β)) := e2
    have eB : (∫ ω, |B ω| ∂I.Q F) ≤ (16 * (R : ℝ) + 6) * (6 * (51 * I.β)) := e1
    calc (∫ ω, |f a ω| ∂I.Q F) ≤ ∫ ω, (|A ω| + |B ω|) ∂I.Q F := by
          refine integral_mono (hfi a).abs (hAi.abs.add hBi.abs) fun ω => ?_
          have : f a ω = A ω + B ω := by simp only [hf, hA, hB']; ring
          rw [this]
          exact abs_add_le _ _
      _ = (∫ ω, |A ω| ∂I.Q F) + ∫ ω, |B ω| ∂I.Q F := integral_add hAi.abs hBi.abs
      _ ≤ _ := by linarith only [eA, eB]
  constructor
  · exact ((integrable_finsetSum _ fun a _ => hfi a).div_const _).congr heq.symm
  · calc (∫ ω, |gaugeIncrement hPF hp hMoment hμ I
          (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x)
          (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w x')
          (Access.withPhases I π ω)| ∂I.Q F)
        = ∫ ω, |(∑ a : Fin (I.plan.phaseSize : ℕ), f a ω) / (I.plan.phaseSize : ℝ)| ∂I.Q F :=
          integral_congr_ae (heq.fun_comp abs)
      _ ≤ _ := Recipes.Integrator.LinkCoding.MomentEstimates.integral_abs_offset_average_le I f hfi
          _ hB

/-- **The mean of the phased negative-link envelope.** -/
theorem integral_phasedNegativeEnvelope_le (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (hH : 66 ≤ I.plan.H)
    (kind : WorldKind) (o : Fin 2) :
    (∫ ω, Closure.phasedNegativeEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o 0) ω ∂I.Q F) ≤
      Closure.phasedNegativeConstant I.plan.H * I.β := by
  have hside : Recipes.Integrator.LinkCoding.MomentEstimates.MeanSide I I.plan.H :=
    ⟨hH, rfl, hdiv, hfine⟩
  set w := Gauges.worldKey kind o 0
  set R := Closure.Improvement.phasedRadius I
  set B := 3 * (16 * (R : ℝ) + 6) * (6 * (51 * I.β)) with hBdef
  let E : ℤ × ℤ → I.Ω → ℝ := fun z ω => Closure.phasedMarkedError hPF hp hMoment hμ I w z ω
  have hGi (l : I.Λ) : Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F) :=
    (integrable_phasedProjectedGauge hPF hp hMoment hμ I l).congr
      (phasedGauge_ae_projected hPF hp hMoment hμ I l).symm
  have hE (z : ℤ × ℤ) : Integrable (E z) (I.Q F) :=
    (hGi _).sub (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _)
  have hinc (z z' : ℤ × ℤ) (hz : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1) :
      (∫ ω, |E z ω - E z' ω| ∂I.Q F) ≤ B := by
    have h := phase_average_increment hPF hp hMoment hμ I hdiv
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w z)
      (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w z') (K := B)
      (fun π => fixed_marked_increment hPF hp hMoment hμ I hside π kind o z z' hz)
    have hpt (ω : I.Ω) : |E z ω - E z' ω| = |gaugeIncrement hPF hp hMoment hμ I
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w z)
        (Recipes.Integrator.LinkCoding.MomentEstimates.markedLabel I w z') ω| := by
      rw [abs_sub_comm]
      congr 1
      simp only [E, Closure.phasedMarkedError, gaugeIncrement]
      ring
    simp only [hpt]
    exact h.2
  have hA := Recipes.Integrator.LinkCoding.MomentEstimates.integral_anchorErrorEnvelope_le I E hE B
    hinc
  have hAi := Recipes.Integrator.LinkCoding.MomentEstimates.integrable_anchorErrorEnvelope I E hE
  have hD (j : ℤ) := Recipes.Integrator.LinkCoding.MomentEstimates.integrable_wallDefectEnvelope hPF
    hp hMoment hμ I w j (-2) 1
  have hcard : ((Finset.Icc (-2 : ℤ) 1).card : ℝ) = 4 := by norm_num
  have hd (j : ℤ) : (∫ ω, Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF hp
      hMoment hμ I w j (-2) 1 ω ∂I.Q F) ≤ 4 * I.β := by
    have ht := Recipes.Integrator.LinkCoding.MomentEstimates.integral_wallDefectEnvelope_le hPF hp
      hMoment hμ I w j (-2) 1
    rw [hcard] at ht
    exact ht
  have he := integral_add (hAi.const_mul 2) (((hD 0).add (hD 1)).const_mul 3)
  simp only [Pi.add_apply] at he
  change (∫ ω, 2 * Recipes.Integrator.LinkCoding.MomentEstimates.anchorErrorEnvelope
      (fun z => E z ω) + 3 * (Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope hPF
        hp hMoment hμ I w 0 (-2) 1 ω + Recipes.Integrator.LinkCoding.MomentEstimates.wallDefectEnvelope
          hPF hp hMoment hμ I w 1 (-2) 1 ω) ∂I.Q F) ≤ _
  rw [he, integral_const_mul, integral_const_mul, integral_add (hD 0) (hD 1)]
  have hβ := I.β_pos
  have hR : (0 : ℝ) ≤ 16 * (R : ℝ) + 6 := by positivity
  have hRB : 0 ≤ (16 * (R : ℝ) + 6) * I.β := mul_nonneg hR hβ.le
  have hgoal : Closure.phasedNegativeConstant I.plan.H * I.β =
      (4000000 * (16 * (R : ℝ) + 6) + 10000) * I.β := by
    simp only [Closure.phasedNegativeConstant,
      Recipes.Integrator.LinkCoding.MomentEstimates.negativeMeanConstant, R,
      Closure.Improvement.phasedRadius]
    ring
  rw [hgoal]
  have hd0 := hd 0
  have hd1 := hd 1
  rw [hBdef] at hA
  nlinarith [hA, hd0, hd1, hRB]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts
