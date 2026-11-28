/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.WallRegistration
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Averaging
import Mathlib.Tactic

/-! # The fixed-phase gauge increment

At a phase template each mesh term of the phased gauge is the conditional-expectation gauge of the
finite-cell lemma for the family `famV` of potentials registered at every index, up to a correction:
the phased reference at `z + q_H` may be registered one row below the family's reference there
(`meshTermT_ae_eq`). The correction is the centered window projection of a difference whose comparison
lives at distance `4R` from the window, so its mean is at most `2ε` (`correction_le`). The proved
abstract estimate `conditionalGauge_increment_le` (radius `H + 3`, so `R = phasedRadius`) bounds the
rest by `(16R + 6)ε`; averaging over the meshes gives the gauge-minus-potential increment bound
`(16R + 10)·2·Cnet·β` (`gauge_increment_template`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem referenceOffset_phasedRadius (I : Run P p S) :
    (4 * ((phasedRadius I : ℕ) : ℤ), 4 * ((phasedRadius I : ℕ) : ℤ)) =
      referenceOffset (phasedRadius I) := by
  simp [referenceOffset]

theorem cellSquare_eq_square (R : ℕ) (z : ℤ × ℤ) : cellSquare R z = Fields.square R z := rfl

section Template

variable (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω₀ : I.Ω)

/-- The mesh-`a` term of the phased gauge of `l` at the template. -/
def meshTermT (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : ℝ :=
  (∫ x, Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) ∂I.Q F) +
    signedKernel (I.Q F)
      ({i | Gauges.cell I (labelWorld l) a i ∈
        Fields.square (phasedRadius I) (regT I π ω₀ a l)} ∪ Fields.phaseCoordinates (I := I))
      (fun x => Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) -
        Gauges.potential hPF hp hMoment hμ I
          (refT I π ω₀ a (labelWorld l) (regT I π ω₀ a l + referenceOffset (phasedRadius I)))
          (withPhases I π x)) ω -
    ∫ x, (Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a (labelWorld l) (regT I π ω₀ a l + referenceOffset (phasedRadius I)))
        (withPhases I π x)) ∂I.Q F

/-- **The phased gauge at a template is the mesh average of the template mesh terms.** -/
theorem phasedGauge_withPhases_eq (l : I.Λ) (ω : I.Ω) :
    phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) =
      (∑ a, meshTermT hPF hp hMoment hμ I π ω₀ l a ω) / (I.plan.phaseSize : ℝ) := by
  unfold phasedGauge
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [regT_eq I π ω₀ a l ω, signedKernel_phase_withPhases, signedKernel_phase_withPhases,
    signedKernel_union_withPhases]
  simp only [phasedReference_withPhases I π ω₀ a, referenceOffset_phasedRadius, meshTermT]

/-- **A template mesh term is the finite-cell gauge of the family plus the reference correction.** -/
theorem meshTermT_ae_eq (a : Fin (I.plan.phaseSize : ℕ)) (L : I.Λ) :
    (fun ω => meshTermT hPF hp hMoment hμ I π ω₀ L a ω) =ᵐ[I.Q F]
      fun ω => conditionalGauge (F := F) I (Gauges.cell I (labelWorld L) a)
          (famV I π ω₀ a (labelWorld L) hPF hp hMoment hμ) none (phasedRadius I)
          (regT I π ω₀ a L) (some L) ω +
        phaseProjection (F := F) I
          (windowSigma I (Gauges.cell I (labelWorld L) a)
            (cellSquare (phasedRadius I) (regT I π ω₀ a L)))
          (fun x => Gauges.potential hPF hp hMoment hμ I
              (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
              (withPhases I π x) -
            Gauges.potential hPF hp hMoment hμ I
              (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
              (withPhases I π x)) ω := by
  have mL := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I L
  have mE := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I
    (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
  have mR := Recipes.Integrator.measurable_potential hPF hp hMoment hμ I
    (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
  obtain ⟨A, hA⟩ : ∃ A : I.Ω → ℝ,
      A = fun x => Gauges.potential hPF hp hMoment hμ I L (withPhases I π x) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : I.Ω → ℝ, B = fun x => Gauges.potential hPF hp hMoment hμ I
      (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
      (withPhases I π x) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : I.Ω → ℝ, C = fun x => Gauges.potential hPF hp hMoment hμ I
      (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
      (withPhases I π x) := ⟨_, rfl⟩
  have iA : Integrable A (I.Q F) := hA ▸ integrable_potential_withPhases hPF hp hMoment hμ I π L
  have iB : Integrable B (I.Q F) := hB ▸ integrable_potential_withPhases hPF hp hMoment hμ I π _
  have iC : Integrable C (I.Q F) := hC ▸ integrable_potential_withPhases hPF hp hMoment hμ I π _
  have hfA : famV I π ω₀ a (labelWorld L) hPF hp hMoment hμ (regT I π ω₀ a L) (some L) = A := by
    rw [hA]
    funext x
    simp only [famV, famLab_self I π ω₀ a (labelWorld L) L rfl]
  have hfB : famV I π ω₀ a (labelWorld L) hPF hp hMoment hμ
      (regT I π ω₀ a L + referenceOffset (phasedRadius I)) none = B := by
    rw [hB]
    rfl
  have iA' := integrable_potential_withPhases hPF hp hMoment hμ I π L
  have iB' := integrable_potential_withPhases hPF hp hMoment hμ I π
    (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
  have iC' := integrable_potential_withPhases hPF hp hMoment hμ I π
    (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
  have h1 := condExp_phase_withPhases I π mL iA'
  have h2 := condExp_phase_withPhases I π (mL.sub mE) (iA'.sub iB')
  have h3 := condExp_phase_withPhases I π (mE.sub mR) (iB'.sub iC')
  have h4 := condExp_add (iA.sub iB) (iB.sub iC)
    (windowSigma I (Gauges.cell I (labelWorld L) a) (cellSquare (phasedRadius I) (regT I π ω₀ a L)))
  have h5 := condExp_window_withPhases I π (Gauges.cell I (labelWorld L) a)
    (cellSquare (phasedRadius I) (regT I π ω₀ a L)) (mL.sub mR) (iA'.sub iC')
  beta_reduce at h2 h3 h5
  rw [← hA] at h1
  have eAB : (fun x => Gauges.potential hPF hp hMoment hμ I L (withPhases I π x) -
      Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
        (withPhases I π x)) = A - B := by rw [hA, hB]; rfl
  have eBC : (fun x => Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
        (withPhases I π x) -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
        (withPhases I π x)) = B - C := by rw [hB, hC]; rfl
  have eAC : (fun x => Gauges.potential hPF hp hMoment hμ I L (withPhases I π x) -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I)))
        (withPhases I π x)) = A - C := by rw [hA, hC]; rfl
  have eAB' : (fun x => (Gauges.potential hPF hp hMoment hμ I L -
      Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I))))
        (withPhases I π x)) = A - B := by rw [hA, hB]; rfl
  have eBC' : (fun x => (Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I))) -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I))))
        (withPhases I π x)) = B - C := by rw [hB, hC]; rfl
  have eAC' : (fun x => (Gauges.potential hPF hp hMoment hμ I L -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a (labelWorld L) (regT I π ω₀ a L + referenceOffset (phasedRadius I))))
        (withPhases I π x)) = A - C := by rw [hA, hC]; rfl
  rw [eAB'] at h2
  rw [eBC'] at h3
  rw [eAC', cellSquare_eq_square] at h5
  have hsum : (A - B) + (B - C) = A - C := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsum] at h4
  have h6 : integral (I.Q F) (A - C) = integral (I.Q F) (A - B) + integral (I.Q F) (B - C) := by
    rw [← integral_add (iA.sub iB) (iB.sub iC)]
    congr 1
    funext x
    simp only [Pi.sub_apply]
    ring
  filter_upwards [h1, h2, h3, h4, h5] with ω e1 e2 e3 e4 e5
  simp only [conditionalGauge, phaseProjection, hfA, hfB]
  rw [eBC]
  unfold meshTermT
  rw [← hA, eAC]
  simp only [Pi.add_apply] at e4
  rw [cellSquare_eq_square] at e4 ⊢
  linarith [e1, e2, e3, e4, e5, h6]

omit [IsProbabilityMeasure F] in
theorem integral_abs_add_sub_le (I : Run P p S) {f g h : I.Ω → ℝ} (hf : Integrable f (I.Q F))
    (hg : Integrable g (I.Q F)) (hh : Integrable h (I.Q F)) :
    (∫ ω, |f ω + g ω - h ω| ∂I.Q F) ≤
      (∫ ω, |f ω| ∂I.Q F) + (∫ ω, |g ω| ∂I.Q F) + ∫ ω, |h ω| ∂I.Q F := by
  calc (∫ ω, |f ω + g ω - h ω| ∂I.Q F)
      ≤ ∫ ω, (|f ω| + |g ω| + |h ω|) ∂I.Q F :=
        integral_mono ((hf.add hg).sub hh).abs ((hf.abs.add hg.abs).add hh.abs)
          (fun ω => (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    _ = (∫ ω, (|f ω| + |g ω|) ∂I.Q F) + ∫ ω, |h ω| ∂I.Q F :=
        integral_add (hf.abs.add hg.abs) hh.abs
    _ = _ := by
      rw [show (∫ ω, (|f ω| + |g ω|) ∂I.Q F) = (∫ ω, |f ω| ∂I.Q F) + ∫ ω, |g ω| ∂I.Q F from
        integral_add hf.abs hg.abs]

/-- **The reference correction is small**: its comparison lives at distance `4R` from the window. -/
theorem correction_le (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hcomp : ∀ (a : Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ), labelWorld l = labelWorld l' →
      ∀ z : ℤ × ℤ, (∀ ω, phasedRegistration I a l (withPhases I π ω) = z) →
      (∀ ω, |(phasedRegistration I a l (withPhases I π ω)).1 -
          (phasedRegistration I a l' (withPhases I π ω)).1| +
        |(phasedRegistration I a l (withPhases I π ω)).2 -
          (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) →
      ∃ e : I.Ω → ℝ,
        Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈
          Fields.square (I.plan.H + 2) z}] e ∧
        Integrable e (I.Q F) ∧
        (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤
            2 * I.plan.Cnet * I.β)
    (a : Fin (I.plan.phaseSize : ℕ)) (w : WorldKey) (z : ℤ × ℤ) :
    (∫ ω, |phaseProjection (F := F) I
        (windowSigma I (Gauges.cell I w a) (cellSquare (phasedRadius I) z))
        (fun x => Gauges.potential hPF hp hMoment hμ I
            (exT I π ω₀ a w (z + referenceOffset (phasedRadius I))) (withPhases I π x) -
          Gauges.potential hPF hp hMoment hμ I
            (refT I π ω₀ a w (z + referenceOffset (phasedRadius I))) (withPhases I π x)) ω| ∂I.Q F) ≤
      2 * (2 * I.plan.Cnet * I.β) := by
  obtain ⟨e, hem, hei, he⟩ := hcomp a (exT I π ω₀ a w (z + referenceOffset (phasedRadius I)))
    (refT I π ω₀ a w (z + referenceOffset (phasedRadius I)))
    (by rw [exT_world, refT_world]) (z + referenceOffset (phasedRadius I))
    (fun ω => (regT_eq I π ω₀ a _ ω).trans (regT_exT I π ω₀ a w hdiv _))
    (fun ω => by
      rw [regT_eq I π ω₀ a _ ω, regT_eq I π ω₀ a _ ω]
      exact exT_refT_close I π ω₀ a w hdiv _)
  rw [exT_world] at hem
  have hmw : Measurable[windowSigma I (Gauges.cell I w a)
      (cellSquare (I.plan.H + 2) (z + referenceOffset (phasedRadius I)))] e :=
    hem.mono le_sup_left le_rfl
  have hneg : Measurable[windowSigma I (Gauges.cell I w a)
      (cellSquare (I.plan.H + 2) (z + referenceOffset (phasedRadius I)))] (fun x => -e x) :=
    measurable_neg.comp hmw
  have hdisj : Disjoint (cellSquare (phasedRadius I) z)
      (cellSquare (I.plan.H + 2) (z + referenceOffset (phasedRadius I))) :=
    (square_reference_disjoint (H := I.plan.H + 2) (R := phasedRadius I)
      (by unfold phasedRadius; omega) (by simp)).symm
  have hzero := phaseProjection_eq_zero_of_disjoint (F := F) I (Gauges.cell I w a) hdisj hneg hei.neg
  have iB := integrable_potential_withPhases hPF hp hMoment hμ I π
    (exT I π ω₀ a w (z + referenceOffset (phasedRadius I)))
  have iC := integrable_potential_withPhases hPF hp hMoment hμ I π
    (refT I π ω₀ a w (z + referenceOffset (phasedRadius I)))
  have hbd := integral_abs_phaseProjection_le_of_eq_zero (F := F) I (iB.sub iC) hei.neg hzero
  refine hbd.trans ?_
  have heq : ∀ ω, (Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a w (z + referenceOffset (phasedRadius I))) (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a w (z + referenceOffset (phasedRadius I))) (withPhases I π ω)) - -e ω =
      e ω - (Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a w (z + referenceOffset (phasedRadius I))) (withPhases I π ω) -
      Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a w (z + referenceOffset (phasedRadius I))) (withPhases I π ω)) := fun ω => by ring
  simp only [Pi.sub_apply, Pi.neg_apply, heq]
  linarith

/-- **The mesh-`a` increment bound.** -/
theorem meshTerm_increment_le (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hcomp : ∀ (a : Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ), labelWorld l = labelWorld l' →
      ∀ z : ℤ × ℤ, (∀ ω, phasedRegistration I a l (withPhases I π ω) = z) →
      (∀ ω, |(phasedRegistration I a l (withPhases I π ω)).1 -
          (phasedRegistration I a l' (withPhases I π ω)).1| +
        |(phasedRegistration I a l (withPhases I π ω)).2 -
          (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) →
      ∃ e : I.Ω → ℝ,
        Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈
          Fields.square (I.plan.H + 2) z}] e ∧
        Integrable e (I.Q F) ∧
        (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤
            2 * I.plan.Cnet * I.β)
    (a : Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ) (hw : labelWorld l = labelWorld l')
    (hnb : |(regT I π ω₀ a l).1 - (regT I π ω₀ a l').1| +
      |(regT I π ω₀ a l).2 - (regT I π ω₀ a l').2| ≤ 1) :
    Integrable (fun ω => meshTermT hPF hp hMoment hμ I π ω₀ l' a ω -
      meshTermT hPF hp hMoment hμ I π ω₀ l a ω -
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))) (I.Q F) ∧
    (∫ ω, |meshTermT hPF hp hMoment hμ I π ω₀ l' a ω -
      meshTermT hPF hp hMoment hμ I π ω₀ l a ω -
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤
      (16 * (phasedRadius I : ℝ) + 10) * (2 * I.plan.Cnet * I.β) := by
  have hV := integrable_famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ
  have hloc := localIncrement_famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ hdiv (hcomp a)
  have hmain := conditionalGauge_increment_le I (Gauges.cell I (labelWorld l) a)
    (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) hV none (I.plan.H + 3) _ hloc
    (regT I π ω₀ a l) (regT I π ω₀ a l') (some l) (some l') hnb
  dsimp only at hmain
  change (∫ ω, |conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
      (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I) (regT I π ω₀ a l')
        (some l') ω -
    conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
      (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I) (regT I π ω₀ a l)
        (some l) ω -
    famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ (regT I π ω₀ a l') (some l') ω +
    famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ (regT I π ω₀ a l) (some l) ω| ∂I.Q F) ≤
      (16 * (phasedRadius I : ℝ) + 6) * (2 * I.plan.Cnet * I.β) at hmain
  have hfl : famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ (regT I π ω₀ a l) (some l) =
      fun x => Gauges.potential hPF hp hMoment hμ I l (withPhases I π x) := by
    funext x
    simp only [famV, famLab_self I π ω₀ a (labelWorld l) l rfl]
  have hfl' : famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ (regT I π ω₀ a l') (some l') =
      fun x => Gauges.potential hPF hp hMoment hμ I l' (withPhases I π x) := by
    funext x
    simp only [famV, famLab_self I π ω₀ a (labelWorld l) l' hw.symm]
  rw [hfl, hfl'] at hmain
  have e1 := meshTermT_ae_eq hPF hp hMoment hμ I π ω₀ a l
  have e2 := meshTermT_ae_eq hPF hp hMoment hμ I π ω₀ a l'
  rw [← hw] at e2
  have hc1 := correction_le hPF hp hMoment hμ I π ω₀ hdiv hcomp a (labelWorld l) (regT I π ω₀ a l)
  have hc2 := correction_le hPF hp hMoment hμ I π ω₀ hdiv hcomp a (labelWorld l) (regT I π ω₀ a l')
  have iG := integrable_conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
    (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I)
  have iL := integrable_potential_withPhases hPF hp hMoment hμ I π l
  have iL' := integrable_potential_withPhases hPF hp hMoment hμ I π l'
  have iX : Integrable (fun ω => conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
      (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I) (regT I π ω₀ a l')
        (some l') ω -
    conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
      (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I) (regT I π ω₀ a l)
        (some l) ω -
    Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) +
    Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) (I.Q F) :=
    (((iG _ _).sub (iG _ _)).sub iL').add iL
  have iP := fun z => integrable_phaseProjection (F := F) I
    (windowSigma I (Gauges.cell I (labelWorld l) a) (cellSquare (phasedRadius I) z))
    (fun x => Gauges.potential hPF hp hMoment hμ I
        (exT I π ω₀ a (labelWorld l) (z + referenceOffset (phasedRadius I))) (withPhases I π x) -
      Gauges.potential hPF hp hMoment hμ I
        (refT I π ω₀ a (labelWorld l) (z + referenceOffset (phasedRadius I))) (withPhases I π x))
  have hid : (fun ω => meshTermT hPF hp hMoment hμ I π ω₀ l' a ω -
      meshTermT hPF hp hMoment hμ I π ω₀ l a ω -
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))) =ᵐ[I.Q F]
      fun ω => (conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
          (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I)
            (regT I π ω₀ a l') (some l') ω -
        conditionalGauge (F := F) I (Gauges.cell I (labelWorld l) a)
          (famV I π ω₀ a (labelWorld l) hPF hp hMoment hμ) none (phasedRadius I)
            (regT I π ω₀ a l) (some l) ω -
        Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) +
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω)) +
        phaseProjection (F := F) I
          (windowSigma I (Gauges.cell I (labelWorld l) a)
            (cellSquare (phasedRadius I) (regT I π ω₀ a l')))
          (fun x => Gauges.potential hPF hp hMoment hμ I
              (exT I π ω₀ a (labelWorld l) (regT I π ω₀ a l' + referenceOffset (phasedRadius I)))
              (withPhases I π x) -
            Gauges.potential hPF hp hMoment hμ I
              (refT I π ω₀ a (labelWorld l) (regT I π ω₀ a l' + referenceOffset (phasedRadius I)))
              (withPhases I π x)) ω -
        phaseProjection (F := F) I
          (windowSigma I (Gauges.cell I (labelWorld l) a)
            (cellSquare (phasedRadius I) (regT I π ω₀ a l)))
          (fun x => Gauges.potential hPF hp hMoment hμ I
              (exT I π ω₀ a (labelWorld l) (regT I π ω₀ a l + referenceOffset (phasedRadius I)))
              (withPhases I π x) -
            Gauges.potential hPF hp hMoment hμ I
              (refT I π ω₀ a (labelWorld l) (regT I π ω₀ a l + referenceOffset (phasedRadius I)))
              (withPhases I π x)) ω := by
    filter_upwards [e1, e2] with ω h1 h2
    rw [h1, h2]
    ring
  have iR := (iX.add (iP (regT I π ω₀ a l'))).sub (iP (regT I π ω₀ a l))
  refine ⟨iR.congr hid.symm, ?_⟩
  calc _ = _ := integral_congr_ae (hid.fun_comp abs)
    _ ≤ _ := integral_abs_add_sub_le I iX (iP (regT I π ω₀ a l')) (iP (regT I π ω₀ a l))
    _ ≤ (16 * (phasedRadius I : ℝ) + 6) * (2 * I.plan.Cnet * I.β) + 2 * (2 * I.plan.Cnet * I.β) +
        2 * (2 * I.plan.Cnet * I.β) := add_le_add (add_le_add hmain hc2) hc1
    _ = _ := by ring

end Template

/-! ### The fixed-phase gauge increment -/

/-- **The gauge-minus-potential increment of two labels that are neighbours in every mesh
has mean at most `(16R + 10)·2·Cnet·β` at every phase template.** -/
theorem gauge_increment_template (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (hcomp : ∀ (a : Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ), labelWorld l = labelWorld l' →
      ∀ z : ℤ × ℤ, (∀ ω, phasedRegistration I a l (withPhases I π ω) = z) →
      (∀ ω, |(phasedRegistration I a l (withPhases I π ω)).1 -
          (phasedRegistration I a l' (withPhases I π ω)).1| +
        |(phasedRegistration I a l (withPhases I π ω)).2 -
          (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) →
      ∃ e : I.Ω → ℝ,
        Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈
          Fields.square (I.plan.H + 2) z}] e ∧
        Integrable e (I.Q F) ∧
        (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤
            2 * I.plan.Cnet * I.β)
    (l l' : I.Λ) (hw : labelWorld l = labelWorld l')
    (hnb : ∀ a ω, |(phasedRegistration I a l (withPhases I π ω)).1 -
        (phasedRegistration I a l' (withPhases I π ω)).1| +
      |(phasedRegistration I a l (withPhases I π ω)).2 -
        (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) :
    Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω) -
      phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) -
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))) (I.Q F) ∧
    (∫ ω, |phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω) -
      phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) -
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤
      (16 * (phasedRadius I : ℝ) + 10) * (2 * I.plan.Cnet) * I.β := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (I.Q F)
  let f : Fin (I.plan.phaseSize : ℕ) → I.Ω → ℝ := fun a ω =>
    meshTermT hPF hp hMoment hμ I π ω₀ l' a ω - meshTermT hPF hp hMoment hμ I π ω₀ l a ω -
      (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))
  have hb := fun a => meshTerm_increment_le hPF hp hMoment hμ I π ω₀ hdiv hcomp a l l' hw (hnb a ω₀)
  have hm : (I.plan.phaseSize : ℝ) ≠ 0 := by positivity
  have heq : (fun ω => phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω) -
      phasedGauge hPF hp hMoment hμ I l (withPhases I π ω) -
        (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω) -
          Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))) =
      fun ω => (∑ a, f a ω) / (I.plan.phaseSize : ℝ) := by
    funext ω
    rw [phasedGauge_withPhases_eq hPF hp hMoment hμ I π ω₀ l' ω,
      phasedGauge_withPhases_eq hPF hp hMoment hμ I π ω₀ l ω]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hpt := congrFun heq
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (integrable_finsetSum _ fun a _ => (hb a).1).div_const _
  · calc _ = ∫ ω, |(∑ a, f a ω) / (I.plan.phaseSize : ℝ)| ∂I.Q F := by
          congr 1
          funext ω
          rw [hpt ω]
      _ ≤ (16 * (phasedRadius I : ℝ) + 10) * (2 * I.plan.Cnet * I.β) :=
          integral_abs_offset_average_le I f (fun a => (hb a).1) _ fun a => (hb a).2
      _ = _ := by ring

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
