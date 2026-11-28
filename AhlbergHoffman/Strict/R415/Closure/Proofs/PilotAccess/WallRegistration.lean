/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TemplateKernels
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Interpolation
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseSteps
import Mathlib.Tactic

/-! # Registrations of wall labels and a family of labels at every index

A period step along a canonical wall moves its marked label's registration one row up
(`phasedRegistration_wall_succ`). The phased reference at index `y` is registered at `y` or one
row below it (`phasedRegistration_reference`: the column is exact because the wall index is the
rounded world start plus `y₁`; the row is the rounding of a nearest marked cut). So at a phase template
every index `y` is the registration of an explicit wall label `exT y` (the reference, moved one step
when needed), and the potentials of the labels registered at the indices form a family with the local
increment approximation of the finite-cell lemma (`localIncrement_famV`), from the fixed-phase
comparison.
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

/-! ### Mesh coordinates along periods -/

theorem transverse_ne_self (o : Fin 2) : Gauges.transverse o ≠ o := by
  fin_cases o <;> decide

theorem meshPoint_add_zsmul (I : Run P p S) (w : WorldKey) (X : Plane) (i : Fin 2) (t : ℤ) :
    Gauges.meshPoint I w (X + toPlane (t • I.periods i)) =
      ((Gauges.meshPoint I w X).1 + t * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) (Gauges.orientation w),
        (Gauges.meshPoint I w X).2 +
          t * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) (Gauges.transverse (Gauges.orientation w))) := by
  have h := PilotPrimary.abFrame_periods_vec I i t
  have e : (1 / (I.n : ℝ)) • (X + toPlane (t • I.periods i) - toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • (X - toPlane (Gauges.origin w)) +
        (1 / (I.n : ℝ)) • toPlane (t • I.periods i) := by
    rw [← smul_add]
    congr 1
    abel
  simp only [Gauges.meshPoint, e, map_add, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem meshPoint_add_transverse (I : Run P p S) (w : WorldKey) (X : Plane) (t : ℤ) :
    Gauges.meshPoint I w (X + toPlane (t • I.periods (Gauges.transverse (Gauges.orientation w)))) =
      ((Gauges.meshPoint I w X).1, (Gauges.meshPoint I w X).2 + t) := by
  rw [meshPoint_add_zsmul]
  have h1 : (Pi.single (Gauges.transverse (Gauges.orientation w)) (1 : ℝ) : Fin 2 → ℝ)
      (Gauges.orientation w) = 0 :=
    Pi.single_eq_of_ne (transverse_ne_self _).symm _
  rw [h1, Pi.single_eq_same]
  simp

/-- The mesh column of a wall's actual displacement. -/
theorem meshPoint_displacement_wall_fst (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey) (j : ℤ) (ω : I.Ω) :
    (Gauges.meshPoint I w (toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω))).1 =
      j - Gauges.originColumn I w := by
  have hor := Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy I w j
  have hoff := Recipes.Integrator.LocalComparison.offsetVector_toPlane I hdiv (Gauges.transverse (Gauges.orientation w))
    (Gauges.phase I (Gauges.wallCopy I w j) ω)
  have h1 := PilotPrimary.abFrame_periods_vec I (Gauges.orientation w) j
  have h2 := PilotPrimary.abFrame_periods_vec I (Gauges.transverse (Gauges.orientation w)) 1
  rw [one_smul] at h2
  have hne : (Pi.single (Gauges.transverse (Gauges.orientation w)) (1 : ℝ) : Fin 2 → ℝ)
      (Gauges.orientation w) = 0 :=
    Pi.single_eq_of_ne (transverse_ne_self _).symm _
  simp only [Gauges.meshPoint, Gauges.displacement, hor,
    Recipes.Integrator.LinkCoding.MomentEstimates.nominalOrigin_wallCopy, R418.toPlane_add, hoff]
  rw [show (1 / (I.n : ℝ)) • (toPlane (j • I.periods (Gauges.orientation w)) +
      Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I w j) ω) •
        toPlane (I.periods (Gauges.transverse (Gauges.orientation w))) -
      toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • toPlane (j • I.periods (Gauges.orientation w)) +
        Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I w j) ω) •
          ((1 / (I.n : ℝ)) • toPlane (I.periods (Gauges.transverse (Gauges.orientation w)))) -
        (1 / (I.n : ℝ)) • toPlane (Gauges.origin w) by
    rw [smul_sub, smul_add, smul_comm]]
  simp only [map_sub, map_add, map_smul, h1, h2, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_eq_same, hne, mul_zero, add_zero, mul_one, Gauges.originColumn]

/-! ### Registrations of wall labels -/

theorem phasedRegistration_eq_of_world (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    {w : WorldKey} (hl : labelWorld l = w) (ω : I.Ω) :
    phasedRegistration I a l ω =
      (⌈(Gauges.meshPoint I w (phasedNominalPoint I l ω)).1 - 1 / 2⌉,
        ⌈(Gauges.meshPoint I w (phasedNominalPoint I l ω)).2 - Gauges.phaseFraction I a - 1 / 2⌉) := by
  subst hl
  rfl

theorem phasedNominalPoint_wall (I : Run P p S) (w : WorldKey) (j k : ℤ) (ω : I.Ω) :
    phasedNominalPoint I (w, Gauges.wallCopy I w j, k, 0) ω =
      toPlane (Gauges.displacement I (Gauges.wallCopy I w j) ω) +
        toPlane (k • I.periods (Gauges.transverse (Gauges.orientation w))) := by
  simp only [phasedNominalPoint, Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy,
    R418.toPlane_add]

/-- **A period step along a wall moves its registration one row up.** -/
theorem phasedRegistration_wall_succ (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ))
    (w : WorldKey) (j k : ℤ) (ω : I.Ω) :
    phasedRegistration I a (w, Gauges.wallCopy I w j, k + 1, 0) ω =
      phasedRegistration I a (w, Gauges.wallCopy I w j, k, 0) ω + (0, 1) := by
  rw [phasedRegistration_eq_of_world I a _ (w := w) rfl, phasedRegistration_eq_of_world I a _ (w := w) rfl,
    phasedNominalPoint_wall, phasedNominalPoint_wall, add_smul, R418.toPlane_add, ← add_assoc,
    meshPoint_add_transverse, meshPoint_add_transverse]
  apply Prod.ext
  · simp
  · simp only [Prod.snd_add]
    rw [← Int.ceil_add_one]
    congr 1
    push_cast
    ring

theorem ceil_floor_sub_self (t : ℝ) : ⌈(⌊t⌋ : ℝ) - t⌉ = 0 := by
  rw [Int.ceil_eq_iff]
  constructor
  · have := Int.lt_floor_add_one t
    push_cast
    linarith
  · have := Int.floor_le t
    push_cast
    linarith

theorem ceil_column (y1 : ℤ) (oc : ℝ) :
    ⌈(((y1 + ⌊oc + 1 / 2⌋ : ℤ) : ℝ) - oc) - 1 / 2⌉ = y1 := by
  rw [show (((y1 + ⌊oc + 1 / 2⌋ : ℤ) : ℝ) - oc) - 1 / 2 =
      (y1 : ℝ) + ((⌊oc + 1 / 2⌋ : ℝ) - (oc + 1 / 2)) by push_cast; ring,
    Int.ceil_intCast_add, ceil_floor_sub_self, add_zero]

theorem ceil_reference_row (y2 : ℤ) (Y2 φ : ℝ) :
    y2 - 1 ≤ ⌈Y2 + ((⌈(y2 : ℝ) + φ - Y2 - 1 / 2⌉ : ℤ) : ℝ) - φ - 1 / 2⌉ ∧
      ⌈Y2 + ((⌈(y2 : ℝ) + φ - Y2 - 1 / 2⌉ : ℤ) : ℝ) - φ - 1 / 2⌉ ≤ y2 := by
  have h1 := Int.le_ceil ((y2 : ℝ) + φ - Y2 - 1 / 2)
  have h2 := Int.ceil_lt_add_one ((y2 : ℝ) + φ - Y2 - 1 / 2)
  constructor
  · have h3 : ((y2 - 1 : ℤ) : ℝ) ≤ Y2 + ((⌈(y2 : ℝ) + φ - Y2 - 1 / 2⌉ : ℤ) : ℝ) - φ - 1 / 2 := by
      push_cast
      linarith
    exact Int.cast_le.mp (h3.trans (Int.le_ceil _))
  · exact Int.ceil_le.mpr (by linarith)

/-- **The phased reference at index `y` is registered at `y` or one row below.** -/
theorem phasedRegistration_reference (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (a : Fin (I.plan.phaseSize : ℕ))
    (w : WorldKey) (y : ℤ × ℤ) (ω : I.Ω) :
    (phasedRegistration I a (phasedReference I w a y ω) ω).1 = y.1 ∧
      y.2 - 1 ≤ (phasedRegistration I a (phasedReference I w a y ω) ω).2 ∧
      (phasedRegistration I a (phasedReference I w a y ω) ω).2 ≤ y.2 := by
  have href : phasedReference I w a y ω = (w, Gauges.wallCopy I w (y.1 + Gauges.absoluteStartColumn I w),
      ⌈(y.2 : ℝ) + Gauges.phaseFraction I a - (Gauges.meshPoint I w (toPlane (Gauges.displacement I
        (Gauges.wallCopy I w (y.1 + Gauges.absoluteStartColumn I w)) ω))).2 - 1 / 2⌉, 0) := rfl
  have hcol := meshPoint_displacement_wall_fst I hdiv w (y.1 + Gauges.absoluteStartColumn I w) ω
  rw [href, phasedRegistration_eq_of_world I a _ (w := w) rfl, phasedNominalPoint_wall,
    meshPoint_add_transverse]
  generalize Gauges.meshPoint I w (toPlane (Gauges.displacement I
    (Gauges.wallCopy I w (y.1 + Gauges.absoluteStartColumn I w)) ω)) = Y at hcol ⊢
  refine ⟨?_, ?_, ?_⟩
  · show ⌈Y.1 - 1 / 2⌉ = y.1
    rw [hcol]
    exact ceil_column y.1 (Gauges.originColumn I w)
  · exact (ceil_reference_row y.2 Y.2 (Gauges.phaseFraction I a)).1
  · exact (ceil_reference_row y.2 Y.2 (Gauges.phaseFraction I a)).2

/-! ### Labels at every index of a template -/

section Template

variable (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (ω₀ : I.Ω)
  (a : Fin (I.plan.phaseSize : ℕ)) (w : WorldKey)

/-- The registration of a label at the template (independent of the spatial sample). -/
def regT (L : I.Λ) : ℤ × ℤ := phasedRegistration I a L (withPhases I π ω₀)

/-- The template's phased reference at index `y`. -/
def refT (y : ℤ × ℤ) : I.Λ := phasedReference I w a y (withPhases I π ω₀)

/-- A wall label registered exactly at `y` at the template. -/
def exT (y : ℤ × ℤ) : I.Λ :=
  if regT I π ω₀ a (refT I π ω₀ a w y) = y then refT I π ω₀ a w y
  else ((refT I π ω₀ a w y).1, (refT I π ω₀ a w y).2.1, (refT I π ω₀ a w y).2.2.1 + 1,
    (refT I π ω₀ a w y).2.2.2)

theorem regT_eq (L : I.Λ) (ω : I.Ω) :
    phasedRegistration I a L (withPhases I π ω) = regT I π ω₀ a L :=
  PilotReplacement.phasedRegistration_congr I a L rfl

theorem phasedReference_withPhases (y : ℤ × ℤ) (ω : I.Ω) :
    phasedReference I w a y (withPhases I π ω) = refT I π ω₀ a w y := by
  have h := PilotReplacement.phase_congr I
    (Gauges.wallCopy I w (y.1 + Gauges.absoluteStartColumn I w))
    (ω₁ := withPhases I π ω) (ω₂ := withPhases I π ω₀) rfl
  simp only [refT, phasedReference, Gauges.displacement, h]

theorem refT_world (y : ℤ × ℤ) : labelWorld (refT I π ω₀ a w y) = w := rfl

theorem exT_world (y : ℤ × ℤ) : labelWorld (exT I π ω₀ a w y) = w := by
  unfold exT
  split_ifs <;> rfl

theorem regT_refT (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (y : ℤ × ℤ) :
    (regT I π ω₀ a (refT I π ω₀ a w y)).1 = y.1 ∧
      y.2 - 1 ≤ (regT I π ω₀ a (refT I π ω₀ a w y)).2 ∧
      (regT I π ω₀ a (refT I π ω₀ a w y)).2 ≤ y.2 :=
  phasedRegistration_reference I hdiv a w y (withPhases I π ω₀)

theorem regT_exT (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (y : ℤ × ℤ) :
    regT I π ω₀ a (exT I π ω₀ a w y) = y := by
  unfold exT
  split_ifs with h
  · exact h
  · obtain ⟨h1, h2, h3⟩ := regT_refT I π ω₀ a w hdiv y
    have hs : (regT I π ω₀ a (refT I π ω₀ a w y)).2 = y.2 - 1 := by
      by_contra hne
      exact h (Prod.ext h1 (by omega))
    change phasedRegistration I a (w, Gauges.wallCopy I w (y.1 + Gauges.absoluteStartColumn I w),
      (refT I π ω₀ a w y).2.2.1 + 1, 0) (withPhases I π ω₀) = y
    rw [phasedRegistration_wall_succ]
    change regT I π ω₀ a (refT I π ω₀ a w y) + (0, 1) = y
    exact Prod.ext (by simp [h1]) (by simp [hs])

theorem exT_refT_close (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (y : ℤ × ℤ) :
    |(regT I π ω₀ a (exT I π ω₀ a w y)).1 - (regT I π ω₀ a (refT I π ω₀ a w y)).1| +
      |(regT I π ω₀ a (exT I π ω₀ a w y)).2 - (regT I π ω₀ a (refT I π ω₀ a w y)).2| ≤ 1 := by
  rw [regT_exT I π ω₀ a w hdiv]
  obtain ⟨h1, h2, h3⟩ := regT_refT I π ω₀ a w hdiv y
  rw [h1, sub_self, abs_zero, zero_add, abs_le]
  constructor <;> omega

/-- The labels of the finite-cell family: a given label at its own index, the explicit wall label
elsewhere and for the reference slot `none`. -/
def famLab (y : ℤ × ℤ) : Option I.Λ → I.Λ
  | none => exT I π ω₀ a w y
  | some L => if regT I π ω₀ a L = y ∧ labelWorld L = w then L else exT I π ω₀ a w y

theorem regT_famLab (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (y : ℤ × ℤ)
    (lab : Option I.Λ) : regT I π ω₀ a (famLab I π ω₀ a w y lab) = y := by
  cases lab with
  | none => exact regT_exT I π ω₀ a w hdiv y
  | some L =>
    simp only [famLab]
    split_ifs with h
    · exact h.1
    · exact regT_exT I π ω₀ a w hdiv y

theorem famLab_world (y : ℤ × ℤ) (lab : Option I.Λ) : labelWorld (famLab I π ω₀ a w y lab) = w := by
  cases lab with
  | none => exact exT_world I π ω₀ a w y
  | some L =>
    simp only [famLab]
    split_ifs with h
    · exact h.2
    · exact exT_world I π ω₀ a w y

theorem famLab_self (L : I.Λ) (hL : labelWorld L = w) :
    famLab I π ω₀ a w (regT I π ω₀ a L) (some L) = L := by
  simp only [famLab, hL, and_true, ite_true]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The potentials of the family, at the template. -/
def famV (y : ℤ × ℤ) (lab : Option I.Λ) (x : I.Ω) : ℝ :=
  Gauges.potential hPF hp hMoment hμ I (famLab I π ω₀ a w y lab) (withPhases I π x)

theorem integrable_famV (y : ℤ × ℤ) (lab : Option I.Λ) :
    Integrable (famV I π ω₀ a w hPF hp hMoment hμ y lab) (I.Q F) :=
  integrable_potential_withPhases hPF hp hMoment hμ I π _

theorem square_subset_cellSquare (H : ℕ) (z : ℤ × ℤ) :
    Fields.square (H + 2) z ⊆ Recipes.Integrator.LinkCoding.MomentEstimates.cellSquare (H + 3) z := by
  intro u hu
  simp only [Fields.square, Recipes.Integrator.LinkCoding.MomentEstimates.cellSquare, mem_ofPred_eq] at hu ⊢
  obtain ⟨h1, h2⟩ := hu
  push_cast at h1 h2 ⊢
  constructor <;> linarith

/-- **The family has the local increment approximation of the finite-cell lemma.** -/
theorem localIncrement_famV (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hcomp : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' → ∀ z : ℤ × ℤ,
      (∀ ω, phasedRegistration I a l (withPhases I π ω) = z) →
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
            2 * I.plan.Cnet * I.β) :
    Recipes.Integrator.LinkCoding.MomentEstimates.LocalIncrementApproximation (F := F) I (Gauges.cell I w a)
      (famV I π ω₀ a w hPF hp hMoment hμ) (I.plan.H + 3) (2 * I.plan.Cnet * I.β) := by
  intro z z' lab₁ lab₂ hz
  have hw : labelWorld (famLab I π ω₀ a w z lab₁) = labelWorld (famLab I π ω₀ a w z' lab₂) := by
    rw [famLab_world, famLab_world]
  obtain ⟨e, hem, hei, he⟩ := hcomp _ _ hw z
    (fun ω => (regT_eq I π ω₀ a _ ω).trans (regT_famLab I π ω₀ a w hdiv z lab₁))
    (fun ω => by
      rw [regT_eq I π ω₀ a _ ω, regT_eq I π ω₀ a _ ω, regT_famLab I π ω₀ a w hdiv,
        regT_famLab I π ω₀ a w hdiv]
      exact hz)
  refine ⟨e, ?_, hei, he⟩
  rw [famLab_world] at hem
  refine hem.mono ?_ le_rfl
  refine le_sup_of_le_left (Recipes.Integrator.LinkCoding.MomentEstimates.observation_mono I ?_)
  intro i hi
  exact square_subset_cellSquare I.plan.H z hi

end Gauged

end Template

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
