/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Envelope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.GaugeIncrement
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessCopies
import Mathlib.Tactic

/-! # Marked calibration errors at a phase template

The marked error of a label relative to the cell's canonical wall mark is the gauge-minus-potential
increment between the two marked labels (`envelopeMarkedError_eq`). Such increments add along chains
(`ChainBound`). Each step of a chain is one application of the fixed-phase increment estimate
(`gauge_increment_template`), with mean at most
`(16R + 10)·2·Cnet·β`. The steps are: consecutive marks on a canonical wall (one row up), consecutive
marks on a comparison road (one column right), and the crossing of the comparison road of row `i` at
mark `j` with the wall of column `j` at mark `i`. These have the same column and rows within one in
every offset mesh, because the wall's phase displacement is a fraction of one row
(`registration_comp`, `registration_wall`). A near label of the window reaches the cell's wall mark
in at most `labelRadius + window + 5` steps, within the declared budget
`envelopeIncrementConstant`.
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

/-! ### Registrations of comparison and wall labels of the access world -/

/-- The marked label of the comparison road of row `i`. -/
def markCompLabel (I : Run P p S) (o : Fin 2) (i t : ℤ) : I.Λ :=
  (RealizedAccess.world o, compCopy I o i, t, 0)

/-- The marked label of the canonical wall of column `j`. -/
def markWallLabel (I : Run P p S) (o : Fin 2) (j t : ℤ) : I.Λ :=
  (RealizedAccess.world o, Gauges.wallCopy I (RealizedAccess.world o) j, t, 0)

theorem ceil_intCast_sub_half (k : ℤ) : ⌈(k : ℝ) - 2⁻¹⌉ = k := by
  rw [Int.ceil_eq_iff]
  constructor <;> linarith

theorem registration_comp (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (o : Fin 2)
    (i t : ℤ) (ω : I.Ω) :
    phasedRegistration I a (markCompLabel I o i t) ω =
      (t, ⌈(i : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉) := by
  rw [phasedRegistration_eq_of_world I a _ (w := RealizedAccess.world o) rfl, meshPoint_world]
  have hn : phasedNominalPoint I (markCompLabel I o i t) ω =
      toPlane (i • I.periods (Gauges.transverse o)) + toPlane (t • I.periods o) := by
    simp only [phasedNominalPoint, markCompLabel, displacement_compCopy, copyOrientation_compCopy,
      R418.toPlane_add]
  rw [hn, meshV_add, meshV_zsmul_transverse, meshV_zsmul_periods]
  simp [ceil_intCast_sub_half]

theorem registration_wall (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (a : Fin (I.plan.phaseSize : ℕ))
    (o : Fin 2) (j t : ℤ) (ω : I.Ω) :
    phasedRegistration I a (markWallLabel I o j t) ω =
      (j, ⌈Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I (RealizedAccess.world o) j) ω) +
        (t : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉) := by
  rw [phasedRegistration_eq_of_world I a _ (w := RealizedAccess.world o) rfl, meshPoint_world]
  have ho : Gauges.orientation (RealizedAccess.world o) = o := Gauges.orientation_worldKey _ _ _
  have hn : phasedNominalPoint I (markWallLabel I o j t) ω =
      toPlane (Gauges.displacement I (Gauges.wallCopy I (RealizedAccess.world o) j) ω) +
        toPlane (t • I.periods (Gauges.transverse o)) := by
    rw [markWallLabel, phasedNominalPoint_wall, ho]
  have hd : meshV I o (toPlane (Gauges.displacement I (Gauges.wallCopy I (RealizedAccess.world o) j) ω)) =
      (j : ℝ) • Pi.single 0 1 + Gauges.phaseFraction I
        (Gauges.phase I (Gauges.wallCopy I (RealizedAccess.world o) j) ω) • Pi.single 1 1 :=
    meshV_wallPhaseOrigin I hdiv o j _
  rw [hn, meshV_add, hd, meshV_zsmul_transverse]
  refine Prod.ext ?_ ?_
  · simp [ceil_intCast_sub_half]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true,
      Pi.single_eq_of_ne, Pi.single_eq_same, mul_zero, mul_one, zero_add]

theorem abs_ceil_sub_ceil_add_le (s φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ < 1) :
    |⌈s⌉ - ⌈φ + s⌉| ≤ 1 := by
  have ha : ⌈s⌉ ≤ ⌈φ + s⌉ := Int.ceil_mono (by linarith)
  have hb : ⌈φ + s⌉ ≤ ⌈s⌉ + 1 := by
    rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith)
  rw [abs_le]
  constructor <;> omega

/-- Consecutive marks of a comparison road are neighbours in every mesh. -/
theorem comp_succ_near (I : Run P p S) (o : Fin 2) (i t : ℤ) (a : Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) :
    |(phasedRegistration I a (markCompLabel I o i t) ω).1 -
        (phasedRegistration I a (markCompLabel I o i (t + 1)) ω).1| +
      |(phasedRegistration I a (markCompLabel I o i t) ω).2 -
        (phasedRegistration I a (markCompLabel I o i (t + 1)) ω).2| ≤ 1 := by
  rw [registration_comp, registration_comp]
  simp

/-- Consecutive marks of a wall are neighbours in every mesh. -/
theorem wall_succ_near (I : Run P p S) (o : Fin 2) (j t : ℤ) (a : Fin (I.plan.phaseSize : ℕ))
    (ω : I.Ω) :
    |(phasedRegistration I a (markWallLabel I o j t) ω).1 -
        (phasedRegistration I a (markWallLabel I o j (t + 1)) ω).1| +
      |(phasedRegistration I a (markWallLabel I o j t) ω).2 -
        (phasedRegistration I a (markWallLabel I o j (t + 1)) ω).2| ≤ 1 := by
  rw [markWallLabel, markWallLabel, phasedRegistration_wall_succ]
  simp

/-- The comparison road of row `i` at mark `j` and the wall of column `j` at mark `i` are
neighbours in every mesh. -/
theorem comp_wall_near (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (i j : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    |(phasedRegistration I a (markCompLabel I o i j) ω).1 -
        (phasedRegistration I a (markWallLabel I o j i) ω).1| +
      |(phasedRegistration I a (markCompLabel I o i j) ω).2 -
        (phasedRegistration I a (markWallLabel I o j i) ω).2| ≤ 1 := by
  rw [registration_comp, registration_wall I hdiv]
  obtain ⟨h0, h1⟩ := phaseFraction_mem I (Gauges.phase I (Gauges.wallCopy I (RealizedAccess.world o) j) ω)
  have h := abs_ceil_sub_ceil_add_le ((i : ℝ) - Gauges.phaseFraction I a - 1 / 2) _ h0 h1
  simp only [sub_self, abs_zero, zero_add]
  convert h using 4
  ring

/-! ### Chains of gauge-minus-potential increments -/

section Chains

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The gauge-minus-potential increment from `l` to `l'` at a sample. -/
def gpIncr (I : Run P p S) (l l' : I.Λ) (σ : I.Ω) : ℝ :=
  phasedGauge hPF hp hMoment hμ I l' σ - phasedGauge hPF hp hMoment hμ I l σ -
    (Gauges.potential hPF hp hMoment hμ I l' σ - Gauges.potential hPF hp hMoment hμ I l σ)

/-- The fixed-phase step budget of `gauge_increment_template`. -/
def stepConstant (I : Run P p S) : ℝ :=
  (16 * (phasedRadius I : ℝ) + 10) * (2 * I.plan.Cnet) * I.β

/-- At the template `π`, the increment from `l` to `l'` is integrable with mean absolute value at
most `n` steps. -/
def ChainBound (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (n : ℕ)
    (l l' : I.Λ) : Prop :=
  Integrable (fun ω => gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω)) (I.Q F) ∧
    (∫ ω, |gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω)| ∂I.Q F) ≤ n * stepConstant I

variable (I : Run P p S) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))

theorem gpIncr_trans (l m l' : I.Λ) (σ : I.Ω) :
    gpIncr hPF hp hMoment hμ I l l' σ =
      gpIncr hPF hp hMoment hμ I l m σ + gpIncr hPF hp hMoment hμ I m l' σ := by
  unfold gpIncr
  ring

theorem gpIncr_symm (l l' : I.Λ) (σ : I.Ω) :
    gpIncr hPF hp hMoment hμ I l' l σ = -gpIncr hPF hp hMoment hμ I l l' σ := by
  unfold gpIncr
  ring

theorem chainBound_self (l : I.Λ) : ChainBound hPF hp hMoment hμ I π 0 l l := by
  have h0 (σ : I.Ω) : gpIncr hPF hp hMoment hμ I l l σ = 0 := by
    unfold gpIncr
    ring
  refine ⟨by simp only [h0]; exact integrable_zero _ _ _, ?_⟩
  simp [h0]

theorem chainBound_trans {n n' : ℕ} {l m l' : I.Λ} (h1 : ChainBound hPF hp hMoment hμ I π n l m)
    (h2 : ChainBound hPF hp hMoment hμ I π n' m l') :
    ChainBound hPF hp hMoment hμ I π (n + n') l l' := by
  have he : (fun ω => gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω)) =
      fun ω => gpIncr hPF hp hMoment hμ I l m (withPhases I π ω) +
        gpIncr hPF hp hMoment hμ I m l' (withPhases I π ω) :=
    funext fun ω => gpIncr_trans hPF hp hMoment hμ I l m l' _
  have hi : Integrable (fun ω => gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω)) (I.Q F) := by
    rw [he]
    exact h1.1.add h2.1
  refine ⟨hi, ?_⟩
  calc (∫ ω, |gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω)| ∂I.Q F)
      ≤ ∫ ω, (|gpIncr hPF hp hMoment hμ I l m (withPhases I π ω)| +
          |gpIncr hPF hp hMoment hμ I m l' (withPhases I π ω)|) ∂I.Q F := by
        refine integral_mono hi.abs (h1.1.abs.add h2.1.abs) fun ω => ?_
        dsimp only
        rw [gpIncr_trans hPF hp hMoment hμ I l m l']
        exact abs_add_le _ _
    _ = (∫ ω, |gpIncr hPF hp hMoment hμ I l m (withPhases I π ω)| ∂I.Q F) +
          ∫ ω, |gpIncr hPF hp hMoment hμ I m l' (withPhases I π ω)| ∂I.Q F :=
        integral_add h1.1.abs h2.1.abs
    _ ≤ n * stepConstant I + n' * stepConstant I := add_le_add h1.2 h2.2
    _ = ((n + n' : ℕ) : ℝ) * stepConstant I := by
        push_cast
        ring

theorem chainBound_symm {n : ℕ} {l l' : I.Λ} (h : ChainBound hPF hp hMoment hμ I π n l l') :
    ChainBound hPF hp hMoment hμ I π n l' l := by
  have he : (fun ω => gpIncr hPF hp hMoment hμ I l' l (withPhases I π ω)) =
      fun ω => -gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω) :=
    funext fun ω => gpIncr_symm hPF hp hMoment hμ I l l' _
  have ha : (fun ω => |gpIncr hPF hp hMoment hμ I l' l (withPhases I π ω)|) =
      fun ω => |gpIncr hPF hp hMoment hμ I l l' (withPhases I π ω)| := by
    funext ω
    rw [gpIncr_symm hPF hp hMoment hμ I l l', abs_neg]
  refine ⟨by rw [he]; exact h.1.neg, ?_⟩
  rw [ha]
  exact h.2

/-- **Chains along a sequence of labels whose consecutive increments are single steps.** -/
theorem chainBound_steps (f : ℤ → I.Λ) (hf : ∀ t, ChainBound hPF hp hMoment hμ I π 1 (f t) (f (t + 1)))
    (k k' : ℤ) : ChainBound hPF hp hMoment hμ I π (k' - k).natAbs (f k) (f k') := by
  have hup : ∀ (j : ℤ) (n : ℕ), ChainBound hPF hp hMoment hμ I π n (f j) (f (j + n)) := by
    intro j n
    induction n with
    | zero => simpa using chainBound_self hPF hp hMoment hμ I π (f j)
    | succ n ih =>
      have h := chainBound_trans hPF hp hMoment hμ I π ih (hf (j + n))
      rwa [Nat.cast_succ, ← add_assoc]
  rcases le_total k k' with hkk | hkk
  · have h := hup k (k' - k).toNat
    rw [show k + ((k' - k).toNat : ℤ) = k' by omega] at h
    rwa [show (k' - k).natAbs = (k' - k).toNat by omega]
  · have h := chainBound_symm hPF hp hMoment hμ I π (hup k' (k - k').toNat)
    rw [show k' + ((k - k').toNat : ℤ) = k by omega] at h
    rwa [show (k' - k).natAbs = (k - k').toNat by omega]

end Chains

/-! ### The window of marks and the near labels -/

theorem index_near {R : ℕ} {c : ℤ × ℤ} {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels R c) :
    |ℓ.index - (if ℓ.family = 0 then c.2 else c.1)| ≤ R := by
  simp only [nearLabels, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_Icc] at hℓ
  obtain ⟨⟨f, q⟩, ⟨h1, h2⟩, rfl⟩ := hℓ
  simp only [add_sub_cancel_left]
  exact abs_le.mpr ⟨h1, h2⟩

theorem fin_two_eq_zero_of_ne_one {f : Fin 2} (h : f ≠ 1) : f = 0 := by
  fin_cases f
  · rfl
  · exact absurd rfl h

theorem windowStart_comp (I : Run P p S) (o : Fin 2) (L : ℕ) (ℓ : RoadLabel) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (hf : ℓ.family = 0) :
    RealizedAccess.envelopeWindowStart I o L ℓ c π = c.1 - L := by
  have h1 : ℓ.family ≠ 1 := by rw [hf]; decide
  have hk : (compCopy I o ℓ.index).1.2.2 ≠ RoadKind.wall := by
    show RoadKind.comparison ≠ RoadKind.wall
    decide
  have hfix : Recipes.Integrator.Envelope.fixedPhase I (compCopy I o ℓ.index) π =
      ⟨0, I.plan.phaseSize.pos⟩ := by
    unfold Recipes.Integrator.Envelope.fixedPhase
    exact ite_eq_right hk
  have h0 : Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (compCopy I o ℓ.index)))
      ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
    simp [Gauges.offsetVector]
  unfold RealizedAccess.envelopeWindowStart
  dsimp only
  rw [ite_eq_left hf, copy_of_family_ne I o ℓ h1, hfix, h0, add_zero, nominalOrigin_compCopy,
    meshPoint_world, meshV_zsmul_transverse]
  rw [Int.floor_eq_iff]
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, mul_zero, sub_zero]
  push_cast
  constructor <;> linarith

theorem windowStart_wall (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o : Fin 2) (L : ℕ) (ℓ : RoadLabel) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (hf : ℓ.family = 1) :
    c.2 - L - 1 ≤ RealizedAccess.envelopeWindowStart I o L ℓ c π ∧
      RealizedAccess.envelopeWindowStart I o L ℓ c π ≤ c.2 - L := by
  have h0 : ℓ.family ≠ 0 := by rw [hf]; decide
  have hx (a : Fin (I.plan.phaseSize : ℕ)) :
      (Gauges.meshPoint I (RealizedAccess.world o)
        (toPlane (Gauges.nominalOrigin I (Gauges.wallCopy I (RealizedAccess.world o) ℓ.index) +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
            (Gauges.wallCopy I (RealizedAccess.world o) ℓ.index))) a))).2 =
        Gauges.phaseFraction I a := by
    rw [meshPoint_world]
    dsimp only
    rw [meshV_wallPhaseOrigin I hdiv o ℓ.index a]
    simp
  unfold RealizedAccess.envelopeWindowStart
  dsimp only
  rw [ite_eq_right h0, copy_of_family_eq I o ℓ hf, hx]
  obtain ⟨hφ0, hφ1⟩ := phaseFraction_mem I
    (Recipes.Integrator.Envelope.fixedPhase I (Gauges.wallCopy I (RealizedAccess.world o) ℓ.index) π)
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith
  · have h := Int.floor_lt.mpr (show (c.2 : ℝ) + 1 / 2 - Gauges.phaseFraction I
        (Recipes.Integrator.Envelope.fixedPhase I
          (Gauges.wallCopy I (RealizedAccess.world o) ℓ.index) π) - (L : ℝ) <
        ((c.2 - L + 1 : ℤ) : ℝ) by push_cast; linarith)
    omega

/-! ### The marked error as an increment, and the chain to the cell's wall mark -/

section Marked

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem envelopeMarkedError_eq (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) (ℓ : RoadLabel) (k : ℤ)
    (σ : I.Ω) :
    RealizedAccess.envelopeMarkedError hPF hp hMoment hμ I o c ℓ k σ =
      |gpIncr hPF hp hMoment hμ I (RealizedAccess.label I o ⟨1, c.1⟩ c.2)
        (RealizedAccess.label I o ℓ k) σ| := by
  have h1 : Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ℓ k) σ =
      Recipes.Integrator.Envelope.centeredPotential I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
        (RealizedAccess.environment I o σ) (RealizedAccess.road I o ℓ σ)
        (cutParameter (RealizedAccess.road I o ℓ σ) k) :=
    PilotPrimary.potential_cut hPF hp hMoment hμ I (RealizedAccess.world o)
      (RealizedAccess.copy I o ℓ) k σ
  have h2 : Gauges.potential hPF hp hMoment hμ I (RealizedAccess.label I o ⟨1, c.1⟩ c.2) σ =
      Recipes.Integrator.Envelope.centeredPotential I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
        (RealizedAccess.environment I o σ) (RealizedAccess.road I o ⟨1, c.1⟩ σ)
        (cutParameter (RealizedAccess.road I o ⟨1, c.1⟩ σ) c.2) :=
    PilotPrimary.potential_cut hPF hp hMoment hμ I (RealizedAccess.world o)
      (RealizedAccess.copy I o ⟨1, c.1⟩) c.2 σ
  unfold gpIncr
  rw [h1, h2]
  unfold RealizedAccess.envelopeMarkedError Recipes.Integrator.Envelope.markedError
    RealizedAccess.envelopeCommonError RealizedAccess.markedGauge
  dsimp only
  congr 1
  ring

theorem label_wall (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (hf : ℓ.family = 1) (k : ℤ) :
    RealizedAccess.label I o ℓ k = markWallLabel I o ℓ.index k := by
  simp only [RealizedAccess.label, markWallLabel, copy_of_family_eq I o ℓ hf]

theorem label_comp (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (hf : ℓ.family ≠ 1) (k : ℤ) :
    RealizedAccess.label I o ℓ k = markCompLabel I o ℓ.index k := by
  simp only [RealizedAccess.label, markCompLabel, copy_of_family_ne I o ℓ hf]

/-- **The marked calibration error at a phase template.** The error of a near label at a
mark of its window has mean at most `envelopeIncrementConstant · β`. -/
theorem marked_error_template_moments (I : Run P p S)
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
    (hCnet : 0 ≤ I.plan.Cnet) (D : AccessDesign) (o : Fin 2) (c : ℤ × ℤ) (ℓ : RoadLabel)
    (hℓ : ℓ ∈ nearLabels D.labelRadius c) (k : ℤ)
    (hk : k ∈ Finset.Icc (RealizedAccess.envelopeWindowStart I o D.window ℓ c π)
      (RealizedAccess.envelopeWindowStart I o D.window ℓ c π +
        Recipes.Integrator.Envelope.windowSpan D.window + 1)) :
    Integrable (fun ω => RealizedAccess.envelopeMarkedError hPF hp hMoment hμ I o c ℓ k
        (withPhases I π ω)) (I.Q F) ∧
      (∫ ω, RealizedAccess.envelopeMarkedError hPF hp hMoment hμ I o c ℓ k (withPhases I π ω) ∂I.Q F)
        ≤ RealizedAccess.envelopeIncrementConstant D I.plan.H I.plan.Cnet * I.β := by
  -- single steps
  have one : ∀ {l l' : I.Λ}, labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l (withPhases I π ω)).1 -
          (phasedRegistration I a l' (withPhases I π ω)).1| +
        |(phasedRegistration I a l (withPhases I π ω)).2 -
          (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) →
      ChainBound hPF hp hMoment hμ I π 1 l l' := by
    intro l l' hw hnb
    obtain ⟨hi, hm⟩ := gauge_increment_template hPF hp hMoment hμ I hdiv π hcomp l l' hw hnb
    refine ⟨hi, ?_⟩
    rw [Nat.cast_one, one_mul]
    exact hm
  have compSteps (i : ℤ) (t t' : ℤ) :
      ChainBound hPF hp hMoment hμ I π (t' - t).natAbs (markCompLabel I o i t) (markCompLabel I o i t') :=
    chainBound_steps hPF hp hMoment hμ I π (markCompLabel I o i)
      (fun s => one rfl fun a ω => comp_succ_near I o i s a _) t t'
  have wallSteps (j : ℤ) (t t' : ℤ) :
      ChainBound hPF hp hMoment hμ I π (t' - t).natAbs (markWallLabel I o j t) (markWallLabel I o j t') :=
    chainBound_steps hPF hp hMoment hμ I π (markWallLabel I o j)
      (fun s => one rfl fun a ω => wall_succ_near I o j s a _) t t'
  have cross (i j : ℤ) :
      ChainBound hPF hp hMoment hμ I π 1 (markCompLabel I o i j) (markWallLabel I o j i) :=
    one rfl fun a ω => comp_wall_near I hdiv o i j a _
  -- the chain from the cell's wall mark to the marked label
  have hl0 : RealizedAccess.label I o ⟨1, c.1⟩ c.2 = markWallLabel I o c.1 c.2 :=
    label_wall I o ⟨1, c.1⟩ rfl c.2
  have hidx := index_near hℓ
  have hkw := Finset.mem_Icc.mp hk
  unfold Recipes.Integrator.Envelope.windowSpan at hkw
  obtain ⟨n, hn, hB⟩ : ∃ n : ℕ, n ≤ D.labelRadius + D.window + 5 ∧
      ChainBound hPF hp hMoment hμ I π n (RealizedAccess.label I o ⟨1, c.1⟩ c.2)
        (RealizedAccess.label I o ℓ k) := by
    rw [hl0]
    by_cases hf : ℓ.family = 1
    · have hA := windowStart_wall I hdiv o D.window ℓ c π hf
      have hf0 : ℓ.family ≠ 0 := by rw [hf]; decide
      rw [ite_eq_right hf0] at hidx
      rw [label_wall I o ℓ hf]
      refine ⟨1 + (ℓ.index - c.1).natAbs + 1 + (k - c.2).natAbs, ?_, ?_⟩
      · rw [abs_le] at hidx
        omega
      · exact chainBound_trans hPF hp hMoment hμ I π
          (chainBound_trans hPF hp hMoment hμ I π
            (chainBound_trans hPF hp hMoment hμ I π
              (chainBound_symm hPF hp hMoment hμ I π (cross c.2 c.1)) (compSteps c.2 c.1 ℓ.index))
            (cross c.2 ℓ.index))
          (wallSteps ℓ.index c.2 k)
    · have hf0 : ℓ.family = 0 := fin_two_eq_zero_of_ne_one hf
      have hA := windowStart_comp I o D.window ℓ c π hf0
      rw [ite_eq_left hf0] at hidx
      rw [label_comp I o ℓ hf]
      refine ⟨(ℓ.index - c.2).natAbs + 1 + (k - c.1).natAbs, ?_, ?_⟩
      · rw [abs_le] at hidx
        omega
      · exact chainBound_trans hPF hp hMoment hμ I π
          (chainBound_trans hPF hp hMoment hμ I π (wallSteps c.1 c.2 ℓ.index)
            (chainBound_symm hPF hp hMoment hμ I π (cross ℓ.index c.1)))
          (compSteps ℓ.index c.1 k)
  -- the budget
  have hK : 0 ≤ stepConstant I := by
    unfold stepConstant
    have := I.β_pos
    positivity
  have he : (fun ω => RealizedAccess.envelopeMarkedError hPF hp hMoment hμ I o c ℓ k
      (withPhases I π ω)) = fun ω => |gpIncr hPF hp hMoment hμ I
        (RealizedAccess.label I o ⟨1, c.1⟩ c.2) (RealizedAccess.label I o ℓ k) (withPhases I π ω)| :=
    funext fun ω => envelopeMarkedError_eq hPF hp hMoment hμ I o c ℓ k _
  rw [he]
  refine ⟨hB.1.abs, hB.2.trans ?_⟩
  have hR : (0 : ℝ) ≤ D.labelRadius := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ D.window := Nat.cast_nonneg _
  calc (n : ℝ) * stepConstant I ≤ ((D.labelRadius + D.window + 5 : ℕ) : ℝ) * stepConstant I :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hK
    _ ≤ (1000 * ((D.labelRadius : ℝ) + D.window + 4)) * stepConstant I := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        push_cast
        linarith
    _ = RealizedAccess.envelopeIncrementConstant D I.plan.H I.plan.Cnet * I.β := by
        unfold stepConstant RealizedAccess.envelopeIncrementConstant phasedRadius
        push_cast
        ring

end Marked

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
