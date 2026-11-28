/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Spatial

/-! # Uniform distances from the actual registered nominal points -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def nominalSite (I : Run P p S) (l : I.Λ) : ℤ × ℤ :=
  Gauges.nominalOrigin I l.2.1 + l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)

theorem meshPoint_fst_sub (I : Run P p S) (w : WorldKey) (x y : Plane) :
    (Gauges.meshPoint I w x).1 - (Gauges.meshPoint I w y).1 =
      networkFrame I.plan.g ((1 / (I.n : ℝ)) • (x - y)) (Gauges.orientation w) := by
  rw [meshPoint_fst, meshPoint_fst]
  have ha : (1 / (I.n : ℝ)) • (x - toPlane (Gauges.origin w)) -
      (1 / (I.n : ℝ)) • (y - toPlane (Gauges.origin w)) =
      (1 / (I.n : ℝ)) • (x - y) := by module
  have he := congrArg (networkFrame I.plan.g) ha
  rw [map_sub] at he
  exact congrArg (fun f : Fin 2 → ℝ => f (Gauges.orientation w)) he

theorem abs_nearestIndex_sub (x : ℝ) : |(⌈x - 1/2⌉ : ℤ) - x| ≤ 1/2 := by
  have h1 := Int.le_ceil (x-1/2)
  have h2 := Int.ceil_lt_add_one (x-1/2)
  exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

theorem registered_nominal_distance (I : Run P p S) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1) :
    ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) •
      (Gauges.nominalPoint I l' - Gauges.nominalPoint I l))‖ ≤ 2 := by
  let x₀ := Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l)
  let y₀ := Gauges.meshPoint I (labelWorld l) (Gauges.nominalPoint I l')
  let x := (x₀.1, x₀.2 - Gauges.phaseFraction I a)
  let y := (y₀.1, y₀.2 - Gauges.phaseFraction I a)
  simp only [Gauges.registration, ← hw] at hz
  change |(⌈x.1-1/2⌉ : ℤ) - ⌈y.1-1/2⌉| + |(⌈x.2-1/2⌉ : ℤ) - ⌈y.2-1/2⌉| ≤ 1 at hz
  have hx0 := abs_nearestIndex_sub x.1
  have hx1 := abs_nearestIndex_sub x.2
  have hy0 := abs_nearestIndex_sub y.1
  have hy1 := abs_nearestIndex_sub y.2
  have hz0 : |(⌈x.1-1/2⌉ : ℤ) - ⌈y.1-1/2⌉| ≤ 1 := by
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hz
  have hz1 : |(⌈x.2-1/2⌉ : ℤ) - ⌈y.2-1/2⌉| ≤ 1 := by
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hz
  have h0 : |y.1-x.1| ≤ 2 := by
    have ht : |((⌈x.1-1/2⌉ : ℤ) : ℝ) - (⌈y.1-1/2⌉ : ℤ)| ≤ 1 := by exact_mod_cast hz0
    have h := abs_sub_le y.1 (⌈y.1-1/2⌉ : ℤ) x.1
    have h' := abs_sub_le ((⌈y.1-1/2⌉ : ℤ) : ℝ) (⌈x.1-1/2⌉ : ℤ) x.1
    simp only [abs_sub_comm y.1 ((⌈y.1-1/2⌉ : ℤ) : ℝ),
      abs_sub_comm ((⌈y.1-1/2⌉ : ℤ) : ℝ) ((⌈x.1-1/2⌉ : ℤ) : ℝ)] at h h'
    linarith only [h, h', hx0, hy0, ht]
  have h1 : |y.2-x.2| ≤ 2 := by
    have ht : |((⌈x.2-1/2⌉ : ℤ) : ℝ) - (⌈y.2-1/2⌉ : ℤ)| ≤ 1 := by exact_mod_cast hz1
    have h := abs_sub_le y.2 (⌈y.2-1/2⌉ : ℤ) x.2
    have h' := abs_sub_le ((⌈y.2-1/2⌉ : ℤ) : ℝ) (⌈x.2-1/2⌉ : ℤ) x.2
    simp only [abs_sub_comm y.2 ((⌈y.2-1/2⌉ : ℤ) : ℝ),
      abs_sub_comm ((⌈y.2-1/2⌉ : ℤ) : ℝ) ((⌈x.2-1/2⌉ : ℤ) : ℝ)] at h h'
    linarith only [h, h', hx1, hy1, ht]
  have he0 := meshPoint_fst_sub I (labelWorld l) (Gauges.nominalPoint I l') (Gauges.nominalPoint I l)
  have he1 := meshPoint_snd_sub I (labelWorld l) (Gauges.nominalPoint I l') (Gauges.nominalPoint I l)
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  by_cases hi : i = Gauges.orientation (labelWorld l)
  · subst i
    simpa only [Real.norm_eq_abs, ← he0] using h0
  · have hi' : i = Gauges.transverse (Gauges.orientation (labelWorld l)) := by
      apply Fin.ext
      have ha := i.isLt
      have hb := (Gauges.orientation (labelWorld l)).isLt
      have hn : i.val ≠ (Gauges.orientation (labelWorld l)).val := fun h => hi (Fin.ext h)
      simp only [Gauges.transverse]
      omega
    subst i
    simpa only [Real.norm_eq_abs, ← he1, x, y, sub_sub_sub_cancel_right] using h1

theorem phaseFraction_bounds (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) :
    0 ≤ Gauges.phaseFraction I a ∧ Gauges.phaseFraction I a < 1 := by
  have hm : (0 : ℝ) < I.plan.phaseSize := by exact_mod_cast I.plan.phaseSize.pos
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hm.le
  · exact (div_lt_one hm).mpr (by exact_mod_cast a.isLt)

theorem phaseDisplacement_nominal (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    (1 / (I.n : ℝ)) • (toPlane (Gauges.nominalOrigin I l.2.1 +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) a) -
      Gauges.nominalPoint I l) =
      (Gauges.phaseFraction I a - l.2.2.1) • direction I (Gauges.copyOrientation I l.2.1) := by
  simp only [Gauges.nominalPoint, R418.toPlane_add, R418.toPlane_zsmul, smul_sub,
    smul_add, toPlane_periods, smul_smul]
  rw [show (1 / (I.n : ℝ)) * ((l.2.2.1 : ℝ) * I.n) = l.2.2.1 by field_simp]
  have hz := scaled_offsetVector I hdiv (Gauges.copyOrientation I l.2.1) a
  rw [hz]
  module

theorem ae_phase_centered_tracking (hPF : IsIIDWeights P F) (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l : I.Λ)
    (a : Fin (I.plan.phaseSize : ℕ)) :
    ∀ᵐ ω ∂I.Q F, ∀ u : ℝ,
      let R := Gauges.roadAtPhase I (labelWorld l) l.2.1 a ω
      ‖networkFrame I.plan.g ((1 / (I.n : ℝ)) • (walkPoint R u - Gauges.nominalPoint I l)) -
        (R.1.2 u - l.2.2.1) • Pi.single (Gauges.copyOrientation I l.2.1) (1 : ℝ)‖ ≤ 2 := by
  filter_upwards [Recipes.Integrator.ae_roadAtPhase_tracking hPF I (labelWorld l) l.2.1 a]
    with ω hω
  intro u R
  let z := Gauges.nominalOrigin I l.2.1 + Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) a
  let E := (1 / (I.n : ℝ)) • (walkPoint R u - toPlane z) -
    R.1.2 u • direction I (Gauges.copyOrientation I l.2.1)
  have hE : ‖networkFrame I.plan.g E‖ ≤ 2 * ((I.plan.g.s : ℝ)/1000) := by
    exact (norm_networkFrame_le_two I.plan.g E).trans
      (mul_le_mul_of_nonneg_left (by simpa only [copyDirection_eq] using hω u) (by norm_num))
  have he : networkFrame I.plan.g ((1 / (I.n : ℝ)) • (walkPoint R u - Gauges.nominalPoint I l)) -
      (R.1.2 u - l.2.2.1) • Pi.single (Gauges.copyOrientation I l.2.1) (1 : ℝ) =
      networkFrame I.plan.g E + Gauges.phaseFraction I a •
        Pi.single (Gauges.copyOrientation I l.2.1) (1 : ℝ) := by
    have hh := phaseDisplacement_nominal I hdiv l a
    have ht : (1 / (I.n : ℝ)) • (walkPoint R u - Gauges.nominalPoint I l) =
        (1 / (I.n : ℝ)) • (walkPoint R u - toPlane z) +
          (1 / (I.n : ℝ)) • (toPlane z - Gauges.nominalPoint I l) := by module
    have he0 : (1 / (I.n : ℝ)) • (walkPoint R u - Gauges.nominalPoint I l) -
        (R.1.2 u - l.2.2.1) • direction I (Gauges.copyOrientation I l.2.1) =
        E + Gauges.phaseFraction I a • direction I (Gauges.copyOrientation I l.2.1) := by
      rw [ht, hh]
      dsimp only [E]
      module
    simpa only [map_sub, map_add, map_smul, networkFrame_direction] using
      congrArg (networkFrame I.plan.g) he0
  rw [he]
  have ha := phaseFraction_bounds I a
  have hn : ‖Gauges.phaseFraction I a • Pi.single (Gauges.copyOrientation I l.2.1) (1 : ℝ)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1, Pi.norm_single, norm_one, mul_one]
    exact ha.2.le
  have hs := geometry_s_lt_real I.plan.g
  exact (norm_add_le _ _).trans ((add_le_add hE hn).trans (by linarith only [hs]))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
