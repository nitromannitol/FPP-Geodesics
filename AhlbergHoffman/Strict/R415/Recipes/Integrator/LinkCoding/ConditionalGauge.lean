/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.ConditionalWindow

/-! # The single-window increment estimate with phases retained

This is the
proved analytical implication from local comparisons to the
conditional gauge formula, on `I.Ω`. Its comparison premise is explicit;
this theorem alone does not supply the physical network comparisons.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def LocalIncrementApproximation (I : Run P p S) {Λ : Type*}
    (cell : I.Coord → ℤ × ℤ) (V : (ℤ × ℤ) → Λ → I.Ω → ℝ) (H : ℕ) (ε : ℝ) : Prop :=
  ∀ z z' l l', |z.1 - z'.1| + |z.2 - z'.2| ≤ 1 →
    ∃ e : I.Ω → ℝ, Measurable[windowSigma I cell (cellSquare H z)] e ∧
      Integrable e (I.Q F) ∧ (∫ ω, |e ω - (V z' l' ω - V z l ω)| ∂I.Q F) ≤ ε

def conditionalGauge (I : Run P p S) {Λ : Type*} (cell : I.Coord → ℤ × ℤ)
    (V : (ℤ × ℤ) → Λ → I.Ω → ℝ) (l₀ : Λ) (R : ℕ) (z : ℤ × ℤ) (l : Λ) : I.Ω → ℝ :=
  fun ω => (I.Q F)[V z l | Fields.phaseSigma (I := I)] ω +
    phaseProjection (F := F) I (windowSigma I cell (cellSquare R z))
      (V z l - V (z + referenceOffset R) l₀) ω

theorem local_increment_window_le (I : Run P p S) {Λ : Type*}
    (cell : I.Coord → ℤ × ℤ) {V : (ℤ × ℤ) → Λ → I.Ω → ℝ}
    (hV : ∀ z l, Integrable (V z l) (I.Q F)) {H : ℕ} {ε : ℝ}
    (hlocal : LocalIncrementApproximation (F := F) I cell V H ε)
    {J K : Set (ℤ × ℤ)} {z z' : ℤ × ℤ} (l l' : Λ)
    (hz : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1)
    (hJK : J ∩ cellSquare H z = K ∩ cellSquare H z) :
    (∫ ω, |phaseProjection (F := F) I (windowSigma I cell J) (V z' l' - V z l) ω -
      phaseProjection (F := F) I (windowSigma I cell K) (V z' l' - V z l) ω| ∂I.Q F) ≤
      2 * ε := by
  obtain ⟨e, hem, hei, he⟩ := hlocal z z' l l' hz
  have h1 := condExp_window_inter I cell J (cellSquare H z) hem hei
  have h2 := condExp_window_inter I cell K (cellSquare H z) hem hei
  rw [hJK] at h1
  have ht := integral_abs_window_difference_le I
    ((hV z' l').sub (hV z l)) hei (h1.trans h2.symm)
  have herr : (∫ ω, |(V z' l' - V z l) ω - e ω| ∂I.Q F) ≤ ε := by
    simpa only [Pi.sub_apply, abs_sub_comm] using he
  exact ht.trans (mul_le_mul_of_nonneg_left herr (by norm_num))

theorem finiteCell_window_bound (I : Run P p S) {Λ : Type*}
    (cell : I.Coord → ℤ × ℤ) {V : (ℤ × ℤ) → Λ → I.Ω → ℝ}
    (hV : ∀ z l, Integrable (V z l) (I.Q F)) (l₀ : Λ) {H R : ℕ} (hR : H + 1 < R) {ε : ℝ}
    (hlocal : LocalIncrementApproximation (F := F) I cell V H ε)
    (z z' : ℤ × ℤ) (l : Λ) (hz : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1) :
    (∫ ω, |phaseProjection (F := F) I (windowSigma I cell (cellSquare R z'))
        (V z l - V (z + referenceOffset R) l₀) ω -
      phaseProjection (F := F) I (windowSigma I cell (cellSquare R z))
        (V z l - V (z + referenceOffset R) l₀) ω| ∂I.Q F) ≤
      2 * (8 * (R : ℝ) + 1) * ε := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, if b then z'.1 = z.1 ∧ |z'.2 - z.2| ≤ 1
      else z'.2 = z.2 ∧ |z'.1 - z.1| ≤ 1 := by
    rcases adjacent_axis hz with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hs k := (detour_inter_square hR b hb k).symm
  have hzero : (∫ ω, |phaseProjection (F := F) I (windowSigma I cell (cellSquare R z'))
      (V z l - V (detour R z b 0) l₀) ω -
      phaseProjection (F := F) I (windowSigma I cell (cellSquare R z))
      (V z l - V (detour R z b 0) l₀) ω| ∂I.Q F) ≤ 2 * ε := by
    rw [detour_zero]
    exact local_increment_window_le I cell hV hlocal l₀ l
      (by simp only [sub_self, abs_zero, zero_add]; norm_num)
      (by simpa only [detour_zero] using hs 0)
  have hstep k : (∫ ω, |phaseProjection (F := F) I (windowSigma I cell (cellSquare R z'))
      (V (detour R z b (k + 1)) l₀ - V (detour R z b k) l₀) ω -
      phaseProjection (F := F) I (windowSigma I cell (cellSquare R z))
      (V (detour R z b (k + 1)) l₀ - V (detour R z b k) l₀) ω| ∂I.Q F) ≤ 2 * ε :=
    local_increment_window_le I cell hV hlocal l₀ l₀
      (by simpa only [abs_sub_comm] using detour_adjacent R z b k) (hs k)
  have ht := integral_abs_window_along_path I
    (windowSigma I cell (cellSquare R z')) (windowSigma I cell (cellSquare R z)) (V z l)
    (fun k => V (detour R z b k) l₀) (hV z l) (fun k => hV _ l₀) ε hzero hstep (8 * R)
  simpa only [detour_end, Nat.cast_mul, Nat.cast_ofNat] using ht

theorem conditionalGauge_increment_le (I : Run P p S) {Λ : Type*}
    (cell : I.Coord → ℤ × ℤ) (V : (ℤ × ℤ) → Λ → I.Ω → ℝ)
    (hV : ∀ z l, Integrable (V z l) (I.Q F)) (l₀ : Λ) (H : ℕ) (ε : ℝ)
    (hlocal : LocalIncrementApproximation (F := F) I cell V H ε)
    (z z' : ℤ × ℤ) (l l' : Λ) (hz : |z.1 - z'.1| + |z.2 - z'.2| ≤ 1) :
    let R := 8 * H + 20
    (∫ ω, |conditionalGauge (F := F) I cell V l₀ R z' l' ω -
      conditionalGauge (F := F) I cell V l₀ R z l ω - V z' l' ω + V z l ω| ∂I.Q F) ≤
      (16 * (R : ℝ) + 6) * ε := by
  intro R
  have hR : H + 1 < R := by dsimp only [R]; omega
  let m z := windowSigma I cell (cellSquare R z)
  let phase := Fields.phaseSigma (I := I)
  let W := V z' l' - V z l
  let Wstar := V (z' + referenceOffset R) l₀ - V (z + referenceOffset R) l₀
  let A := V z l - V (z + referenceOffset R) l₀
  have hW : Integrable W (I.Q F) := (hV z' l').sub (hV z l)
  have hWs : Integrable Wstar (I.Q F) := (hV _ l₀).sub (hV _ l₀)
  have hA : Integrable A (I.Q F) := (hV z l).sub (hV _ l₀)
  obtain ⟨e, hem, hei, he⟩ := hlocal z z' l l' hz
  have he' : (∫ ω, |W ω - e ω| ∂I.Q F) ≤ ε := by
    simpa only [W, Pi.sub_apply, abs_sub_comm] using he
  have hmain := (integral_abs_condExp_sub_le I (windowSigma_le I cell _) hW hei
    (hem.mono (windowSigma_mono I cell (square_subset_neighbor (H := H) (R := R) (by omega) hz)) le_rfl)).trans
    (mul_le_mul_of_nonneg_left he' (by norm_num))
  have hzshift : |(z + referenceOffset R).1 - (z' + referenceOffset R).1| +
      |(z + referenceOffset R).2 - (z' + referenceOffset R).2| ≤ 1 := by
    simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using hz
  obtain ⟨es, hesm, hesi, hes⟩ := hlocal _ _ l₀ l₀ hzshift
  have hes' : (∫ ω, |Wstar ω - es ω| ∂I.Q F) ≤ ε := by
    simpa only [Wstar, Pi.sub_apply, abs_sub_comm] using hes
  have hfar := (integral_abs_phaseProjection_le_of_eq_zero I hWs hesi
    (phaseProjection_eq_zero_of_disjoint I cell (square_reference_disjoint hR hz).symm
      hesm hesi)).trans (mul_le_mul_of_nonneg_left hes' (by norm_num))
  have hwindow := finiteCell_window_bound I cell hV l₀ hR hlocal z z' l hz
  have hform : V z' l' - V (z' + referenceOffset R) l₀ = (A + W) - Wstar := by
    funext ω
    dsimp only [A, W, Wstar, Pi.add_apply, Pi.sub_apply]
    ring
  have hid : (fun ω => conditionalGauge (F := F) I cell V l₀ R z' l' ω -
      conditionalGauge (F := F) I cell V l₀ R z l ω - V z' l' ω + V z l ω) =ᵐ[I.Q F]
      fun ω => ((I.Q F)[W | m z'] ω - W ω) +
        (phaseProjection (F := F) I (m z') A ω - phaseProjection (F := F) I (m z) A ω) -
        phaseProjection (F := F) I (m z') Wstar ω := by
    filter_upwards [condExp_sub (hA.add hW) hWs (m z'),
      condExp_add hA hW (m z'), condExp_sub (hA.add hW) hWs phase,
      condExp_add hA hW phase, condExp_sub (hV z' l') (hV z l) phase]
      with ω hs ha hsp hap hWp
    simp only [conditionalGauge, phaseProjection, hform, Pi.add_apply, Pi.sub_apply] at hs ha hsp hap ⊢
    dsimp only [m, phase] at *
    rw [hs, ha, hsp, hap]
    dsimp only [A, W, Wstar, Pi.sub_apply] at *
    linarith only [hWp]
  have hi1 : Integrable (fun ω => (I.Q F)[W | m z'] ω - W ω) (I.Q F) :=
    integrable_condExp.sub hW
  have hi2 := (integrable_phaseProjection (F := F) I (m z') A).sub
    (integrable_phaseProjection (F := F) I (m z) A)
  have hi3 := integrable_phaseProjection (F := F) I (m z') Wstar
  calc
    _ = ∫ ω, |((I.Q F)[W | m z'] ω - W ω) +
        (phaseProjection (F := F) I (m z') A ω - phaseProjection (F := F) I (m z) A ω) -
        phaseProjection (F := F) I (m z') Wstar ω| ∂I.Q F :=
      integral_congr_ae (hid.fun_comp abs)
    _ ≤ (∫ ω, |(I.Q F)[W | m z'] ω - W ω| ∂I.Q F) +
        (∫ ω, |phaseProjection (F := F) I (m z') A ω - phaseProjection (F := F) I (m z) A ω| ∂I.Q F) +
        ∫ ω, |phaseProjection (F := F) I (m z') Wstar ω| ∂I.Q F := by
      calc
        _ ≤ ∫ ω, (|(I.Q F)[W | m z'] ω - W ω| +
            |phaseProjection (F := F) I (m z') A ω - phaseProjection (F := F) I (m z) A ω|) +
            |phaseProjection (F := F) I (m z') Wstar ω| ∂I.Q F :=
          integral_mono ((hi1.add hi2).sub hi3).abs ((hi1.abs.add hi2.abs).add hi3.abs)
            (fun ω => (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
        _ = _ := (integral_add (hi1.abs.add hi2.abs) hi3.abs).trans
          (congrArg (fun t => t + ∫ ω, |phaseProjection (F := F) I (m z') Wstar ω| ∂I.Q F)
            (integral_add hi1.abs hi2.abs))
    _ ≤ _ := by linarith only [hmain, hwindow, hfar]

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
