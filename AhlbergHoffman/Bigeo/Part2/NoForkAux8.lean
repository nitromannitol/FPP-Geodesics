/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.NoForkAux7
public import AhlbergHoffman.Bigeo.Part2.BigeoShiftAux

/-!
# Absence of forks, helpers 8: no upper fork in a chart of the family

`ae_no_forks` for the upper forks of one chart `J ∈ S.C`: `p_fork = 0`, hence almost
surely no upper fork. All Part 1 and Part 2 inputs enter as explicit hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem ae_no_upper_fork {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀)
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (b₀ : ℝ≥0) (C : ℝ≥0)
    (hC : ∀ (e : Edge) (H : ℕ), 1 ≤ H →
      ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P ≤ C * ((H : ℝ≥0∞) + 1))
    (hN : ∀ (e : Edge) (H : ℝ), AEMeasurable (fun ω => (edgeMult S J b₀ H ω e : ℝ≥0∞)) P)
    (hA : ∀ x, NullMeasurableSet (forkEvent S J x) P)
    (hU : Tendsto (fun n : ℕ => P (usableBox b₀ n)ᶜ) atTop (𝓝 0))
    (hopp : ∀ᵐ ω ∂P, OppProp J ω) (hlab : ∀ᵐ ω ∂P, LabProp ω)
    (hconf : ∀ᵐ ω ∂P, ∀ L : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
        Confined J ω z (ε * n))
    (htil : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H)) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ¬ IsUpperFork J ω x := by
  have hstat : ∀ x, P (forkEvent S J x) = P (forkEvent S J 0) := by
    intro x
    have : forkEvent S J x = R418.envAct x ⁻¹' forkEvent S J 0 := by
      ext ω
      simp only [forkEvent, mem_ofPred_eq, mem_preimage]
      rw [isUpperFork_envAct_iff h01 h03]
      have hm : R418.envAct x ω ∈ S.Ω₀ ↔ ω ∈ S.Ω₀ := by
        rw [← mem_preimage, hS.preimage_envAct_Ω₀ x]
      rw [hm]
    rw [this, measure_envAct_preimage P hP x]
  have hle : ∀ ε : ℝ, 0 < ε → (P (forkEvent S J 0)).toReal ≤ 50 * (C : ℝ) * ε := fun ε hε =>
    fork_prob_le hS J b₀ C hC hN hA hstat hU hopp hlab hconf htil ε hε
  have hp : (P (forkEvent S J 0)).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (P (forkEvent S J 0)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    have hC0 : (0 : ℝ) ≤ C := C.2
    have := hle ((P (forkEvent S J 0)).toReal / (100 * (C + 1))) (by positivity)
    set q := (P (forkEvent S J 0)).toReal
    have h1 : 50 * (C : ℝ) * (q / (100 * (C + 1))) < q := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hp0 : P (forkEvent S J 0) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hp with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  have hall : ∀ x, P (forkEvent S J x) = 0 := fun x => by rw [hstat, hp0]
  have hae : ∀ᵐ ω ∂P, ∀ x, ω ∉ forkEvent S J x := by
    rw [ae_all_iff]
    intro x
    exact measure_eq_zero_iff_ae_notMem.1 (hall x)
  filter_upwards [hae, hS.ae_mem_Ω₀] with ω h1 h2 x hx
  exact h1 x ⟨h2, hx⟩

end AhlbergHoffman.Bigeo.Part2
