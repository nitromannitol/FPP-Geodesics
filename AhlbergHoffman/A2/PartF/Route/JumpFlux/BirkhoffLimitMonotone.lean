/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.BirkhoffLimitAverages

/-! # Monotone convergence with an increasing integer cutoff -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.JumpFluxAux

/-- Bounded integrals of cutoffs of a nonnegative function imply integrability. -/
theorem integrable_of_cutoff_integral_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} {d : α → ℤ} {C : ℝ}
    (hf : Measurable f) (hd : Measurable d) (hn : ∀ᵐ z ∂ν, 0 ≤ f z) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ∫ z, (if d z ≤ (n + 1 : ℕ) then min (f z) ((n + 1 : ℕ) : ℝ) else 0) ∂ν ≤ C) :
    Integrable f ν ∧ ∫ z, f z ∂ν ≤ C := by
  let F (n : ℕ) (z : α) := if d z ≤ (n + 1 : ℕ) then min (f z) ((n + 1 : ℕ) : ℝ) else 0
  have hFm (n : ℕ) : Measurable (F n) :=
    Measurable.ite (measurableSet_le hd measurable_const) (hf.min measurable_const) measurable_const
  have hFn (n : ℕ) : ∀ᵐ z ∂ν, 0 ≤ F n z := by
    filter_upwards [hn] with z hz
    dsimp only [F]
    split_ifs
    · exact le_min hz (Nat.cast_nonneg _)
    · exact le_rfl
  have hFi (n : ℕ) : Integrable (F n) ν := by
    apply Integrable.of_bound (hFm n).aestronglyMeasurable (n + 1 : ℕ)
    filter_upwards [hFn n] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    dsimp only [F]
    split_ifs
    · exact min_le_right ..
    · exact Nat.cast_nonneg _
  have hmono : Monotone (fun n : ℕ => fun z => ENNReal.ofReal (F n z)) := by
    intro n m hnm z
    dsimp only [F]
    by_cases hn : d z ≤ (n + 1 : ℕ)
    · have hm : d z ≤ (m + 1 : ℕ) := hn.trans (by exact_mod_cast Nat.add_le_add_right hnm 1)
      rw [ite_eq_left hn, ite_eq_left hm]
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast Nat.add_le_add_right hnm 1))
    · rw [ite_eq_right hn, ENNReal.ofReal_zero]
      exact bot_le
  have hsup (z : α) : (⨆ n : ℕ, ENNReal.ofReal (F n z)) = ENNReal.ofReal (f z) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      dsimp only [F]
      split_ifs
      · exact ENNReal.ofReal_le_ofReal (min_le_left ..)
      · simp only [ENNReal.ofReal_zero]; exact bot_le
    · obtain ⟨n, hn⟩ := exists_nat_ge (f z)
      let m := max n (d z).toNat
      have hd' : d z ≤ (m + 1 : ℕ) := by
        have : d z ≤ (d z).toNat := Int.self_le_toNat _
        have : (d z).toNat ≤ m + 1 := (le_max_right n _).trans (Nat.le_succ _)
        omega
      have hf' : f z ≤ ((m + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast
        ((le_max_left n (d z).toNat).trans (Nat.le_succ m)))
      apply le_iSup_of_le m
      simp only [F, ite_eq_left hd', min_eq_left hf', le_refl]
  have hl (n : ℕ) : ∫⁻ z, ENNReal.ofReal (F n z) ∂ν ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (hFn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hlim : ∫⁻ z, ENNReal.ofReal (f z) ∂ν ≤ ENNReal.ofReal C := by
    calc _ = ∫⁻ z, ⨆ n : ℕ, ENNReal.ofReal (F n z) ∂ν := by simp_rw [hsup]
         _ = ⨆ n : ℕ, ∫⁻ z, ENNReal.ofReal (F n z) ∂ν :=
           lintegral_iSup (fun n => ENNReal.measurable_ofReal.comp (hFm n)) hmono
         _ ≤ _ := iSup_le hl
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC hlim

end AhlbergHoffman.A2.PartF.JumpFluxAux
