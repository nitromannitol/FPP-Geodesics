/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.NoForkAux5
public import AhlbergHoffman.Bigeo.Part2.NoForkAux6

/-!
# Absence of forks, helpers 7: the fork probability vanishes

`p_fork = 0`, from the integrated bound, `E[N_e(H)] ≤ C (H + 1)` (a hypothesis) and `P(G_nᶜ) → 0`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem fork_prob_le {P : Measure Config} [IsProbabilityMeasure P] {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (b₀ : ℝ≥0) (C : ℝ≥0)
    (hC : ∀ (e : Edge) (H : ℕ), 1 ≤ H →
      ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P ≤ C * ((H : ℝ≥0∞) + 1))
    (hN : ∀ (e : Edge) (H : ℝ), AEMeasurable (fun ω => (edgeMult S J b₀ H ω e : ℝ≥0∞)) P)
    (hA : ∀ x, NullMeasurableSet (forkEvent S J x) P)
    (hstat : ∀ x, P (forkEvent S J x) = P (forkEvent S J 0))
    (hU : Tendsto (fun n : ℕ => P (usableBox b₀ n)ᶜ) atTop (𝓝 0))
    (hopp : ∀ᵐ ω ∂P, OppProp J ω) (hlab : ∀ᵐ ω ∂P, LabProp ω)
    (hconf : ∀ᵐ ω ∂P, ∀ L : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
        Confined J ω z (ε * n))
    (htil : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H))
    (ε : ℝ) (hε : 0 < ε) :
    (P (forkEvent S J 0)).toReal ≤ 50 * (C : ℝ) * ε := by
  set p := P (forkEvent S J 0) with hp
  have hq := tendsto_measure_compl_good hS J b₀ hU hopp hlab hconf htil ε hε
  have hqr : Tendsto (fun n : ℕ => (P (GoodEvent S J b₀ n (⌈ε * n⌉₊ : ℝ))ᶜ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hq
    exact this
  refine real_limit p.toReal C ε C.2 hε _ hqr ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨Eb, hEb, hcard⟩ := exists_edge_box n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hH1 : 1 ≤ ⌈ε * n⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hI := integral_fork_bound hS J b₀ hn (⌈ε * n⌉₊ : ℝ) Eb hEb (fun e => hN e _) hA
  have hsum : ∑ x ∈ boxF n, P (forkEvent S J x) = (((2 * n + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞) * p := by
    rw [Finset.sum_congr rfl (fun x _ => hstat x), Finset.sum_const, card_boxF, nsmul_eq_mul]
  have hint : ∑ e ∈ Eb, ∫⁻ ω, (edgeMult S J b₀ (⌈ε * n⌉₊ : ℝ) ω e : ℝ≥0∞) ∂P ≤
      ((2 * (4 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((C : ℝ≥0∞) * (((⌈ε * n⌉₊ : ℕ) : ℝ≥0∞) + 1)) := by
    calc _ ≤ ∑ e ∈ Eb, (C : ℝ≥0∞) * (((⌈ε * n⌉₊ : ℕ) : ℝ≥0∞) + 1) :=
          Finset.sum_le_sum fun e _ => hC e _ hH1
      _ = (Eb.card : ℝ≥0∞) * ((C : ℝ≥0∞) * (((⌈ε * n⌉₊ : ℕ) : ℝ≥0∞) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  rw [hsum] at hI
  have hI2 : (n : ℝ≥0∞) * ((((2 * n + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞) * p) ≤
      4 * (((2 * (4 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * ((C : ℝ≥0∞) * (((⌈ε * n⌉₊ : ℕ) : ℝ≥0∞) + 1))) +
        ((n : ℝ≥0∞) * (((2 * n + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞)) *
          P (GoodEvent S J b₀ n (⌈ε * n⌉₊ : ℝ))ᶜ :=
    hI.trans (by gcongr)
  have hfin1 : (4 : ℝ≥0∞) * (((2 * (4 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) *
      ((C : ℝ≥0∞) * (((⌈ε * n⌉₊ : ℕ) : ℝ≥0∞) + 1))) ≠ ⊤ := by
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)))
  have hfin2 : ((n : ℝ≥0∞) * (((2 * n + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞)) *
      P (GoodEvent S J b₀ n (⌈ε * n⌉₊ : ℝ))ᶜ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
      (measure_ne_top _ _)
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) hI2
  rw [ENNReal.toReal_add hfin1 hfin2] at hR
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal, ENNReal.toReal_add (by simp : (((⌈ε * n⌉₊ : ℕ) : ℝ≥0∞)) ≠ ⊤) (by simp : (1 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_one] at hR
  push_cast at hR
  nlinarith [hR]

end AhlbergHoffman.Bigeo.Part2
