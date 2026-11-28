/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux8
public import AhlbergHoffman.Bigeo.Part2.DivGainAux3

/-!
# Helpers for P2-17: the sum over the pieces of the prefix partition, and the assembly

The statements of P2-12 (`hpost`) and P2-16 (`hsel16`) and the selector's measurability enter as
hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem ennreal_three_quarters : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

open Classical in
theorem core_bound (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) (hab : S.a₀ < S.b₀)
    (Q : Measure TripleConfig) [IsProbabilityMeasure Q] (k : ℤ) (R R₀ K M : ℕ) (hR₀ : R₀ ≤ R)
    (hn₀ : S.n₀ ≤ R₀) (hK : 1 ≤ K) (hKM : (M : ℝ) ≤ ((S.b₀ : ℝ) - S.a₀) * K)
    (h8 : 8 ≤ mGain S P R₀) (h32 : max (2 * (K : ℝ)) 32 ≤ mGain S P R) (hpost : PostHyp S P Q k R)
    (hselm : ∀ n, Measurable fun ω => S.sel ω n)
    (hZ : ∀ᵐ ω ∂Q, ∀ e, S.b₀ ≤ raiseVar ω e)
    (hSel : ∀ᵐ ω ∂Q, ω ∈ S.goodEvent P k R → SelProp S P k R ω)
    (A₁ : Set Config) (hA₁ : MeasurableSet A₁)
    (hgood : ∀ ω, S.env P k R ω ∈ A₁ → ω ∈ S.goodEvent P k R) :
    ENNReal.ofReal (3 / 4) * Q (S.env P k R ⁻¹' A₁) ≤
      Q (S.env P k R ⁻¹' A₁ ∩ {ω | S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω}) := by
  set bad : Set TripleConfig := {ω | ¬ (S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω)} with hbad
  have hmA : MeasurableSet (S.env P k R ⁻¹' A₁) := (S.measurable_env P k R) hA₁
  have hΦ := measurable_prefixOf S hselm k R
  -- the pieces
  let Apc : (Fin (R + 1) → ℤ × ℤ) → Set Config := fun π => A₁ ∩ prefixOf S k R ⁻¹' {π}
  have hApc : ∀ π, MeasurableSet (Apc π) := fun π =>
    hA₁.inter (hΦ (measurableSet_singleton π))
  have hpiece : ∀ π, Q (S.env P k R ⁻¹' Apc π ∩ bad) ≤
      ENNReal.ofReal (1 / 4) * Q (S.env P k R ⁻¹' Apc π) := by
    intro π
    refine piece_bound S P hη hab Q k R R₀ K M hR₀ hn₀ hK hKM h8 h32 hpost (Apc π) (hApc π) π
      inter_subset_right ?_
    filter_upwards [hZ, hSel] with ω h1 h2
    exact ⟨h1, fun hω => h2 (hgood ω hω.1)⟩
  have hunion : S.env P k R ⁻¹' A₁ = ⋃ π, S.env P k R ⁻¹' Apc π := by
    ext ω
    simp only [mem_preimage, mem_iUnion, Apc, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨prefixOf S k R (S.env P k R ω), h, rfl⟩, fun ⟨π, h, _⟩ => h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun π => S.env P k R ⁻¹' Apc π) := by
    intro π π' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h1⟩ ⟨-, h2⟩
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ π, MeasurableSet (S.env P k R ⁻¹' Apc π) := fun π => (S.measurable_env P k R) (hApc π)
  have hsumQ : ∑' π, Q (S.env P k R ⁻¹' Apc π) = Q (S.env P k R ⁻¹' A₁) := by
    rw [hunion, measure_iUnion hdisj hmeas]
  have hbadle : Q (S.env P k R ⁻¹' A₁ ∩ bad) ≤ ENNReal.ofReal (1 / 4) * Q (S.env P k R ⁻¹' A₁) := by
    calc Q (S.env P k R ⁻¹' A₁ ∩ bad) ≤ Q (⋃ π, S.env P k R ⁻¹' Apc π ∩ bad) := by
          refine measure_mono ?_
          intro ω ⟨h1, h2⟩
          simp only [mem_iUnion]
          exact ⟨prefixOf S k R (S.env P k R ω), ⟨h1, rfl⟩, h2⟩
      _ ≤ ∑' π, Q (S.env P k R ⁻¹' Apc π ∩ bad) := measure_iUnion_le _
      _ ≤ ∑' π, ENNReal.ofReal (1 / 4) * Q (S.env P k R ⁻¹' Apc π) := ENNReal.tsum_le_tsum hpiece
      _ = _ := by rw [ENNReal.tsum_mul_left, hsumQ]
  -- algebra
  set T := Q (S.env P k R ⁻¹' A₁) with hT
  have hTfin : T ≠ ∞ := measure_ne_top _ _
  have hsplit : T ≤ Q (S.env P k R ⁻¹' A₁ ∩ {ω | S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω}) +
      ENNReal.ofReal (1 / 4) * T := by
    calc T ≤ Q ((S.env P k R ⁻¹' A₁ ∩ {ω | S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω}) ∪
          (S.env P k R ⁻¹' A₁ ∩ bad)) := by
          refine measure_mono ?_
          intro ω hω
          by_cases h : S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω
          · exact Or.inl ⟨hω, h⟩
          · exact Or.inr ⟨hω, h⟩
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl hbadle)
  have hid : ENNReal.ofReal (3 / 4) * T + ENNReal.ofReal (1 / 4) * T = T := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hfin : ENNReal.ofReal (1 / 4) * T ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTfin
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  rw [hid]
  exact hsplit

end AhlbergHoffman.Bigeo.Part2
