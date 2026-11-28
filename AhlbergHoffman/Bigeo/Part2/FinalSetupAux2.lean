/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.FinalSetupAux
public import AhlbergHoffman.Bigeo.Part2.FinalMarksAux
public import AhlbergHoffman.Bigeo.Part2.DivGainAux3

/-!
# Set-up helpers for P2-20: the choice of `n₀`, the lower bound on the good event, the base-filtered mark
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- **Choice of `n₀`** from the tail bound P1-14 (`h14`). -/
theorem exists_n₀ (P : Measure Config) (b₀ : ℝ≥0)
    (h14 : ∀ (x : ℤ × ℤ) (n₀ : ℕ), 1 ≤ n₀ →
      8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal < 1 ∧ MeasurableSet (usableFrom b₀ n₀ x) ∧
        (P (usableFrom b₀ n₀ x)ᶜ).toReal ≤
          (8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal) ^ n₀ / (1 - 8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ x : ℤ × ℤ, (P (usableFrom b₀ n₀ x)ᶜ).toReal ≤ ε := by
  set c := 8 * Real.sqrt (edgeLaw P (Iio b₀)).toReal with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := (h14 0 1 le_rfl).1
  have h1c : 0 < 1 - c := by linarith
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (mul_pos hε h1c)))
  refine ⟨max N 1, le_max_right _ _, fun x => ?_⟩
  refine ((h14 x (max N 1) (le_max_right _ _)).2.2).trans ?_
  rw [div_le_iff₀ h1c]
  exact (hN _ (le_max_left _ _)).le

/-- **Lower bound for the good event** (item 4): `P B(k) - P U(k)ᶜ - TV ≤ Q E_{k,R}`. -/
theorem goodEvent_ge (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (Q : Measure TripleConfig) [IsProbabilityMeasure Q] (hΩ : MeasurableSet S.D.Ω₀) (TVb : ℝ)
    (hTV : ∀ (k : ℤ) (R : ℕ) (A : Set Config), MeasurableSet A →
      |(Q (S.env P k R ⁻¹' A)).toReal - (P A).toReal| ≤ TVb) (k : ℤ) (R : ℕ) :
    (P (bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site k))).toReal -
        (P (usableFrom S.b₀ S.n₀ (S.J.site k))ᶜ).toReal - TVb ≤ (Q (S.goodEvent P k R)).toReal := by
  set B := bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site k) with hB
  set U := usableFrom S.b₀ S.n₀ (S.J.site k) with hU
  have hnm : NullMeasurableSet (B ∩ U) P :=
    (nullMeasurableSet_bigeoEvent hΩ S.J S.DJ S.H₀ (S.J.site k) P).inter
      (measurableSet_usableFrom _ _ _).nullMeasurableSet
  obtain ⟨B₁, hB₁, hB₁m, hB₁0⟩ := exists_borel_subset_ae hnm
  have hP1 : P B ≤ P B₁ + P Uᶜ := by
    calc P B ≤ P (B₁ ∪ ((B ∩ U) \ B₁) ∪ Uᶜ) := by
          refine measure_mono fun ω hω => ?_
          by_cases hu : ω ∈ U
          · by_cases h1 : ω ∈ B₁
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr ⟨⟨hω, hu⟩, h1⟩)
          · exact Or.inr hu
      _ ≤ P B₁ + P Uᶜ := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans ?_
          rw [hB₁0, add_zero]
  have hgood : S.goodEvent P k R ⊇ S.env P k R ⁻¹' B₁ := fun ω hω => hB₁ hω
  have hTV1 := hTV k R B₁ hB₁m
  rw [abs_le] at hTV1
  have h1 : (Q (S.env P k R ⁻¹' B₁)).toReal ≤ (Q (S.goodEvent P k R)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hgood)
  have h2 : (P B).toReal ≤ (P B₁).toReal + (P Uᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hP1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  linarith [hTV1.1, hTV1.2]

/-- **The base-filtered mark** (item 6): `Q J_M(k) - P R̃_k(K)ᶜ ≤ Q J̃_M(k)`. -/
theorem baseMark_ge (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P] {P₀ : Measure Config}
    (hS : IsCanonicalData P₀ μ D₀ S.D) (Q : Measure TripleConfig) [IsProbabilityMeasure Q]
    (hmap : Q.map baseEnv = P) (R₀ R : ℕ) (M K : ℝ) (k₁ : ℤ) :
    (Q {ω | S.gainMark P R₀ R M k₁ ω}).toReal - (P (S.D.tildeR S.J (S.J.site k₁) K)ᶜ).toReal ≤
      (Q (baseMark S P R₀ R M K k₁)).toReal := by
  set T := S.D.tildeR S.J (S.J.site k₁) K with hT
  have hTm : MeasurableSet T := hS.measurableSet_tildeR S.J _ _
  have hsub : {ω | S.gainMark P R₀ R M k₁ ω} ⊆ baseMark S P R₀ R M K k₁ ∪ baseEnv ⁻¹' Tᶜ := by
    intro ω hω
    by_cases h : baseEnv ω ∈ T
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr h
  have h1 : Q {ω | S.gainMark P R₀ R M k₁ ω} ≤ Q (baseMark S P R₀ R M K k₁) + P Tᶜ := by
    calc _ ≤ Q (baseMark S P R₀ R M K k₁ ∪ baseEnv ⁻¹' Tᶜ) := measure_mono hsub
      _ ≤ Q (baseMark S P R₀ R M K k₁) + Q (baseEnv ⁻¹' Tᶜ) := measure_union_le _ _
      _ = _ := by
          have : Q (baseEnv ⁻¹' Tᶜ) = P Tᶜ := by
            conv_rhs => rw [← hmap]
            rw [Measure.map_apply PertSetup.measurable_baseEnv hTm.compl]
          rw [this]
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  linarith

end AhlbergHoffman.Bigeo.Part2
