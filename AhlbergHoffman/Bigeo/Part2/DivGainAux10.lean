/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux9

/-!
# Helpers for `div_gain`: the assembly
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem div_gain_assembly (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) (hab : S.a₀ < S.b₀)
    (hn₀ : 1 ≤ S.n₀) (hΩ : MeasurableSet S.D.Ω₀) (Q : Measure TripleConfig) [IsProbabilityMeasure Q]
    (hpost : ∀ (k : ℤ) (R : ℕ), PostHyp S P Q k R) (hselm : ∀ n, Measurable fun ω => S.sel ω n)
    (hZ : ∀ᵐ ω ∂Q, ∀ e, S.b₀ ≤ raiseVar ω e)
    (hSel : ∀ᵐ ω ∂Q, ∀ (k : ℤ) (R : ℕ), 1 ≤ R → ω ∈ S.goodEvent P k R → SelProp S P k R ω) :
    ∃ R₀ : ℕ, S.n₀ ≤ R₀ ∧ ∀ M : ℕ, 1 ≤ M → ∃ R : ℕ, R₀ ≤ R ∧
      ∀ (k : ℤ) (A : Set Config), MeasurableSet A →
        (3 / 4 : ℝ≥0∞) * Q (S.env P k R ⁻¹' A ∩ S.goodEvent P k R) ≤
          Q (S.env P k R ⁻¹' A ∩ {ω | S.gainMark P R₀ R M k ω}) := by
  have hg : 0 < (S.b₀ : ℝ) - S.a₀ := by
    have : (S.a₀ : ℝ) < S.b₀ := by exact_mod_cast hab
    linarith
  have hT := tendsto_mGain S P hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hT.eventually (eventually_ge_atTop (8 : ℝ)))
  refine ⟨max S.n₀ N₁, le_max_left _ _, fun M hM => ?_⟩
  set K : ℕ := ⌈(M : ℝ) / ((S.b₀ : ℝ) - S.a₀)⌉₊ with hK
  have hK1 : 1 ≤ K := by
    rw [hK, Nat.one_le_ceil_iff]
    exact div_pos (by exact_mod_cast hM) hg
  have hKM : (M : ℝ) ≤ ((S.b₀ : ℝ) - S.a₀) * K := by
    have := Nat.le_ceil ((M : ℝ) / ((S.b₀ : ℝ) - S.a₀))
    rw [div_le_iff₀ hg] at this
    linarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hT.eventually (eventually_ge_atTop (max (2 * (K : ℝ)) 32)))
  refine ⟨max (max S.n₀ N₁) N₂, le_max_left _ _, fun k A hA => ?_⟩
  set R := max (max S.n₀ N₁) N₂ with hR
  have hR1 : 1 ≤ R := hn₀.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hR₀R : max S.n₀ N₁ ≤ R := le_max_left _ _
  have h8 : 8 ≤ mGain S P (max S.n₀ N₁) := hN₁ _ (le_max_right _ _)
  have h32 : max (2 * (K : ℝ)) 32 ≤ mGain S P R := hN₂ _ (le_max_right _ _)
  have hSel' : ∀ᵐ ω ∂Q, ω ∈ S.goodEvent P k R → SelProp S P k R ω := by
    filter_upwards [hSel] with ω h using h k R hR1
  -- the Borel replacement of `B(k) ∩ U`
  set env := S.env P k R with henv
  have hmenv : Measurable env := S.measurable_env P k R
  set Bset : Set Config := bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site k) ∩ usableFrom S.b₀ S.n₀ (S.J.site k)
    with hBset
  have hgoodeq : S.goodEvent P k R = env ⁻¹' Bset := rfl
  have hnm : NullMeasurableSet Bset (Q.map env) :=
    (nullMeasurableSet_bigeoEvent hΩ S.J S.DJ S.H₀ (S.J.site k) _).inter
      (measurableSet_usableFrom S.b₀ S.n₀ _).nullMeasurableSet
  obtain ⟨B₁, hB₁sub, hB₁m, hB₁null⟩ := exists_borel_subset_ae hnm
  have hN0 : Q (env ⁻¹' (Bset \ B₁)) = 0 := by
    obtain ⟨t, hts, htm, ht0⟩ := exists_measurable_superset_of_null hB₁null
    refine measure_mono_null (preimage_mono hts) ?_
    rw [← Measure.map_apply hmenv htm]; exact ht0
  have hcore := core_bound S P hη hab Q k R (max S.n₀ N₁) K M hR₀R (le_max_left _ _) hK1 hKM h8 h32
    (hpost k R) hselm hZ hSel' (A ∩ B₁) (hA.inter hB₁m) (fun ω hω => hB₁sub hω.2)
  have h1 : Q (env ⁻¹' A ∩ S.goodEvent P k R) ≤ Q (env ⁻¹' (A ∩ B₁)) := by
    calc Q (env ⁻¹' A ∩ S.goodEvent P k R) ≤ Q (env ⁻¹' (A ∩ B₁) ∪ env ⁻¹' (Bset \ B₁)) := by
          refine measure_mono ?_
          intro ω ⟨h1, h2⟩
          by_cases hb : env ω ∈ B₁
          · exact Or.inl ⟨h1, hb⟩
          · exact Or.inr ⟨h2, hb⟩
      _ ≤ _ := by
          refine (measure_union_le _ _).trans ?_
          rw [hN0, add_zero]
  have h2 : Q (env ⁻¹' (A ∩ B₁) ∩ {ω | S.nearRaise P (max S.n₀ N₁) k R ω ∧ (M : ℝ) ≤ S.gain P k R ω}) ≤
      Q (env ⁻¹' A ∩ {ω | S.gainMark P (max S.n₀ N₁) R M k ω}) := by
    refine measure_mono ?_
    rintro ω ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, hB₁sub h2, h3⟩
  rw [ennreal_three_quarters]
  exact (mul_le_mul_right h1 _).trans (hcore.trans h2)

end AhlbergHoffman.Bigeo.Part2
