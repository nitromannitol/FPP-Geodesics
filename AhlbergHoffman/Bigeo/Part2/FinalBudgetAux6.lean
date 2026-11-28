/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalBudgetAux5
public import AhlbergHoffman.Bigeo.Part2.EdgeMultBoundAux2

/-!
# The label budget of the thinned marks, summed over the bins

The bound `q_{M,j} ≤ l W_J / M`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem thin_budget_sum (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (S : PertSetup μ D₀) (hS : IsCanonicalData P μ D₀ S.D)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀)
    (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q)
    (hac : ∀ (k : ℤ) (R : ℕ), Q.map (S.env P k R) ≪ P)
    (h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.D.tildeR S.J z H ↔ Confined S.J ω z H))
    (h216 : SelectedStmt S P Q)
    (h23 : ∀ F : R418.Frame, Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ F.e₁) (upperDual μ F))
    (h201 : ∀ (α β : Plane →L[ℝ] ℝ), α ∈ S.J.arc → β ∈ S.J.arc → S.J.r α < S.J.r β →
      ∀ (P' : Measure TripleConfig) (X Y : TripleConfig → Config) (_ : Measurable X)
      (_ : Measurable Y) (_ : P'.map X ≪ P) (_ : P'.map Y ≪ P),
      ∀ᵐ ω' ∂P', GainStmt S.J α β (X ω') (Y ω'))
    (h202 : ∀ (α β : Plane →L[ℝ] ℝ), α ∈ S.J.arc → β ∈ S.J.arc → S.J.r α < S.J.r β →
      ∀ (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b → ∀ (P' : Measure TripleConfig)
      [IsProbabilityMeasure P'] (X : TripleConfig → Config), Measurable X → P'.map X ≪ P →
      ∀ (mark : ℤ → Set TripleConfig), (∀ m, NullMeasurableSet (mark m) P') → ∀ (q : ℝ),
      (∀ m, (P' (mark m)).toReal = q) →
      (∀ᵐ ω' ∂P', ∀ m m' : ℤ, m < m' → ω' ∈ mark m → ω' ∈ mark m' →
        (∀ i : ℤ, m < i → i < m' → ω' ∉ mark i) →
          GainBound (X ω') α β (S.J.site (m' * l)) (S.J.site (m * l)) b) →
      b / l * q ≤ S.J.r β - S.J.r α)
    (R₀ R : ℕ) (hR : 1 ≤ R) (M K : ℝ) (hM : 0 < M) (hK : 1 ≤ K) (l : ℕ) (hl : 1 ≤ l) (Smax : ℝ)
    (hSmax : Smax = max ((boxRadius S R : ℝ) + ((boxRadius S R : ℝ) + K) / S.J.s)
      ((S.H₀ + K) / S.J.s))
    (j : ℕ)
    (hmarg : ∀ α β : Plane →L[ℝ] ℝ, S.DJ.IsBin j α β → ∀ m m' : ℤ,
      Q (thinMark S P R₀ R M K l Smax j m ∩ {ω | S.label P (m * l) R ω ∈ S.J.openBin α β}) =
      Q (thinMark S P R₀ R M K l Smax j m' ∩ {ω | S.label P (m' * l) R ω ∈ S.J.openBin α β}))
    (m₀ : ℤ) :
    (Q (thinMark S P R₀ R M K l Smax j m₀)).toReal ≤ l * S.J.width / M := by
  have hinj : Set.InjOn S.J.r S.J.arc := fun a ha b hb h => h23 S.J.F ha.1 hb.1 h
  have hQp : IsProbabilityMeasure Q := hQ.1.isProbabilityMeasure
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hbin : ∀ p ∈ binsAt S.DJ j,
      Q (thinMark S P R₀ R M K l Smax j m₀ ∩ {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin p.1 p.2}) ≤
        ENNReal.ofReal (l / M) * ENNReal.ofReal (S.J.r p.2 - S.J.r p.1) := by
    intro p hp
    have hb := (mem_binsAt _ _ _).1 hp
    have hα := S.DJ.sub j hb.1
    have hβ := S.DJ.sub j hb.2.1
    have hbud := thin_bin_budget P hP S hS hab hsel Q hQ hac h32 h216 p.1 p.2 hα hβ
      (h201 p.1 p.2 hα hβ hb.2.2.1) (h202 p.1 p.2 hα hβ hb.2.2.1) R₀ R hR M K hM hK l hl Smax hSmax j hb
      (hmarg p.1 p.2 hb) m₀
    rw [← ENNReal.ofReal_mul (by positivity)]
    calc _ = ENNReal.ofReal (Q (thinMark S P R₀ R M K l Smax j m₀ ∩
          {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin p.1 p.2})).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hbud (show (0 : ℝ) ≤ l / M by positivity)
          rw [← mul_assoc, show (l : ℝ) / M * (M / l) = 1 by field_simp, one_mul] at this
          exact this
  have hcover : ∀ᵐ ω ∂Q, ω ∈ thinMark S P R₀ R M K l Smax j m₀ →
      ω ∈ ⋃ p ∈ binsAt S.DJ j, (thinMark S P R₀ R M K l Smax j m₀ ∩
        {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin p.1 p.2}) := by
    filter_upwards [h216] with ω hω hth
    obtain ⟨-, -, c3, -⟩ := hω (m₀ * l) R hR hth.1.1.1
    obtain ⟨α, β, hb, h1, h2⟩ := exists_bin_of_mem hinj S.DJ j c3.1
      (fun h => c3.2 (mem_iUnion.2 ⟨j, h⟩))
    exact mem_iUnion₂.2 ⟨(α, β), (mem_binsAt _ _ _).2 hb, hth, c3.1, h1, h2⟩
  have hle : Q (thinMark S P R₀ R M K l Smax j m₀) ≤ ENNReal.ofReal (l / M) * ENNReal.ofReal S.J.width := by
    calc Q (thinMark S P R₀ R M K l Smax j m₀) ≤ Q (⋃ p ∈ binsAt S.DJ j, (thinMark S P R₀ R M K l Smax j m₀ ∩
          {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin p.1 p.2})) := measure_mono_ae hcover
      _ ≤ ∑ p ∈ binsAt S.DJ j, Q (thinMark S P R₀ R M K l Smax j m₀ ∩
          {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin p.1 p.2}) := measure_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ binsAt S.DJ j, ENNReal.ofReal (l / M) * ENNReal.ofReal (S.J.r p.2 - S.J.r p.1) :=
          Finset.sum_le_sum hbin
      _ = ENNReal.ofReal (l / M) * ∑ p ∈ binsAt S.DJ j, ENNReal.ofReal (S.J.r p.2 - S.J.r p.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul' le_rfl (sum_bin_widths_le hinj S.DJ j)
  have hfin := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by have := S.J.width_pos; positivity)] at hfin
  calc _ ≤ _ := hfin
    _ = _ := by ring

end AhlbergHoffman.Bigeo.Part2
