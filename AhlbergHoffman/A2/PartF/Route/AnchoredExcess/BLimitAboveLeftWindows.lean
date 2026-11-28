/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcess
public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw

/-!
# The three regimes of the cocycle defect at the origin

On the event `E₀` the defect `Φ_0^+` at the origin is
in one of three regimes: the window `[j δ₀/8, (j+1) δ₀/8)` with `j ≥ 2`, a dyadic window
`[2^{-k-1}, 2^{-k})` with `2^{-k} ≤ δ₀`, or equal to `0`. Each of the countably many
events is null, so almost surely `Φ_0^+` is infinite on `E₀` as soon as it is nonnegative.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoredExcessAux

/-- The cocycle defect `Φ_0^+(ω) = sup_{z ∈ V(G_{ρ+}(0))} (T(0, z) - B_{ρ-}(0, z))` at the origin. -/
noncomputable def phiZero (O : OneSided) (ω : Config) (ρ : Slope) : EReal :=
  ⨆ z ∈ Set.range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)

/-- The event `E₀(w₀, P₂, P₊, P₋)` (as the predicate `E₀cl`). -/
def e0Event (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex) (ω : Config) (ρ : Slope) : Prop :=
  IsRhoStar C J ω w₀ P₂ ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
    PartD.pathPrefix (O.Gm ρ ω w₀) P₂.length = P₂ ∧
    P₂ ≠ PartD.pathPrefix (O.Gp ρ ω w₀) P₂.length ∧
    P₂ ≠ PartD.pathPrefix (C.G J.ρl ω w₀) P₂.length ∧
    2 * Ms < O.Bp ρ ω w₀ 0 - O.Bm ρ ω w₀ 0 ∧
    PartD.pathPrefix (O.Gp ρ ω 0) Pplus.length = Pplus ∧
    PartD.pathPrefix (O.Gm ρ ω 0) Pminus.length = Pminus

/-- A nonnegative finite value of `Φ_0^+` lies in one of the three regimes. -/
theorem regime_cover {δ₀ : ℝ} (hδ : 0 < δ₀) {Φ : EReal} (h0 : 0 ≤ Φ) (htop : Φ ≠ ⊤) :
    Φ = 0 ∨
      (∃ k : ℤ, (2 : ℝ) ^ (-k) ≤ δ₀ ∧
        Φ ∈ Set.Ico (((2 : ℝ) ^ (-k - 1) : ℝ) : EReal) (((2 : ℝ) ^ (-k) : ℝ) : EReal)) ∨
      ∃ j : ℕ, 2 ≤ j ∧ Φ ∈ Set.Ico (((j : ℝ) * δ₀ / 8 : ℝ) : EReal)
        (((j : ℝ) * δ₀ / 8 + δ₀ / 8 : ℝ) : EReal) := by
  have hbot : Φ ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0).ne'
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : EReal) = Φ := ⟨Φ.toReal, EReal.coe_toReal htop hbot⟩
  have hr0 : 0 ≤ r := EReal.coe_nonneg.mp h0
  rcases hr0.eq_or_lt with hr | hr
  · left
    rw [← hr]; rfl
  right
  by_cases hsmall : r < δ₀ / 4
  · left
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hr (one_lt_two (α := ℝ))
    refine ⟨-n - 1, ?_, ?_⟩
    · have h2 : (2 : ℝ) ^ (-(-n - 1)) = 2 ^ (n + 1) := by
        congr 1; ring
      rw [h2, zpow_add_one₀ (by norm_num)]
      linarith
    · have h1 : -(-n - 1) = n + 1 := by ring
      have h2 : -(-n - 1) - 1 = n := by ring
      rw [h2, h1]
      exact ⟨EReal.coe_le_coe_iff.mpr hn1, EReal.coe_lt_coe_iff.mpr hn2⟩
  · right
    have hge : δ₀ / 4 ≤ r := not_lt.mp hsmall
    have hq : 0 ≤ 8 * r / δ₀ := by positivity
    refine ⟨⌊8 * r / δ₀⌋₊, ?_, ?_, ?_⟩
    · refine Nat.le_floor ?_
      rw [Nat.cast_ofNat, le_div_iff₀ hδ]
      linarith
    · have := Nat.floor_le hq
      rw [le_div_iff₀ hδ] at this
      apply EReal.coe_le_coe_iff.mpr
      linarith
    · have := Nat.lt_floor_add_one (8 * r / δ₀)
      rw [div_lt_iff₀ hδ] at this
      apply EReal.coe_lt_coe_iff.mpr
      linarith

/-- Almost surely, on `E₀(w₀, P₂, P₊, P₋)` a nonnegative `Φ_0^+` is infinite: the countably many
regime events are null. -/
theorem ae_e0_phiZero_eq_top (hF638 : Stmt.F638) (hF639 : Stmt.F639) (hF640 : Stmt.F640)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ) (A₀ : ℝ) (Ms : ℝ)
    (hMs : Ms = Mstar A₀ t₀ γ hc.2.2.1) (hA₀ : 6 * μ.1 (toPlane (1, 0)) < A₀) :
    ∀ᵐ ω ∂P, ∀ (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex),
      Pplus.length = Pminus.length → Pplus ≠ Pminus → ∀ ρ : Slope,
        e0Event P μ C J O Ms w₀ P₂ Pplus Pminus ω ρ → 0 ≤ phiZero O ω ρ →
          phiZero O ω ρ ≠ ⊤ → False := by
  have key : ∀ (w₀ : Vertex) (P₂ Pplus Pminus : List Vertex), ∀ᵐ ω ∂P,
      Pplus.length = Pminus.length → Pplus ≠ Pminus → ∀ ρ : Slope,
        e0Event P μ C J O Ms w₀ P₂ Pplus Pminus ω ρ → 0 ≤ phiZero O ω ρ →
          phiZero O ω ρ ≠ ⊤ → False := by
    intro w₀ P₂ Pplus Pminus
    by_cases hcond : Pplus.length = Pminus.length ∧ Pplus ≠ Pminus
    · obtain ⟨hlen, hne⟩ := hcond
      have hA : ∀ᵐ ω ∂P, ∀ j : ℕ, 2 ≤ j → ω ∉ {ω | ∃ ρ : Slope,
          e0Event P μ C J O Ms w₀ P₂ Pplus Pminus ω ρ ∧ phiZero O ω ρ ∈
            Set.Ico (((j : ℝ) * δ₀ / 8 : ℝ) : EReal)
              (((j : ℝ) * δ₀ / 8 + δ₀ / 8 : ℝ) : EReal)} := by
        refine ae_all_iff.2 fun j => ?_
        by_cases hj : 2 ≤ j
        · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
            (hF638 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ w₀ P₂ Pplus Pminus hlen hne j hj
              (e0Event P μ C J O Ms w₀ P₂ Pplus Pminus) (fun _ _ => Iff.rfl))] with ω h _
          exact h
        · exact Filter.Eventually.of_forall fun ω h => absurd h hj
      have hB : ∀ᵐ ω ∂P, ∀ k : ℤ, (2 : ℝ) ^ (-k) ≤ δ₀ → ω ∉ {ω | ∃ ρ : Slope,
          e0Event P μ C J O Ms w₀ P₂ Pplus Pminus ω ρ ∧ phiZero O ω ρ ∈
            Set.Ico (((2 : ℝ) ^ (-k - 1) : ℝ) : EReal) (((2 : ℝ) ^ (-k) : ℝ) : EReal)} := by
        refine ae_all_iff.2 fun k => ?_
        by_cases hk : (2 : ℝ) ^ (-k) ≤ δ₀
        · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
            (hF639 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ w₀ P₂ Pplus Pminus hlen hne k hk
              (e0Event P μ C J O Ms w₀ P₂ Pplus Pminus) (fun _ _ => Iff.rfl))] with ω h _
          exact h
        · exact Filter.Eventually.of_forall fun ω h => absurd h hk
      have hZ : ∀ᵐ ω ∂P, ω ∉ {ω | ∃ ρ : Slope,
          e0Event P μ C J O Ms w₀ P₂ Pplus Pminus ω ρ ∧ phiZero O ω ρ = (0 : EReal)} :=
        measure_eq_zero_iff_ae_notMem.mp
          (hF640 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ w₀ P₂ Pplus Pminus hlen hne
            (e0Event P μ C J O Ms w₀ P₂ Pplus Pminus) (fun _ _ => Iff.rfl))
      filter_upwards [hA, hB, hZ] with ω hA' hB' hZ'
      intro _ _ ρ hE h0 hfin
      rcases regime_cover hc.2.1 h0 hfin with h | ⟨k, hk, hmem⟩ | ⟨j, hj, hmem⟩
      · exact hZ' ⟨ρ, hE, h⟩
      · exact hB' k hk ⟨ρ, hE, hmem⟩
      · exact hA' j hj ⟨ρ, hE, hmem⟩
    · exact Filter.Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hcond
  exact ae_all_iff.2 fun w₀ => ae_all_iff.2 fun P₂ => ae_all_iff.2 fun Pplus =>
    ae_all_iff.2 fun Pminus => key w₀ P₂ Pplus Pminus

end AnchoredExcessAux

end AhlbergHoffman.A2.PartF
