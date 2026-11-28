/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.EdgeMultBoundAux2

/-!
# The expected edge-label multiplicity

`lintegral_edgeMult_le_of`: the bound on the expectation of the edge–label multiplicity from the per-bin
bound, with the statements of the earlier results (`h01`, `h03`, `h05`, `h07`, `h16`, `h23`, `h26`, `h32`,
`h201`, `h202`) as explicit hypotheses.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem lintegral_edgeMult_le_of
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) (μ : PlaneNorm)
    (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (hJ : J ∈ S.C)
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    (h23 : ∀ F : R418.Frame, Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ F.e₁) (upperDual μ F))
    (h26 : ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω (upperArm g) ρ ∧
        BusemannLinearTo ω (lowerArm g) (-ρ))
    (h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H))
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀)
    (h201 : ∀ (α β : Plane →L[ℝ] ℝ), α ∈ J.arc → β ∈ J.arc → J.r α < J.r β →
      ∀ (P' : Measure (Config × Config)) (X Y : Config × Config → Config) (_ : Measurable X)
      (_ : Measurable Y) (_ : P'.map X ≪ P) (_ : P'.map Y ≪ P),
      ∀ᵐ ω' ∂P', GainStmt J α β (X ω') (Y ω'))
    (h202 : ∀ (α β : Plane →L[ℝ] ℝ), α ∈ J.arc → β ∈ J.arc → J.r α < J.r β →
      ∀ (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b → ∀ (P' : Measure (Config × Config))
      [IsProbabilityMeasure P'] (X : Config × Config → Config), Measurable X → P'.map X ≪ P →
      ∀ (mark : ℤ → Set (Config × Config)), (∀ m, NullMeasurableSet (mark m) P') → ∀ (q : ℝ),
      (∀ m, (P' (mark m)).toReal = q) →
      (∀ᵐ ω' ∂P', ∀ m m' : ℤ, m < m' → ω' ∈ mark m → ω' ∈ mark m' →
        (∀ i : ℤ, m < i → i < m' → ω' ∉ mark i) →
          GainBound (X ω') α β (J.site (m' * l)) (J.site (m * l)) b) →
      b / l * q ≤ J.r β - J.r α) :
    ∃ C : ℝ≥0, ∀ (e : Edge) (H : ℕ), 1 ≤ H →
      ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P ≤ C * ((H : ℝ≥0∞) + 1) := by
  classical
  have hinj : Set.InjOn J.r J.arc := fun a ha b hb h => h23 J.F ha.1 hb.1 h
  have : IsProbabilityMeasure (edgeLaw P) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).2 inferInstance
  have hbb : (0 : ℝ) < (b₀ : ℝ) - a₀ := sub_pos.2 (by exact_mod_cast hab.1)
  have hpa : 0 < (edgeLaw P (Iic a₀)).toReal :=
    ENNReal.toReal_pos hab.2.1.ne' (measure_ne_top _ _)
  have hs := J.s_pos
  have hW := J.width_pos
  set c0 : ℝ := (3 / J.s + 4) * J.width / (((b₀ : ℝ) - a₀) * (edgeLaw P (Iic a₀)).toReal) with hc0
  have hc0pos : 0 ≤ c0 := by positivity
  refine ⟨c0.toNNReal, fun e H hH => ?_⟩
  set l := binSpacing J H with hl
  have hlr : (l : ℝ) ≤ (3 / J.s + 4) * ((H : ℝ) + 1) := by
    have h1 : (l : ℝ) ≤ (2 * (H : ℝ) + 3) / J.s + 4 := by
      rw [hl]; unfold binSpacing; push_cast
      have := Nat.ceil_lt_add_one (show 0 ≤ (2 * (H : ℝ) + 3) / J.s by positivity)
      linarith
    have h2 : (2 * (H : ℝ) + 3) / J.s ≤ 3 / J.s * ((H : ℝ) + 1) := by
      rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right (by nlinarith) hs.le
    have hH1 : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
    nlinarith
  set bb : ℝ := (b₀ : ℝ) - a₀ with hbbdef
  set pa : ℝ := (edgeLaw P (Iic a₀)).toReal with hpadef
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hmeasI : ∀ (α β : Plane →L[ℝ] ℝ), AEMeasurable ((binEvent S J b₀ H e α β).indicator
      (1 : Config → ℝ≥0∞)) P := fun α β =>
    aemeasurable_const.indicator₀ (nullMeasurableSet_binEvent hS J b₀ H e α β)
  have hbound : ∀ j, ∫⁻ ω, binCount S J b₀ H e j ω ∂P ≤ ENNReal.ofReal (l / (bb * pa) * J.width) := by
    intro j
    unfold binCount
    rw [lintegral_finsetSum' _ fun p _ => hmeasI p.1 p.2]
    have hper : ∀ p ∈ binsAt (S.DJ J) j, ∫⁻ ω, (binEvent S J b₀ H e p.1 p.2).indicator 1 ω ∂P ≤
        ENNReal.ofReal (l / (bb * pa)) * ENNReal.ofReal (J.r p.2 - J.r p.1) := by
      intro p hp
      have hb := (mem_binsAt _ _ _).1 hp
      have hα := (S.DJ J).sub j hb.1
      have hβ := (S.DJ J).sub j hb.2.1
      rw [lintegral_indicator_one₀ (nullMeasurableSet_binEvent hS J b₀ H e p.1 p.2)]
      have hm := measure_binEvent_le_of h01 h03 h05 h07 P hP μ D₀ S hS J h26 h32 a₀ b₀ hab p.1 p.2
        hα hβ (h201 p.1 p.2 hα hβ hb.2.2.1) (h202 p.1 p.2 hα hβ hb.2.2.1) e H hH
      rw [← ENNReal.ofReal_mul (by positivity)]
      calc P (binEvent S J b₀ H e p.1 p.2) = ENNReal.ofReal (P (binEvent S J b₀ H e p.1 p.2)).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal (hm.trans (le_of_eq ?_))
            ring
    calc ∑ p ∈ binsAt (S.DJ J) j, ∫⁻ ω, (binEvent S J b₀ H e p.1 p.2).indicator 1 ω ∂P
        ≤ ∑ p ∈ binsAt (S.DJ J) j, ENNReal.ofReal (l / (bb * pa)) * ENNReal.ofReal (J.r p.2 - J.r p.1) :=
          Finset.sum_le_sum hper
      _ = ENNReal.ofReal (l / (bb * pa)) * ∑ p ∈ binsAt (S.DJ J) j, ENNReal.ofReal (J.r p.2 - J.r p.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (l / (bb * pa)) * ENNReal.ofReal J.width :=
          mul_le_mul' le_rfl (sum_bin_widths_le hinj (S.DJ J) j)
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hfatou : ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (l / (bb * pa) * J.width) := by
    calc ∫⁻ ω, (edgeMult S J b₀ H ω e : ℝ≥0∞) ∂P
        ≤ ∫⁻ ω, liminf (fun j => binCount S J b₀ H e j ω) atTop ∂P :=
          lintegral_mono fun ω => edgeMult_le_liminf h16 hS hJ hinj b₀ H e ω
      _ ≤ liminf (fun j => ∫⁻ ω, binCount S J b₀ H e j ω ∂P) atTop := by
          refine lintegral_liminf_le' fun j => ?_
          unfold binCount
          exact Finset.aemeasurable_fun_sum _ (fun (p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) _ => hmeasI p.1 p.2)
      _ ≤ limsup (fun j => ∫⁻ ω, binCount S J b₀ H e j ω ∂P) atTop := liminf_le_limsup
      _ ≤ _ := limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hbound)
  refine hfatou.trans ?_
  have hd : 0 < bb * pa := mul_pos hbb hpa
  have hfin : l / (bb * pa) * J.width ≤ c0 * ((H : ℝ) + 1) := by
    calc l / (bb * pa) * J.width = l * (J.width / (bb * pa)) := by ring
      _ ≤ ((3 / J.s + 4) * ((H : ℝ) + 1)) * (J.width / (bb * pa)) :=
          mul_le_mul_of_nonneg_right hlr (by positivity)
      _ = c0 * ((H : ℝ) + 1) := by rw [hc0]; ring
  calc ENNReal.ofReal (l / (bb * pa) * J.width) ≤ ENNReal.ofReal (c0 * ((H : ℝ) + 1)) :=
        ENNReal.ofReal_le_ofReal hfin
    _ = (c0.toNNReal : ℝ≥0∞) * ((H : ℝ≥0∞) + 1) := by
        rw [ENNReal.ofReal_mul hc0pos, ENNReal.ofReal_add (Nat.cast_nonneg H) zero_le_one]
        simp [ENNReal.ofReal]

end AhlbergHoffman.Bigeo.Part2
