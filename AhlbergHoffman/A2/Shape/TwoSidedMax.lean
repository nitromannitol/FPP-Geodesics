/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Maximal
public import AhlbergHoffman.A2.Shape.ErgodicAux

/-!
# Two-sided maximal domination (helper)

For `f ∈ L^r`, `r > 1`, and a measure-preserving equivalence `T`, the two-sided averages
`(2N+1)⁻¹ ∑_{|i| ≤ N} |f ∘ T^i|` are dominated by `M_T |f| + M_{T⁻¹} |f| ∈ L^r` (Wiener's maximal
inequality for `T` and `T⁻¹`, `Maximal.lean`); for `r = ∞` by the essential bound of `f`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An `ℝ≥0∞`-valued measurable function with finite `p`-th moment has its real part in `L^r`,
`p = r.toReal`. -/
theorem memLp_toReal_of_lintegral_rpow_lt_top {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    {F : α → ℝ≥0∞} (hF : Measurable F) (hFp : ∫⁻ x, F x ^ r.toReal ∂μ < ∞) :
    MemLp (fun x => (F x).toReal) r μ := by
  have hm : AEStronglyMeasurable (fun x => (F x).toReal) μ :=
    hF.ennreal_toReal.aestronglyMeasurable
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hr0 hrtop hm).2 ?_
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hFp
  refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- The maximal average of `ofReal |f|` has a finite `p`-th moment and is finite a.e. -/
theorem lintegral_maxAvg_rpow_lt_top [IsProbabilityMeasure μ] {S : α → α}
    (hS : MeasurePreserving S μ μ) {f : α → ℝ} (hfm : Measurable f) {r : ℝ≥0∞} (hr : 1 < r)
    (hrtop : r ≠ ∞) (hf : MemLp f r μ) :
    ∫⁻ x, maxAvg S (fun y => ENNReal.ofReal |f y|) x ^ r.toReal ∂μ < ∞ := by
  have hr0 : r ≠ 0 := (lt_trans zero_lt_one hr).ne'
  have hp1 : 1 < r.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrtop).2 hr
    rwa [ENNReal.toReal_one] at this
  have hφ : Measurable fun y => ENNReal.ofReal |f y| :=
    (continuous_abs.measurable.comp hfm).ennreal_ofReal
  have hφp : ∫⁻ y, (ENNReal.ofReal |f y|) ^ r.toReal ∂μ < ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hr0 hrtop hf.eLpNorm_lt_top
    simpa only [Real.enorm_eq_ofReal_abs] using h
  have hmain := lintegral_rpow_le_of_weakType' μ (maxAvg S fun y => ENNReal.ofReal |f y|)
    (fun y => ENNReal.ofReal |f y|) r.toReal hp1 (measurable_maxAvg hS.measurable hφ) hφ
    (fun t ht => maxAvg_weakType hS hφ ht)
  exact lt_of_le_of_lt hmain (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφp)

omit [MeasurableSpace α] in
/-- Real-valued averages of `|f|` are bounded by the real part of the maximal average. -/
theorem inv_mul_birkhoffSum_le_toReal_maxAvg {S : α → α} {f : α → ℝ} {x : α}
    (hx : maxAvg S (fun y => ENNReal.ofReal |f y|) x ≠ ∞) (N : ℕ) :
    (N : ℝ)⁻¹ * birkhoffSum S (fun y => |f y|) N x ≤
      (maxAvg S (fun y => ENNReal.ofReal |f y|) x).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hx, ← maxAvg_term S (fun y => |f y|)
    (fun y => abs_nonneg _) N x]
  exact le_iSup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ *
    ∑ k ∈ Finset.range N, ENNReal.ofReal |f (S^[k] x)|) N

theorem exists_memLp_twoSided_average_le_of_measurable [IsProbabilityMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {r : ℝ≥0∞} (hr : 1 < r) {f : α → ℝ} (hfm : Measurable f)
    (hf : MemLp f r μ) :
    ∃ g : α → ℝ, MemLp g r μ ∧ ∀ᵐ x ∂μ, ∀ N : ℕ,
      (∑ i ∈ Finset.Icc (-(N : ℤ)) N, |f ((T.toEquiv ^ i) x)|) / (2 * N + 1) ≤ g x := by
  rcases eq_or_ne r ∞ with rfl | hrtop
  · -- the essentially bounded case
    set C := (eLpNorm f ∞ μ).toReal with hCdef
    have hC : ∀ᵐ y ∂μ, |f y| ≤ C := by
      have hfin : eLpNormEssSup f μ ≠ ∞ := by
        rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
        exact hf.eLpNorm_ne_top
      filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with y hy
      have h := ENNReal.toReal_mono hfin hy
      rwa [toReal_enorm, Real.norm_eq_abs, ← eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    have hCall : ∀ᵐ x ∂μ, ∀ i : ℤ, |f ((T.toEquiv ^ i) x)| ≤ C :=
      ae_all_iff.2 fun i => (measurePreserving_zpow hT i).quasiMeasurePreserving.ae hC
    refine ⟨fun _ => C, memLp_const C, ?_⟩
    filter_upwards [hCall] with x hx N
    have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
    rw [div_le_iff₀ hpos]
    calc ∑ i ∈ Finset.Icc (-(N : ℤ)) N, |f ((T.toEquiv ^ i) x)|
        ≤ ∑ _i ∈ Finset.Icc (-(N : ℤ)) N, C := Finset.sum_le_sum fun i _ => hx i
      _ = C * (2 * N + 1) := by rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg]; ring
  · have hr0 : r ≠ 0 := (lt_trans zero_lt_one hr).ne'
    have hp0 : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    set φ : α → ℝ≥0∞ := fun y => ENNReal.ofReal |f y| with hφdef
    have hφ : Measurable φ := (continuous_abs.measurable.comp hfm).ennreal_ofReal
    have hTs : MeasurePreserving T.symm μ μ := hT.symm T
    have hplus := lintegral_maxAvg_rpow_lt_top hT hfm hr hrtop hf
    have hminus := lintegral_maxAvg_rpow_lt_top hTs hfm hr hrtop hf
    have hmplus : Measurable (maxAvg T φ) := measurable_maxAvg hT.measurable hφ
    have hmminus : Measurable (maxAvg T.symm φ) := measurable_maxAvg hTs.measurable hφ
    refine ⟨fun x => (maxAvg T φ x).toReal + (maxAvg T.symm φ x).toReal,
      (memLp_toReal_of_lintegral_rpow_lt_top hr0 hrtop hmplus hplus).add
        (memLp_toReal_of_lintegral_rpow_lt_top hr0 hrtop hmminus hminus), ?_⟩
    have hfin : ∀ {S : α → α}, Measurable S →
        ∫⁻ x, maxAvg S φ x ^ r.toReal ∂μ < ∞ → ∀ᵐ x ∂μ, maxAvg S φ x ≠ ∞ := by
      intro S hS hlt
      filter_upwards [ae_lt_top ((measurable_maxAvg hS hφ).pow_const r.toReal) hlt.ne] with x hx
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos hp0] at hx
      exact lt_irrefl _ hx
    filter_upwards [hfin hT.measurable hplus, hfin hTs.measurable hminus] with x hxplus hxminus N
    have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
    have hpos' : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have e := sum_Icc_zpow_eq T (fun y => |f y|) N x
    have bplus := inv_mul_birkhoffSum_le_toReal_maxAvg hxplus (N + 1)
    have bminus := inv_mul_birkhoffSum_le_toReal_maxAvg hxminus (N + 1)
    have nplus : 0 ≤ birkhoffSum T (fun y => |f y|) (N + 1) x :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have nminus : 0 ≤ birkhoffSum T.symm (fun y => |f y|) (N + 1) x :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [inv_mul_le_iff₀ hpos'] at bplus bminus
    -- e is already beta-reduced
    rw [e, div_le_iff₀ hpos]
    have hN : ((N + 1 : ℕ) : ℝ) ≤ 2 * N + 1 := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have tplus : 0 ≤ (maxAvg T φ x).toReal := ENNReal.toReal_nonneg
    have tminus : 0 ≤ (maxAvg T.symm φ x).toReal := ENNReal.toReal_nonneg
    nlinarith [abs_nonneg (f x)]

/-- **Two-sided maximal domination (helper)** in `L^r`, `r > 1`. -/
theorem exists_memLp_twoSided_average_le' [IsProbabilityMeasure μ] {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {r : ℝ≥0∞} (hr : 1 < r) {f : α → ℝ} (hf : MemLp f r μ) :
    ∃ g : α → ℝ, MemLp g r μ ∧ ∀ᵐ x ∂μ, ∀ N : ℕ,
      (∑ i ∈ Finset.Icc (-(N : ℤ)) N, |f ((T.toEquiv ^ i) x)|) / (2 * N + 1) ≤ g x := by
  set f' := hf.aestronglyMeasurable.mk f with hf'def
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  obtain ⟨g, hg, hbound⟩ := exists_memLp_twoSided_average_le_of_measurable hT hr
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.ae_eq hff')
  refine ⟨g, hg, ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ i : ℤ, f ((T.toEquiv ^ i) x) = f' ((T.toEquiv ^ i) x) :=
    ae_all_iff.2 fun i => (measurePreserving_zpow hT i).quasiMeasurePreserving.ae hff'
  filter_upwards [hall, hbound] with x hx hb N
  simpa only [hx] using hb N

end AhlbergHoffman.A2
