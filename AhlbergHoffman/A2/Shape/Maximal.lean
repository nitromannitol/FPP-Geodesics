/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.MaximalLemma
public import AhlbergHoffman.Infra.Ergodic.Birkhoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Wiener's maximal inequality in `L^p`

Adapted from `LatticeProb/Prob/AkcogluKrengelAE/BirkhoffLpMaximalProved.lean` of the Lattice-Probability
library (its weak-type maximal bound, its Marcinkiewicz-type interpolation and their layer-cake helpers),
with the maximal ergodic lemma of `Infra/Ergodic/MaximalLemma.lean` in place of the library's.

* `maxAvg T f x = sup_N N⁻¹ ∑_{k < N} f(T^k x)` (the same formula as `A2.maxAverage`);
* `maxAvg_weakType`: `t μ{maxAvg f > t} ≤ ∫_{maxAvg f > t} f`;
* `lintegral_rpow_le_of_weakType'`: a restricted weak-type bound gives
  `∫ g^p ≤ (p / (p - 1))^p ∫ f^p` for `p > 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2

/-! ### Layer-cake helpers (adapted from Lattice-Probability) -/

/-- The half-line integral of `t ^ (q - 1)` diverges for `q > 0`. -/
theorem lintegral_Ioi_rpow_sub_one_eq_top {q : ℝ} (hq : 0 < q) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 1)) = ⊤ := by
  by_contra h
  have hmeas : Measurable fun t : ℝ => t ^ (q - 1) := measurable_id.pow_const _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ => t ^ (q - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.rpow_nonneg ht.le _
  have hint : IntegrableOn (fun t : ℝ => t ^ (q - 1)) (Set.Ioi 0) volume :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.2 h)⟩
  have h1 := (integrableOn_Ioi_rpow_iff (s := q - 1) (t := 1) one_pos).1
    (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  linarith

/-- Layer cake formula for `ℝ≥0∞`-valued functions and an arbitrary measure. -/
theorem lintegral_rpow_layer_cake {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ≥0∞} (hX : Measurable X) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, X ω ^ q ∂μ = ENNReal.ofReal q * ∫⁻ t in Set.Ioi (0 : ℝ),
      μ {ω | ENNReal.ofReal t < X ω} * ENNReal.ofReal (t ^ (q - 1)) := by
  by_cases h : μ {ω | X ω = ⊤} = 0
  · have hae : ∀ᵐ ω ∂μ, X ω ≠ ⊤ := by
      rw [ae_iff]
      simpa using h
    have h1 : ∫⁻ ω, X ω ^ q ∂μ = ∫⁻ ω, ENNReal.ofReal ((X ω).toReal ^ q) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le, ENNReal.ofReal_toReal hω]
    rw [h1, lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Filter.Eventually.of_forall fun ω => ENNReal.toReal_nonneg)
      hX.ennreal_toReal.aemeasurable hq]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hset : μ {a | t < (X a).toReal} = μ {ω | ENNReal.ofReal t < X ω} := by
      refine measure_congr ?_
      filter_upwards [hae] with ω hω
      exact propext (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hω).symm
    rw [hset]
  · have hmeasT : MeasurableSet {ω | X ω = ⊤} := measurableSet_eq_fun hX measurable_const
    have hL : ∫⁻ ω, X ω ^ q ∂μ = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ⊤ * μ {ω | X ω = ⊤} := (ENNReal.top_mul h).symm
        _ = ∫⁻ ω, {ω | X ω = ⊤}.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂μ :=
          (lintegral_indicator_const hmeasT ⊤).symm
        _ ≤ ∫⁻ ω, X ω ^ q ∂μ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : X ω = ⊤
          · simp [Set.indicator, hω, ENNReal.top_rpow_of_pos hq]
          · simp [Set.indicator, hω]
    have hmeasG : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (q - 1)) :=
      (measurable_id.pow_const _).ennreal_ofReal
    rw [hL]
    refine (eq_top_iff.2 ?_).symm
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal q * (μ {ω | X ω = ⊤} * ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (q - 1))) := by
          rw [lintegral_Ioi_rpow_sub_one_eq_top hq, ENNReal.mul_top h,
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hq).ne']
      _ = ENNReal.ofReal q * ∫⁻ t in Set.Ioi (0 : ℝ),
            μ {ω | X ω = ⊤} * ENNReal.ofReal (t ^ (q - 1)) := by
          rw [lintegral_const_mul _ hmeasG]
      _ ≤ _ := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) _
          refine mul_le_mul_left (measure_mono fun ω hω => ?_) _
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [hω]
          exact ENNReal.ofReal_lt_top

theorem lintegral_Ioo_rpow_eq {s r : ℝ} (hs : 0 ≤ s) (hr : -1 < r) :
    ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (s ^ (r + 1) / (r + 1)) := by
  have hIntU : IntervalIntegrable (fun t : ℝ => t ^ r) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hInt : IntegrableOn (fun t : ℝ => t ^ r) (Ioo 0 s) volume :=
    hIntU.1.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 s)] (fun t : ℝ => t ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le r
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0)]
  ring

theorem lintegral_Ioi_Iio_rpow {s r : ℝ} (hs : 0 ≤ s) (hr : -1 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ r) * (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) t
      = ENNReal.ofReal (s ^ (r + 1) / (r + 1)) := by
  rw [show (fun t : ℝ => ENNReal.ofReal (t ^ r) * (Iio s).indicator (fun _ => (1 : ℝ≥0∞)) t)
        = (Iio s).indicator (fun t => ENNReal.ofReal (t ^ r)) from by
    funext t; by_cases h : t < s <;> simp [Set.indicator, h]]
  rw [setLIntegral_indicator measurableSet_Iio,
    show Iio s ∩ Ioi (0 : ℝ) = Ioo 0 s from by ext t; simp [Ioo, and_comm],
    lintegral_Ioo_rpow_eq hs hr]

/-- Pointwise value of the `Ioi 0` integral of `t^(p-2)` on `t < gN x`. -/
theorem lintegral_Ioi_cond_rpow_eq {Ω : Type*} (gN : Ω → ℝ≥0∞) (hgNlt : ∀ x, gN x < ∞) (p : ℝ)
    (hp : 1 < p) (x : Ω) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
        (if ENNReal.ofReal t < gN x then (1 : ℝ≥0∞) else 0)
      = ENNReal.ofReal (1 / (p - 1)) * gN x ^ (p - 1) := by
  have hs : 0 ≤ (gN x).toReal := ENNReal.toReal_nonneg
  have hr : -1 < p - 2 := by linarith
  have hx : gN x ≠ ∞ := ne_of_lt (hgNlt x)
  have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
        (if ENNReal.ofReal t < gN x then (1 : ℝ≥0∞) else 0)
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
        (Iio ((gN x).toReal)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [Set.indicator_apply]
    by_cases h : ENNReal.ofReal t < gN x
    · have htlt : t < (gN x).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx).1 h
      simp [h, htlt]
    · have htge : ¬ t < (gN x).toReal := fun htlt =>
        h ((ENNReal.ofReal_lt_iff_lt_toReal ht.le hx).2 htlt)
      simp [h, htge]
  rw [hcongr, lintegral_Ioi_Iio_rpow hs hr]
  rw [show p - 2 + 1 = p - 1 by ring]
  have hpm : 0 < p - 1 := by linarith
  rw [show (gN x).toReal ^ (p - 1) / (p - 1) = (gN x).toReal ^ (p - 1) * (1 / (p - 1)) by
    rw [div_eq_mul_one_div]]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs (p - 1)),
    ← ENNReal.ofReal_rpow_of_nonneg hs hpm.le, ENNReal.ofReal_toReal hx]
  ring

/-- Pointwise `iSup` of truncated powers. -/
theorem iSup_min_rpow (a : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (⨆ N : ℕ, (min a (N : ℝ≥0∞)) ^ p) = a ^ p := by
  apply iSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro N; exact ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith)
  · intro w hw
    rcases eq_or_ne a ∞ with rfl | ha
    · have hwtop : w < (⨆ N : ℕ, (N : ℝ≥0∞)) := by
        rw [ENNReal.iSup_natCast]
        rwa [ENNReal.top_rpow_of_pos (by linarith : (0 : ℝ) < p)] at hw
      rw [lt_iSup_iff] at hwtop
      obtain ⟨N, hN⟩ := hwtop
      refine ⟨N, lt_of_lt_of_le hN ?_⟩
      have hmin : min (⊤ : ℝ≥0∞) (N : ℝ≥0∞) = (N : ℝ≥0∞) := min_eq_right le_top
      rw [hmin]
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · subst hN0; simp
      · calc (N : ℝ≥0∞) = (N : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
          _ ≤ (N : ℝ≥0∞) ^ p :=
              ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNpos) hp
    · obtain ⟨N, hN⟩ := exists_nat_ge a.toReal
      refine ⟨N, ?_⟩
      have haN : a ≤ (N : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal ha]
        simpa using ENNReal.ofReal_le_ofReal hN
      rwa [min_eq_left haN]

/-- Pointwise `iSup` of truncations at a natural-number level. -/
theorem iSup_min_natCast (a : ℝ≥0∞) : (⨆ N : ℕ, min a (N : ℝ≥0∞)) = a := by
  apply le_antisymm
  · exact iSup_le fun N => min_le_left _ _
  · rcases eq_or_ne a ∞ with rfl | ha
    · simpa only [min_top_left, ENNReal.iSup_natCast] using le_top
    · obtain ⟨N, hN⟩ := exists_nat_ge a.toReal
      refine le_iSup_of_le N (le_min le_rfl ?_)
      rw [← ENNReal.ofReal_toReal ha]
      simpa using ENNReal.ofReal_le_ofReal hN

theorem iSup_add_iSup_of_monotone {A B : ℕ → ℝ≥0∞} (hA : Monotone A) (hB : Monotone B) :
    (⨆ i, A i) + (⨆ j, B j) = ⨆ k, (A k + B k) := by
  rw [ENNReal.iSup_add]
  simp_rw [ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le; intro i
    apply iSup_le; intro j
    exact le_iSup_of_le (max i j)
      (add_le_add (hA (le_max_left i j)) (hB (le_max_right i j)))
  · apply iSup_le; intro k
    exact le_iSup_of_le k (le_iSup_of_le k le_rfl)

theorem sum_iSup_of_monotone {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ≥0∞)
    (hg : ∀ k, Monotone (g k)) :
    (∑ k ∈ s, ⨆ M, g k M) = ⨆ M, ∑ k ∈ s, g k M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      simp_rw [Finset.sum_insert ha]
      rw [iSup_add_iSup_of_monotone (hg a)
          (fun M N hMN => Finset.sum_le_sum fun k _ => hg k hMN)]

/-! ### The maximal average and its weak type -/

/-- The one-sided maximal average `sup_N N⁻¹ ∑_{k < N} f(T^k x)` (the formula of
`A2.maxAverage`). -/
noncomputable def maxAvg {α : Type*} (T : α → α) (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ⨆ N : ℕ, (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, f (T^[k] x)

variable {α : Type*} {T : α → α}

/-- Truncating the function truncates the maximal function, the suprema recovering it. -/
theorem maxAvg_iSup_min (T : α → α) (f : α → ℝ≥0∞) :
    maxAvg T f = fun x => ⨆ M : ℕ, maxAvg T (fun x => min (f x) (M : ℝ≥0∞)) x := by
  funext x
  simp only [maxAvg]
  rw [iSup_comm]
  congr 1
  funext N
  rw [← ENNReal.mul_iSup]
  congr 1
  rw [show (∑ k ∈ Finset.range N, f (T^[k] x))
        = ∑ k ∈ Finset.range N, ⨆ M : ℕ, min (f (T^[k] x)) (M : ℝ≥0∞) from
      Finset.sum_congr rfl (fun k _ => (iSup_min_natCast _).symm)]
  rw [sum_iSup_of_monotone (s := Finset.range N)
      (g := fun k M => min (f (T^[k] x)) (M : ℝ≥0∞))
      (fun k M N hMN => min_le_min le_rfl (by exact_mod_cast hMN))]

theorem maxAvg_mono {f₁ f₂ : α → ℝ≥0∞} (h : f₁ ≤ f₂) : maxAvg T f₁ ≤ maxAvg T f₂ := by
  intro x
  simp only [maxAvg]
  refine iSup_le fun N => ?_
  exact le_iSup_of_le N (mul_le_mul' (le_refl _) (Finset.sum_le_sum fun k _ => h _))

theorem measurable_maxAvg [MeasurableSpace α] (hT : Measurable T) {f : α → ℝ≥0∞} (hf : Measurable f) :
    Measurable (maxAvg T f) :=
  Measurable.iSup fun _ => measurable_const.mul
    (Finset.measurable_sum _ fun k _ => hf.comp (hT.iterate k))

/-- The average of the `ℝ≥0∞`-valued `ofReal ∘ h` is `ofReal` of the real average. -/
theorem maxAvg_term (T : α → α) (h : α → ℝ) (hnn : ∀ x, 0 ≤ h x) (N : ℕ) (x : α) :
    (N : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range N, ENNReal.ofReal (h (T^[k] x))
      = ENNReal.ofReal ((N : ℝ)⁻¹ * birkhoffSum T h N x) := by
  cases N with
  | zero => simp
  | succ n =>
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn _)]
      have hNinv : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
      rw [hNinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)]
      rfl

/-- The crossing set of `ofReal ∘ h` at level `t > 0` is the set where some Birkhoff sum of
`h - t` is positive. -/
theorem setOf_lt_maxAvg_eq (T : α → α) (h : α → ℝ) (hnn : ∀ x, 0 ≤ h x) {t : ℝ} (ht : 0 < t) :
    {x | ENNReal.ofReal t < maxAvg T (fun y => ENNReal.ofReal (h y)) x} =
      {x | ∃ n, 0 < birkhoffSum T (fun y => h y - t) n x} := by
  ext x
  simp only [mem_ofPred_eq, maxAvg, lt_iSup_iff, maxAvg_term T h hnn,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, birkhoffSum_sub_const_apply]
  refine exists_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul, birkhoffSum_zero_apply, sub_zero, lt_irrefl,
      iff_false, not_lt]
    exact ht.le
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_eq_div, lt_div_iff₀ hn', sub_pos, mul_comm]

variable [MeasurableSpace α] {μ : Measure α}

/-- The restricted maximal inequality for a bounded nonnegative function (Garsia's lemma). -/
theorem ofReal_mul_measure_le_setLIntegral [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {h : α → ℝ} (hm : Measurable h) (hint : Integrable h μ) (hnn : ∀ x, 0 ≤ h x) {c : ℝ}
    (hc : 0 < c) :
    ENNReal.ofReal c * μ {x | ∃ n, 0 < birkhoffSum T (fun y => h y - c) n x} ≤
      ∫⁻ x in {x | ∃ n, 0 < birkhoffSum T (fun y => h y - c) n x}, ENNReal.ofReal (h x) ∂μ := by
  set E := {x | ∃ n, 0 < birkhoffSum T (fun y => h y - c) n x} with hE
  have hgm : Measurable fun y => h y - c := hm.sub measurable_const
  have hgi : Integrable (fun y => h y - c) μ := hint.sub (integrable_const c)
  have h0 := setIntegral_setOf_exists_birkhoffSum_pos_nonneg hT hgm hgi
  rw [← hE] at h0
  have hsplit : ∫ x in E, (h x - c) ∂μ = (∫ x in E, h x ∂μ) - c * μ.real E := by
    rw [integral_sub hint.integrableOn (integrable_const c), setIntegral_const, smul_eq_mul]
    ring
  rw [hsplit] at h0
  have hcle : c * μ.real E ≤ ∫ x in E, h x ∂μ := by linarith
  have h2 : ENNReal.ofReal (∫ x in E, h x ∂μ) = ∫⁻ x in E, ENNReal.ofReal (h x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Filter.Eventually.of_forall hnn)
  calc ENNReal.ofReal c * μ E
      = ENNReal.ofReal c * ENNReal.ofReal (μ.real E) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ = ENNReal.ofReal (c * μ.real E) := (ENNReal.ofReal_mul hc.le).symm
    _ ≤ ENNReal.ofReal (∫ x in E, h x ∂μ) := ENNReal.ofReal_le_ofReal hcle
    _ = ∫⁻ x in E, ENNReal.ofReal (h x) ∂μ := h2

/-- **The maximal ergodic inequality, weak type**. -/
theorem maxAvg_weakType [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {f : α → ℝ≥0∞}
    (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < maxAvg T f x} ≤
      ∫⁻ x, {x | ENNReal.ofReal t < maxAvg T f x}.indicator f x ∂μ := by
  let fM : ℕ → α → ℝ≥0∞ := fun M x => min (f x) (M : ℝ≥0∞)
  have hfMmeas : ∀ M, Measurable (fM M) := fun M => hf.min measurable_const
  have hMbound : ∀ M, ENNReal.ofReal t * μ {x | ENNReal.ofReal t < maxAvg T (fM M) x} ≤
      ∫⁻ x, ({x | ENNReal.ofReal t < maxAvg T (fM M) x}.indicator f) x ∂μ := by
    intro M
    set h : α → ℝ := fun x => (fM M x).toReal with hh
    have hfin : ∀ x, fM M x ≠ ∞ :=
      fun x => ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
    have hnn : ∀ x, 0 ≤ h x := fun x => ENNReal.toReal_nonneg
    have heq : (fun x => ENNReal.ofReal (h x)) = fM M :=
      funext fun x => ENNReal.ofReal_toReal (hfin x)
    have hmeas : Measurable h := (hfMmeas M).ennreal_toReal
    have hint : Integrable h μ := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable (M : ℝ) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      calc (fM M x).toReal ≤ ((M : ℝ≥0∞)).toReal :=
            ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)
        _ = (M : ℝ) := ENNReal.toReal_natCast M
    have hset : {x | ∃ n, 0 < birkhoffSum T (fun y => h y - t) n x} =
        {x | ENNReal.ofReal t < maxAvg T (fM M) x} := by
      rw [← setOf_lt_maxAvg_eq T h hnn ht, heq]
    have hEmeas : MeasurableSet {x | ENNReal.ofReal t < maxAvg T (fM M) x} :=
      measurableSet_lt measurable_const (measurable_maxAvg hT.measurable (hfMmeas M))
    have hbound := ofReal_mul_measure_le_setLIntegral hT hmeas hint hnn ht
    rw [hset] at hbound
    calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < maxAvg T (fM M) x}
        ≤ ∫⁻ x in {x | ENNReal.ofReal t < maxAvg T (fM M) x}, ENNReal.ofReal (h x) ∂μ :=
          hbound
      _ = ∫⁻ x in {x | ENNReal.ofReal t < maxAvg T (fM M) x}, fM M x ∂μ := by rw [heq]
      _ ≤ ∫⁻ x in {x | ENNReal.ofReal t < maxAvg T (fM M) x}, f x ∂μ :=
            setLIntegral_mono' hEmeas (fun x _ => min_le_left _ _)
      _ = ∫⁻ x, ({x | ENNReal.ofReal t < maxAvg T (fM M) x}.indicator f) x ∂μ := by
            rw [lintegral_indicator hEmeas]
  set E : ℕ → Set α := fun M => {x | ENNReal.ofReal t < maxAvg T (fM M) x} with hE
  have hEmono : Monotone E := by
    intro M N hMN x hx
    have hx' : ENNReal.ofReal t < maxAvg T (fM M) x := by
      simpa only [hE, Set.mem_ofPred_eq] using hx
    have hgoal : ENNReal.ofReal t < maxAvg T (fM N) x :=
      lt_of_lt_of_le hx' (maxAvg_mono (fun y => min_le_min le_rfl (by exact_mod_cast hMN)) x)
    simpa only [hE, Set.mem_ofPred_eq] using hgoal
  have hEunion : (⋃ M, E M) = {x | ENNReal.ofReal t < maxAvg T f x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hE]
    constructor
    · rintro ⟨M, hM⟩
      exact lt_of_lt_of_le hM (maxAvg_mono (fun y => min_le_left _ _) x)
    · intro hx
      have hsup : maxAvg T f x = ⨆ M, maxAvg T (fM M) x := congr_fun (maxAvg_iSup_min T f) x
      rw [hsup, lt_iSup_iff] at hx
      exact hx
  have hEsup : (⨆ M, μ (E M)) = μ {x | ENNReal.ofReal t < maxAvg T f x} := by
    refine iSup_eq_of_tendsto (fun m n hmn => measure_mono (hEmono hmn)) ?_
    have := tendsto_measure_iUnion_atTop (μ := μ) hEmono
    rwa [hEunion] at this
  calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < maxAvg T f x}
      = ENNReal.ofReal t * (⨆ M, μ (E M)) := by rw [hEsup]
    _ = ⨆ M, ENNReal.ofReal t * μ (E M) := ENNReal.mul_iSup _ _
    _ ≤ ⨆ M, ∫⁻ x, (E M).indicator f x ∂μ := iSup_le fun M => le_iSup_of_le M (hMbound M)
    _ ≤ ∫⁻ x, ({x | ENNReal.ofReal t < maxAvg T f x}.indicator f) x ∂μ := by
        refine iSup_le fun M => ?_
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ E M
        · have hxbig : x ∈ {y | ENNReal.ofReal t < maxAvg T f y} := by
            rw [← hEunion]; exact Set.mem_iUnion.mpr ⟨M, hx⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxbig]
        · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- **From weak type to strong type**: a
restricted weak-type bound gives `∫ g^p ≤ (p / (p - 1))^p ∫ f^p` for `p > 1`. -/
theorem lintegral_rpow_le_of_weakType' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g f : Ω → ℝ≥0∞) (p : ℝ) (hp : 1 < p)
    (hg : Measurable g) (hf : Measurable f)
    (hweak : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} ≤
        ∫⁻ x, ({x | ENNReal.ofReal t < g x}.indicator f) x ∂μ) :
    ∫⁻ x, g x ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, f x ^ p ∂μ := by
  have hCpos : 0 < (p / (p - 1)) ^ p :=
    Real.rpow_pos_of_pos (by positivity) p
  by_cases hB : ∫⁻ x, f x ^ p ∂μ = ∞
  · have hC : ENNReal.ofReal ((p / (p - 1)) ^ p) ≠ 0 :=
      (ENNReal.ofReal_pos.2 hCpos).ne'
    rw [hB, ENNReal.mul_top hC]
    exact le_top
  have key : ∀ N : ℕ, ∫⁻ x, (min (g x) (N:ℝ≥0∞)) ^ p ∂μ ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, f x ^ p ∂μ := by
    intro N
    let gN : Ω → ℝ≥0∞ := fun x => min (g x) (N:ℝ≥0∞)
    have hgNmeas : Measurable gN := hg.min measurable_const
    have hgNlt : ∀ x, gN x < ∞ := fun x =>
      lt_of_le_of_lt (min_le_right _ _) (by simp)
    have hgNpow_meas : Measurable (fun x => gN x ^ (p - 1)) :=
      (ENNReal.continuous_rpow_const (y := p - 1)).measurable.comp hgNmeas
    have hweakN : ∀ t : ℝ, 0 < t →
        ENNReal.ofReal t * μ {x | ENNReal.ofReal t < gN x} ≤
          ∫⁻ x, ({x | ENNReal.ofReal t < gN x}.indicator f) x ∂μ := by
      intro t ht
      by_cases htN : t < (N : ℝ)
      · have hset : {x | ENNReal.ofReal t < gN x} = {x | ENNReal.ofReal t < g x} := by
          ext x
          simp only [gN, Set.mem_ofPred_eq]
          constructor
          · intro h; exact lt_of_lt_of_le h (min_le_left _ _)
          · intro h
            refine lt_min h ?_
            rw [ENNReal.ofReal_lt_iff_lt_toReal ht.le (by simp)]
            simpa using htN
        rw [hset]; exact hweak t ht
      · have hset : {x | ENNReal.ofReal t < gN x} = ∅ := by
          ext x
          simp only [gN, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h2 : ENNReal.ofReal t < (N : ℝ≥0∞) := lt_of_lt_of_le h (min_le_right _ _)
          rw [ENNReal.ofReal_lt_iff_lt_toReal ht.le (by simp)] at h2
          rw [ENNReal.toReal_natCast] at h2
          exact absurd h2 (not_lt.mpr (le_of_not_gt htN))
        rw [hset]; simp
    have hinner : ∀ x : Ω,
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p-2)) *
            ({y : Ω | ENNReal.ofReal t < gN y}.indicator f) x
          = ENNReal.ofReal (1/(p-1)) * (f x * gN x ^ (p-1)) := by
      intro x
      have hψ : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p-2)) *
          (if ENNReal.ofReal t < gN x then (1:ℝ≥0∞) else 0)) := by
        refine ((measurable_id.pow_const (p-2)).ennreal_ofReal).mul ?_
        rw [show (fun t : ℝ => if ENNReal.ofReal t < gN x then (1:ℝ≥0∞) else 0)
            = ({t : ℝ | ENNReal.ofReal t < gN x}.indicator (fun _ => (1:ℝ≥0∞))) from by
              funext t; simp only [Set.indicator_apply, Set.mem_ofPred_eq]]
        exact measurable_const.indicator
          (measurableSet_lt measurable_id.ennreal_ofReal measurable_const)
      have hstep : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p-2)) *
            ({y : Ω | ENNReal.ofReal t < gN y}.indicator f) x
          = f x * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p-2)) *
            (if ENNReal.ofReal t < gN x then (1:ℝ≥0∞) else 0) := by
        rw [← lintegral_const_mul (f x) hψ]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases h : ENNReal.ofReal t < gN x
        · simp only [h, ite_true]; ring
        · simp only [h, ite_false, mul_zero]
      rw [hstep, lintegral_Ioi_cond_rpow_eq gN hgNlt p hp x]
      ring
    have hpt : ∀ t : ℝ, 0 < t →
        μ {x | ENNReal.ofReal t < gN x} * ENNReal.ofReal (t ^ (p-1)) ≤
          ENNReal.ofReal (t ^ (p-2)) *
            ∫⁻ x, ({x | ENNReal.ofReal t < gN x}.indicator f) x ∂μ := by
      intro t ht
      have hfact : ENNReal.ofReal (t ^ (p-1)) =
          ENNReal.ofReal t * ENNReal.ofReal (t ^ (p-2)) := by
        rw [← ENNReal.ofReal_mul ht.le]
        congr 1
        rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht 1 (p-2), Real.rpow_one]
      calc μ {x | ENNReal.ofReal t < gN x} * ENNReal.ofReal (t ^ (p-1))
          = ENNReal.ofReal (t ^ (p-2)) *
              (ENNReal.ofReal t * μ {x | ENNReal.ofReal t < gN x}) := by
            rw [hfact]; ring
        _ ≤ ENNReal.ofReal (t ^ (p-2)) *
              ∫⁻ x, ({x | ENNReal.ofReal t < gN x}.indicator f) x ∂μ := by
            gcongr
            exact hweakN t ht
    have hφ : AEMeasurable (Function.uncurry (fun (t : ℝ) (x : Ω) =>
          ENNReal.ofReal (t ^ (p-2)) * ({y : Ω | ENNReal.ofReal t < gN y}.indicator f) x))
        ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
      apply Measurable.aemeasurable
      have heq : Function.uncurry (fun (t : ℝ) (x : Ω) =>
            ENNReal.ofReal (t ^ (p-2)) * ({y : Ω | ENNReal.ofReal t < gN y}.indicator f) x)
          = fun z : ℝ × Ω => ENNReal.ofReal (z.1 ^ (p-2)) *
              ({y : Ω | ENNReal.ofReal z.1 < gN y}.indicator f) z.2 := by
        funext z; rfl
      rw [heq]
      have hset : MeasurableSet {z : ℝ × Ω | ENNReal.ofReal z.1 < gN z.2} :=
        measurableSet_lt (measurable_fst.ennreal_ofReal) (hgNmeas.comp measurable_snd)
      exact ((measurable_fst.pow_const (p-2)).ennreal_ofReal).mul
        ((hf.comp measurable_snd).indicator hset)
    have hstep1 :
        ∫⁻ t in Ioi (0:ℝ), μ {x | ENNReal.ofReal t < gN x} * ENNReal.ofReal (t ^ (p-1))
          ≤ ENNReal.ofReal (1/(p-1)) * ∫⁻ x, f x * gN x ^ (p-1) ∂μ := by
      calc ∫⁻ t in Ioi (0:ℝ), μ {x | ENNReal.ofReal t < gN x} * ENNReal.ofReal (t ^ (p-1))
          ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p-2)) *
                ∫⁻ x, ({x | ENNReal.ofReal t < gN x}.indicator f) x ∂μ :=
              setLIntegral_mono' measurableSet_Ioi fun t ht => hpt t ht
        _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (t ^ (p-2)) *
                ({x | ENNReal.ofReal t < gN x}.indicator f) x ∂μ := by
              refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
              exact (lintegral_const_mul _
                (hf.indicator (measurableSet_lt measurable_const hgNmeas))).symm
        _ = ∫⁻ x, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (p-2)) *
                ({y : Ω | ENNReal.ofReal t < gN y}.indicator f) x) ∂μ :=
              lintegral_lintegral_swap hφ
        _ = ∫⁻ x, ENNReal.ofReal (1/(p-1)) * (f x * gN x ^ (p-1)) ∂μ := by
              refine lintegral_congr fun x => ?_
              exact hinner x
        _ = ENNReal.ofReal (1/(p-1)) * ∫⁻ x, f x * gN x ^ (p-1) ∂μ := by
              rw [show (fun x : Ω => ENNReal.ofReal (1/(p-1)) * (f x * gN x ^ (p-1)))
                  = fun x : Ω => ENNReal.ofReal (1/(p-1)) * (f * fun x => gN x ^ (p-1)) x by
                    funext x; rw [Pi.mul_apply]]
              exact lintegral_const_mul _ (hf.mul hgNpow_meas)
    have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aemeasurable
      hgNpow_meas.aemeasurable
    have hqpow : (fun x => (gN x ^ (p-1)) ^ (p/(p-1))) = fun x => gN x ^ p := by
      funext x
      rw [← ENNReal.rpow_mul, mul_comm (p - 1) (p / (p - 1)),
        div_mul_cancel₀ p (by linarith : p - 1 ≠ 0)]
    rw [hqpow] at hHolder
    set S := ∫⁻ x, f x * gN x ^ (p-1) ∂μ with hS
    set X := ∫⁻ x, gN x ^ p ∂μ with hX
    set Y := ∫⁻ x, f x ^ p ∂μ with hY
    set K := ENNReal.ofReal (p/(p-1)) with hK
    have hcomb : X ≤ K * S := by
      rw [hX, hK, hS]
      calc ∫⁻ x, gN x ^ p ∂μ
          = ENNReal.ofReal p * ∫⁻ t in Ioi (0:ℝ),
              μ {x | ENNReal.ofReal t < gN x} * ENNReal.ofReal (t ^ (p-1)) :=
              lintegral_rpow_layer_cake hgNmeas (by linarith)
        _ ≤ ENNReal.ofReal p *
              (ENNReal.ofReal (1/(p-1)) * ∫⁻ x, f x * gN x ^ (p-1) ∂μ) := by
              gcongr
        _ = ENNReal.ofReal (p/(p-1)) * ∫⁻ x, f x * gN x ^ (p-1) ∂μ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ p)]
              congr 1
              ring_nf
    have hHolder' : S ≤ Y ^ (1/p) * X ^ (1/(p/(p-1))) := by
      have h1 : ∫⁻ a, (f * fun x => gN x ^ (p-1)) a ∂μ = S := by
        rw [hS]; exact lintegral_congr (fun a => by rw [Pi.mul_apply])
      have h2 : Y ^ (1/p) * X ^ (1/(p/(p-1)))
          = (∫⁻ x, f x ^ p ∂μ) ^ (1/p) * (∫⁻ x, gN x ^ p ∂μ) ^ (1/(p/(p-1))) := by
        rw [hY, hX]
      rw [← h1, ← h2]
      exact hHolder
    have hmain : X ≤ K * (Y ^ (1/p) * X ^ (1/(p/(p-1)))) := by
      calc X ≤ K * S := hcomb
        _ ≤ K * (Y ^ (1/p) * X ^ (1/(p/(p-1)))) := by
              gcongr
    by_cases hX0 : X = 0
    · rw [hX0]; exact zero_le
    · have hXtop : X ≠ ∞ := by
        rw [hX]
        have hle : ∫⁻ x, gN x ^ p ∂μ ≤ (N:ℝ≥0∞)^p * μ univ := by
          rw [← lintegral_const]
          exact lintegral_mono fun x => ENNReal.rpow_le_rpow (min_le_right _ _) (by linarith : (0:ℝ) ≤ p)
        rw [measure_univ, mul_one] at hle
        exact ne_of_lt (lt_of_le_of_lt hle
          (ENNReal.rpow_lt_top_of_nonneg (by linarith : (0:ℝ) ≤ p) (by simp)))
      have hpne : p ≠ 0 := by linarith
      have hone : 1/p + 1/(p/(p-1)) = 1 := by
        rw [one_div, one_div]
        exact hpq.inv_add_inv_eq_one
      have hXsplit : X = X^(1/p) * X^(1/(p/(p-1))) := by
        rw [← ENNReal.rpow_add _ _ hX0 hXtop, hone, ENNReal.rpow_one]
      have hqpos : 0 < 1/(p/(p-1)) := by positivity
      have hXq_ne0 : X^(1/(p/(p-1))) ≠ 0 := by
        intro h
        rw [ENNReal.rpow_eq_zero_iff] at h
        rcases h with ⟨hXz, _⟩ | ⟨hXz, hlt⟩
        · exact hX0 hXz
        · exact absurd hlt (not_lt.mpr (by positivity))
      have hXq_lt : X^(1/(p/(p-1))) < ∞ :=
        ENNReal.rpow_lt_top_of_nonneg hqpos.le hXtop
      have hcancel : X^(1/p) ≤ K * Y^(1/p) := by
        have hchain : X^(1/p) * X^(1/(p/(p-1))) ≤
            K * Y^(1/p) * X^(1/(p/(p-1))) := by
          calc X^(1/p) * X^(1/(p/(p-1))) = X := hXsplit.symm
            _ ≤ K * (Y^(1/p) * X^(1/(p/(p-1)))) := hmain
            _ = K * Y^(1/p) * X^(1/(p/(p-1))) := by rw [← mul_assoc]
        exact (ENNReal.mul_le_mul_iff_left hXq_ne0 (ne_of_lt hXq_lt)).1 hchain
      have h1 : (X^(1/p))^p = X := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hpne, ENNReal.rpow_one]
      have h2 : (K * Y^(1/p))^p = K^p * Y := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0:ℝ) ≤ p), ← ENNReal.rpow_mul,
            one_div_mul_cancel hpne, ENNReal.rpow_one]
      have hKp : K ^ p = ENNReal.ofReal ((p / (p - 1)) ^ p) := by
        rw [hK, ← ENNReal.ofReal_rpow_of_nonneg (by positivity : (0:ℝ) ≤ p/(p-1))
              (by linarith : (0:ℝ) ≤ p)]
      have hpow := ENNReal.rpow_le_rpow hcancel (by linarith : (0:ℝ) ≤ p)
      rw [h1, h2, hKp] at hpow
      exact hpow
  have hconv : ∫⁻ x, g x ^ p ∂μ =
      ⨆ N : ℕ, ∫⁻ x, (min (g x) (N:ℝ≥0∞)) ^ p ∂μ := by
    rw [← lintegral_iSup]
    · congr 1
      funext x
      exact (iSup_min_rpow (g x) hp.le).symm
    · intro N
      exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
        (hg.min measurable_const)
    · intro M N hMN x
      exact ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hMN)) (by linarith)
  rw [hconv]
  exact ciSup_le key

end AhlbergHoffman.A2
