/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The `equal` lemma: the counting argument

An abstract form of the last step of the `equal` lemma. Let `T` preserve a probability measure, let
`G` be a measurable set ("`0` is good"), and let `Δ ω r` be a cocycle along the orbit,
`Δ (T^k ω) r = Δ ω (k + r) - Δ ω k`, which is sublinear, `Δ ω k / k → 0`, and strictly monotone
in a fixed direction `σ = ±1` between any two good times. Then `G` is null
(`Equal.measure_eq_zero_of_sublinear`).

The proof: almost every good time has a next good time (Poincaré recurrence); a good time whose next
good time is at most `M` steps later with an increment at least `δ` contributes `δ` to the increase
of `σ Δ` (`Equal.card_mul_le`, the chain of consecutive good times); sublinearity makes the
frequency of such times zero; and measure preservation with dominated convergence makes their
probability zero. No ergodicity of `T` is used; Birkhoff's theorem is also avoided.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.R418.Equal

/-- **The chain of consecutive good times.** If every marked time `k` (`s k`) is good, has a next
good time at most `M` later, and an increment at least `δ` there, and `σ Δ` increases strictly
between good times, then the number of marked times below `K` is at most `1 + 2 B / δ`, where `B`
bounds `|Δ|` below `K`. -/
theorem card_mul_le {g s : ℕ → Prop} [DecidablePred s] {Δ : ℕ → ℝ} {σ δ : ℝ} (hσ : |σ| = 1)
    (hS : ∀ k, s k → g k ∧ ∃ r, 1 ≤ r ∧ g (k + r) ∧ (∀ j, 0 < j → j < r → ¬ g (k + j)) ∧
      δ ≤ |Δ (k + r) - Δ k|)
    (hmono : ∀ j j', j < j' → g j → g j' → 0 < σ * (Δ j' - Δ j)) (K : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k < K, |Δ k| ≤ B) (hδ : 0 ≤ δ) :
    (((Finset.range K).filter s).card : ℝ) * δ ≤ δ + 2 * B := by
  have hσx : ∀ x : ℝ, 0 < σ * x → σ * x = |x| := fun x hx => by
    rcases abs_cases σ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hσ] at h; subst h; rw [one_mul] at hx ⊢; exact (abs_of_pos hx).symm
    · have : σ = -1 := by linarith
      subst this
      rw [neg_one_mul] at hx ⊢
      rw [abs_of_neg (by linarith)]
  -- the chain claim
  have claim : ∀ K, ((Finset.range K).filter s).card = 0 ∨ ∃ a l, a < K ∧ l < K ∧ s a ∧ s l ∧
      (((Finset.range K).filter s).card - 1 : ℝ) * δ ≤ σ * (Δ l - Δ a) := by
    intro K
    induction K with
    | zero => left; simp
    | succ K ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hK : s K
      · rw [ite_eq_left hK, Finset.card_insert_of_notMem (by simp)]
        right
        rcases ih with h0 | ⟨a, l, ha, hl, hsa, hsl, hch⟩
        · refine ⟨K, K, by omega, by omega, hK, hK, ?_⟩
          rw [h0]; simp
        · refine ⟨a, K, by omega, by omega, hsa, hK, ?_⟩
          obtain ⟨hgl, r, hr1, hgr, hgap, hδr⟩ := hS l hsl
          have hgK := (hS K hK).1
          have hlr : l + r ≤ K := by
            by_contra h
            exact hgap (K - l) (by omega) (by omega) (by rwa [show l + (K - l) = K by omega])
          have h1 : δ ≤ σ * (Δ (l + r) - Δ l) := by
            rw [hσx _ (hmono l (l + r) (by omega) hgl hgr)]; exact hδr
          have h2 : 0 ≤ σ * (Δ K - Δ (l + r)) := by
            rcases hlr.lt_or_eq with h | h
            · exact (hmono _ _ h hgr hgK).le
            · rw [h, sub_self, mul_zero]
          push_cast
          have : σ * (Δ K - Δ a) = σ * (Δ K - Δ (l + r)) + σ * (Δ (l + r) - Δ l) +
            σ * (Δ l - Δ a) := by ring
          rw [this]
          nlinarith
      · rw [ite_eq_right hK]
        rcases ih with h0 | ⟨a, l, ha, hl, hsa, hsl, hch⟩
        · exact Or.inl h0
        · exact Or.inr ⟨a, l, by omega, by omega, hsa, hsl, hch⟩
  rcases claim K with h0 | ⟨a, l, ha, hl, -, -, hch⟩
  · rw [h0]; simp; linarith
  · have h1 : σ * (Δ l - Δ a) ≤ |Δ l - Δ a| := by
      calc σ * (Δ l - Δ a) ≤ |σ * (Δ l - Δ a)| := le_abs_self _
        _ = |Δ l - Δ a| := by rw [abs_mul, hσ, one_mul]
    have h2 : |Δ l - Δ a| ≤ |Δ l| + |Δ a| := abs_sub _ _
    have := hB l hl
    have := hB a ha
    nlinarith

/-- A sublinear sequence has sublinear running maxima, in the form `|a k| ≤ ε k + C`. -/
theorem exists_affine_bound {a : ℕ → ℝ} (ha : Tendsto (fun k : ℕ => a k / k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ k, |a k| ≤ ε * k + C := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((ha.eventually (Metric.ball_mem_nhds 0 hε)).and
    (eventually_gt_atTop 0))
  refine ⟨∑ k ∈ Finset.range k₀, |a k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun k => ?_⟩
  by_cases hk : k < k₀
  · have h : |a k| ≤ ∑ i ∈ Finset.range k₀, |a i| :=
      Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hk)
    have : (0 : ℝ) ≤ ε * k := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := hk₀ k (by omega)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by exact_mod_cast h2 : (0 : ℝ) < k),
      div_lt_iff₀ (by exact_mod_cast h2 : (0 : ℝ) < k)] at h1
    have : (0 : ℝ) ≤ ∑ k ∈ Finset.range k₀, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Ω}

/-- The marked times: good, with a next good time at most `M` later and an increment at least
`δ` there. -/
def marked (T : Ω → Ω) (G : Set Ω) (Δ : Ω → ℕ → ℝ) (M : ℕ) (δ : ℝ) : Set Ω :=
  {ω | ω ∈ G ∧ ∃ r ∈ Finset.Icc 1 M, T^[r] ω ∈ G ∧ (∀ j ∈ Finset.Ioo 0 r, T^[j] ω ∉ G) ∧
    δ ≤ |Δ ω r|}

theorem measurableSet_marked (hT : Measurable T) {G : Set Ω} (hG : MeasurableSet G)
    {Δ : Ω → ℕ → ℝ} (hΔm : ∀ r, Measurable fun ω => Δ ω r) (M : ℕ) (δ : ℝ) :
    MeasurableSet (marked T G Δ M δ) := by
  have heq : marked T G Δ M δ = G ∩ ⋃ r ∈ Finset.Icc 1 M, ((T^[r]) ⁻¹' G ∩
      (⋂ j ∈ Finset.Ioo 0 r, (T^[j]) ⁻¹' Gᶜ) ∩ {ω | δ ≤ |Δ ω r|}) := by
    ext ω
    simp only [marked, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, mem_iInter,
      mem_compl_iff, exists_prop]
    constructor
    · rintro ⟨h1, r, hr, h2, h3, h4⟩; exact ⟨h1, r, hr, ⟨h2, h3⟩, h4⟩
    · rintro ⟨h1, r, hr, ⟨h2, h3⟩, h4⟩; exact ⟨h1, r, hr, h2, h3, h4⟩
  rw [heq]
  refine hG.inter (Finset.measurableSet_biUnion _ fun r _ => ?_)
  refine (((hT.iterate r) hG).inter (Finset.measurableSet_biInter _ fun j _ =>
    (hT.iterate j) hG.compl)).inter ?_
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hΔm r))

/-- **The counting argument of Lemma `equal`.** -/
theorem measure_eq_zero_of_sublinear [IsProbabilityMeasure P] (hT : MeasurePreserving T P P)
    {G : Set Ω} (hG : MeasurableSet G) {Δ : Ω → ℕ → ℝ} (hΔm : ∀ r, Measurable fun ω => Δ ω r)
    (hcoc : ∀ᵐ ω ∂P, ∀ k r, Δ (T^[k] ω) r = Δ ω (k + r) - Δ ω k)
    (hmono : ∀ᵐ ω ∂P, ∃ σ : ℝ, |σ| = 1 ∧ ∀ j j', j < j' → T^[j] ω ∈ G → T^[j'] ω ∈ G →
      0 < σ * (Δ ω j' - Δ ω j))
    (hsub : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => Δ ω k / k) atTop (𝓝 0)) : P G = 0 := by
  classical
  have hTm := hT.measurable
  -- Step 1: marked sets are null
  have hnull : ∀ M (δ : ℝ), 0 < δ → P (marked T G Δ M δ) = 0 := by
    intro M δ hδ
    set S := marked T G Δ M δ with hSdef
    have hSm : MeasurableSet S := measurableSet_marked hTm hG hΔm M δ
    set φ : ℕ → Ω → ℝ := fun K ω => (∑ k ∈ Finset.range K, S.indicator 1 (T^[k] ω)) / K
    have hφm : ∀ K, Measurable (φ K) := fun K => by
      refine Measurable.div_const (Finset.measurable_sum _ fun k _ => ?_) _
      exact (measurable_const.indicator hSm).comp (hTm.iterate k)
    have hφint : ∀ K, 1 ≤ K → ∫ ω, φ K ω ∂P = P.real S := by
      intro K hK
      simp only [φ]
      rw [integral_div, integral_finsetSum _ fun k _ =>
        ((integrable_const 1).indicator hSm).comp_measurable (hTm.iterate k) |>.congr
          (Eventually.of_forall fun _ => rfl)]
      have : ∀ k, ∫ ω, S.indicator 1 (T^[k] ω) ∂P = P.real S := fun k => by
        rw [show (fun ω => S.indicator (1 : Ω → ℝ) (T^[k] ω)) = (T^[k] ⁻¹' S).indicator 1 from
          funext fun ω => by simp [Set.indicator]]
        rw [integral_indicator_one ((hTm.iterate k) hSm), measureReal_def, measureReal_def,
          (hT.iterate k).measure_preimage hSm.nullMeasurableSet]
      simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hφle : ∀ K ω, |φ K ω| ≤ 1 := by
      intro K ω
      simp only [φ]
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      rw [abs_div, abs_of_nonneg (Finset.sum_nonneg fun k _ => Set.indicator_nonneg
        (fun _ _ => zero_le_one) _), abs_of_pos (by exact_mod_cast hK : (0 : ℝ) < K),
        div_le_one (by exact_mod_cast hK)]
      calc ∑ k ∈ Finset.range K, S.indicator 1 (T^[k] ω)
          ≤ ∑ k ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
            Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = K := by simp
    -- pointwise convergence to zero
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun K => φ K ω) atTop (𝓝 0) := by
      filter_upwards [hcoc, hmono, hsub] with ω hco hmo hsu
      obtain ⟨σ, hσ, hσm⟩ := hmo
      have hS : ∀ k, T^[k] ω ∈ S → T^[k] ω ∈ G ∧ ∃ r, 1 ≤ r ∧ T^[k + r] ω ∈ G ∧
          (∀ j, 0 < j → j < r → T^[k + j] ω ∉ G) ∧ δ ≤ |Δ ω (k + r) - Δ ω k| := by
        rintro k ⟨hkG, r, hr, hrG, hgap, hδr⟩
        rw [Finset.mem_Icc] at hr
        refine ⟨hkG, r, hr.1, ?_, fun j hj hjr => ?_, ?_⟩
        · rwa [add_comm, Function.iterate_add_apply]
        · rw [add_comm, Function.iterate_add_apply]
          exact hgap j (Finset.mem_Ioo.2 ⟨hj, hjr⟩)
        · rwa [← hco k r]
      have hcount : ∀ K, ∀ ε > 0, ∀ C, 0 ≤ C → (∀ k, |Δ ω k| ≤ ε * k + C) →
          (((Finset.range K).filter fun k => T^[k] ω ∈ S).card : ℝ) * δ ≤
            δ + 2 * (ε * K + C) := by
        intro K ε hε C hC hbd
        exact card_mul_le (g := fun k => T^[k] ω ∈ G) hσ hS hσm K (by positivity)
          (fun k hk => (hbd k).trans (by gcongr)) hδ.le
      have hφeq : ∀ K, φ K ω = (((Finset.range K).filter fun k => T^[k] ω ∈ S).card : ℝ) / K := by
        intro K
        simp only [φ]
        congr 1
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : T^[k] ω ∈ S <;> simp [h]
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨C, hC0, hC⟩ := exists_affine_bound hsu (show 0 < η * δ / 4 by positivity)
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((δ + 2 * C) / (δ * (η / 2)))
      refine ⟨K₀ + 1, fun K hK => ?_⟩
      have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      have hc := hcount K _ (by positivity) C hC0 hC
      rw [Real.dist_eq, sub_zero, hφeq, abs_of_nonneg (by positivity), div_lt_iff₀ hKpos]
      have hK' : (δ + 2 * C) / (δ * (η / 2)) < K := by
        have : (K₀ : ℝ) + 1 ≤ K := by exact_mod_cast hK
        linarith
      rw [div_lt_iff₀ (by positivity)] at hK'
      nlinarith
    have hdct := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun K => (hφm K).aestronglyMeasurable) (integrable_const 1)
      (fun K => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφle K ω) hlim
    rw [integral_zero] at hdct
    have hconst : Tendsto (fun K => ∫ ω, φ K ω ∂P) atTop (𝓝 (P.real S)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun K hK => (hφint K hK).symm⟩)
    have := tendsto_nhds_unique hconst hdct
    rwa [measureReal_eq_zero_iff] at this
  -- Step 2: almost every good point is marked for some `M, δ`
  have hrec := (hT.conservative).ae_mem_imp_frequently_image_mem hG.nullMeasurableSet
  have hsub' : G ≤ᵐ[P] ⋃ M : ℕ, ⋃ n : ℕ, marked T G Δ M (1 / (n + 1)) := by
    filter_upwards [hrec, hcoc, hmono] with ω hω hco hmo hωG
    obtain ⟨σ, hσ, hσm⟩ := hmo
    have hex : ∃ r, 1 ≤ r ∧ T^[r] ω ∈ G := by
      obtain ⟨r, hrG, hr⟩ := ((hω hωG).and_eventually (eventually_ge_atTop 1)).exists
      exact ⟨r, hr, hrG⟩
    set r := Nat.find hex
    obtain ⟨hr1, hrG⟩ := Nat.find_spec hex
    have hgap : ∀ j, 0 < j → j < r → T^[j] ω ∉ G := fun j hj hjr hjG =>
      Nat.find_min hex hjr ⟨hj, hjG⟩
    have h0 : Δ ω 0 = 0 := by
      have := hco 0 0
      simp at this
      linarith
    have hpos := hσm 0 r (by omega) (by simpa using hωG) hrG
    rw [h0, sub_zero] at hpos
    have hne : 0 < |Δ ω r| := abs_pos.2 fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
    simp only [mem_iUnion]
    exact ⟨r, n, hωG, r, Finset.mem_Icc.2 ⟨hr1, le_rfl⟩, hrG,
      fun j hj => hgap j (Finset.mem_Ioo.1 hj).1 (Finset.mem_Ioo.1 hj).2, hn.le⟩
  exact measure_mono_null_ae hsub' (measure_iUnion_null fun M => measure_iUnion_null fun n =>
    hnull M _ (by positivity))

end AhlbergHoffman.R418.Equal
