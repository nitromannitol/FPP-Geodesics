/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Core
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Trans
public import AhlbergHoffman.A2.PartB.CornerFlux.Phase

/-!
# Phase rays almost everywhere on the level space, from the path alone

The set of parameters where the phase property holds quantifies over rays and is not obviously
measurable.  We replace it by the measurable set of `(ω, t)` where every coordinate satisfies a
rational difference-quotient condition against the measurable derivative; for a path whose
coordinates are Lipschitz the condition forces differentiability.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The rational difference-quotient condition. -/
def RatDiff (F D : Config × ℝ → ℝ) (y : Config × ℝ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ h : ℚ, 0 < |(h : ℝ)| → |(h : ℝ)| < δ →
    |F (y.1, y.2 + h) - F y - D y * h| ≤ ε * |(h : ℝ)|

theorem measurableSet_ratDiff {F D : Config × ℝ → ℝ} (hF : Measurable F) (hD : Measurable D) :
    MeasurableSet {y | RatDiff F D y} := by
  have hs : ∀ h : ℚ, Measurable (fun y : Config × ℝ => (y.1, y.2 + (h : ℝ))) := fun h =>
    measurable_fst.prodMk (measurable_snd.add_const _)
  have hm : ∀ h : ℚ, ∀ ε : ℚ, MeasurableSet {y : Config × ℝ |
      |F (y.1, y.2 + h) - F y - D y * h| ≤ ε * |(h : ℝ)|} := fun h ε =>
    measurableSet_le ((continuous_abs.measurable.comp (((hF.comp (hs h)).sub hF).sub (hD.mul_const _)))) measurable_const
  have heq : {y | RatDiff F D y} = ⋂ ε : ℚ, ⋂ _ : 0 < ε, ⋃ δ : ℚ, ⋃ _ : 0 < δ,
      ⋂ h : ℚ, ⋂ _ : 0 < |(h : ℝ)|, ⋂ _ : |(h : ℝ)| < δ,
        {y : Config × ℝ | |F (y.1, y.2 + h) - F y - D y * h| ≤ ε * |(h : ℝ)|} := by
    ext y
    simp only [RatDiff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    simp only [exists_prop]
  rw [heq]
  exact MeasurableSet.iInter fun ε => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hm h ε

/-- The rational condition implies differentiability for a function continuous near the point. -/
theorem hasDerivAt_of_ratDiff {f : ℝ → ℝ} {a b t d : ℝ} (hf : ContinuousOn f (Icc a b))
    (ht : t ∈ Ioo a b)
    (h : ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, 0 < |(q : ℝ)| → |(q : ℝ)| < δ →
      |f (t + q) - f t - d * q| ≤ ε * |(q : ℝ)|) :
    HasDerivAt f d t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ε, hε0, hεc⟩ := exists_rat_btwn hc
  obtain ⟨δ, hδ, hq⟩ := h ε (by exact_mod_cast hε0)
  set η : ℝ := min (δ : ℝ) (min (t - a) (b - t)) with hη
  have hηpos : 0 < η := lt_min (by exact_mod_cast hδ) (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηa : η ≤ t - a := (min_le_right _ _).trans (min_le_left _ _)
  have hηb : η ≤ b - t := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hηpos] with r hr
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hcont : ∀ u : ℝ, |u| < η → ContinuousAt (fun u => f (t + u)) u := by
    intro u hu
    have hu' := abs_lt.1 hu
    have hmem : t + u ∈ Ioo a b := ⟨by linarith only [hu'.1, hηa], by linarith only [hu'.2, hηb]⟩
    exact (hf.continuousAt (Icc_mem_nhds hmem.1 hmem.2)).comp (continuousAt_const.add continuousAt_id)
  have hgoal : |f (t + r) - f t - d * r| ≤ ε * |r| := by
    have hrc : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
      rw [(Rat.denseRange_cast (𝕜 := ℝ)).closure_range]; exact mem_univ _
    obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.1 hrc
    choose q hq' using hx
    have hqlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 r) := by
      rw [show (fun n => (q n : ℝ)) = x from funext hq']; exact hxlim
    have hev : ∀ᶠ n in atTop, |(q n : ℝ)| < η :=
      (continuous_abs.continuousAt.tendsto.comp hqlim).eventually (gt_mem_nhds hr)
    have hlim : Tendsto (fun n => |f (t + q n) - f t - d * q n| - ε * |(q n : ℝ)|) atTop
        (𝓝 (|f (t + r) - f t - d * r| - ε * |r|)) := by
      have h1 : Tendsto (fun n => f (t + q n)) atTop (𝓝 (f (t + r))) :=
        (hcont r hr).tendsto.comp hqlim
      exact (((h1.sub_const _).sub (hqlim.const_mul d)).abs).sub
        ((continuous_abs.continuousAt.tendsto.comp hqlim).const_mul _)
    have hle : ∀ᶠ n in atTop, |f (t + q n) - f t - d * q n| - ε * |(q n : ℝ)| ≤ 0 := by
      filter_upwards [hev] with n hn
      by_cases h0 : (q n : ℝ) = 0
      · simp [h0]
      · have := hq (q n) (abs_pos.2 h0) (lt_of_lt_of_le hn hηδ)
        linarith only [this]
    have := le_of_tendsto hlim hle
    linarith only [this]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have e : r * d = d * r := mul_comm _ _
  rw [e]
  have : (ε : ℝ) * |r| ≤ c * |r| := mul_le_mul_of_nonneg_right hεc.le (abs_nonneg _)
  linarith only [hgoal, this]

/-- Differentiability gives the rational condition. -/
theorem ratDiff_of_hasDerivAt {f : ℝ → ℝ} {t d : ℝ} (hd : HasDerivAt f d t) :
    ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, 0 < |(q : ℝ)| → |(q : ℝ)| < δ →
      |f (t + q) - f t - d * q| ≤ ε * |(q : ℝ)| := by
  intro ε hε
  have h := hasDerivAt_iff_isLittleO_nhds_zero.1 hd
  have h2 := Asymptotics.isLittleO_iff.1 h (show (0 : ℝ) < ε by exact_mod_cast hε)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨δ, hδ0, hδη⟩ := exists_rat_btwn hη
  refine ⟨δ, by exact_mod_cast hδ0, fun q _ hq => ?_⟩
  have := hball (y := (q : ℝ)) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith only [hq, hδη])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at this
  rw [mul_comm d]
  exact this

/-- The coordinates of a variation path are continuous on the parameter interval. -/
theorem VariationPath.continuousOn_coordinate {ω : Config} {Ga Gb : Config → Vertex → Ray}
    {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}
    (h : VariationPath ω Ga Gb L B τ σ Ba Bb) (x y : Vertex) :
    ContinuousOn (fun r => B r x y) (Icc 0 L) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_coordinate h.additive
    (fun e u v hu hv => h.edge_lipschitz e u v hu hv) x y
  exact hK.continuousOn

theorem ae_levelMeasure_phase_of_path (P : Measure Config) [IsProbabilityMeasure P]
    {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray}
    {Ba Bb : Config → Cocycle} {Ga Gb : Config → Vertex → Ray}
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (htight : ∀ᵐ ω ∂P, ∀ t ∈ closure (Set.range (τ ω)), t ∈ Set.Ioo 0 (L ω) → ∀ x, ∃ g,
      Interior Ga Gb ω x g ∧ TightFor ω (B ω t) g) :
    ∀ᵐ p ∂levelMeasure P L, p ∈ levelWindow L → PhaseAt B τ Ga Gb p.1 p.2.1 p.2.2 := by
  set good : Config → Prop := fun ω =>
    VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω) ∧
      ∀ t ∈ closure (Set.range (τ ω)), t ∈ Set.Ioo 0 (L ω) → ∀ x, ∃ g,
        Interior Ga Gb ω x g ∧ TightFor ω (B ω t) g with hgooddef
  have hgood : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hpath, htight] with ω h1 h2 using ⟨h1, h2⟩
  set S : Set Config := (toMeasurable P {ω | ¬ good ω})ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSgood : ∀ ω ∈ S, good ω := by
    intro ω hω
    by_contra hng
    exact hω (subset_toMeasurable P {ω | ¬ good ω} hng)
  have hSae : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff]
    have : {ω | ¬ ω ∈ S} = toMeasurable P {ω | ¬ good ω} := by
      ext ω; simp [hS]
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hgood
  let F : Vertex → Config × ℝ → ℝ := fun y q => B q.1 q.2 0 y
  let D : Vertex → Config × ℝ → ℝ := fun y q => deriv (fun r => B q.1 r 0 y) q.2
  have hQ : MeasurableSet {q : Config × ℝ | q.1 ∈ S ∧ ∀ y, RatDiff (F y) (D y) q} := by
    have : {q : Config × ℝ | q.1 ∈ S ∧ ∀ y, RatDiff (F y) (D y) q} =
        (Prod.fst ⁻¹' S) ∩ ⋂ y, {q | RatDiff (F y) (D y) q} := by
      ext q; simp
    rw [this]
    exact (hSm.preimage measurable_fst).inter (MeasurableSet.iInter fun y =>
      measurableSet_ratDiff (hfam.coordinate_measurable 0 y) (hfam.deriv_measurable 0 y))
  have hfib := Cur.ae_levelMeasure_of_fibre (P := P) (L := L)
    (Q := fun ω t => ω ∈ S ∧ ∀ y, RatDiff (F y) (D y) (ω, t)) hfam.length_measurable hQ (by
    filter_upwards [hgood, hSae] with ω hg hSω
    filter_upwards [Cur.ae_differentiableAt_coordinate hg.1,
      ae_restrict_mem measurableSet_Ioo] with t hd _
    refine ⟨hSω, fun y => ?_⟩
    exact ratDiff_of_hasDerivAt (hd 0 y).hasDerivAt)
  filter_upwards [hfib] with p hp hw
  obtain ⟨hpS, hpR⟩ := hp
  obtain ⟨hp1, hp2⟩ := hSgood _ hpS
  have ht : p.2.1 ∈ Ioo 0 (L p.1) := ⟨hw.1, hw.2⟩
  have hdiff : ∀ y, DifferentiableAt ℝ (fun r => B p.1 r 0 y) p.2.1 := fun y =>
    (hasDerivAt_of_ratDiff (hp1.continuousOn_coordinate 0 y) ht (hpR y)).differentiableAt
  intro _ x
  exact phase_at_param hp1 hp2 ht hdiff p.2.2 x

end AhlbergHoffman.A2.PartB.CornerFlux
