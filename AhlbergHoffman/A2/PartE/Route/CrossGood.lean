/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossDeriv

/-!
# The good times `𝒟(ω)` are a Borel set carrying the level measure

For the variation data `D` of the variation-parametrization lemma and the event `Ω = Ω_**`:

* `crossGood_measurableSet`: `{(ω, t) | ω ∈ Ω ∧ t ∈ 𝒟(ω)}` is Borel. The good time conditions are countably many
  derivative conditions on coordinates continuous on `[0, 𝔏(ω)]` (`crossDeriv_exists_measurableSet`) and the
  measurable normalization `∑_e c_e |∂_t b_t(e)| = 1`;
* `crossGood_ae_goodTimes`: for `ω ∈ Ω`, Lebesgue-almost every `t ∈ (0, 𝔏(ω))` is a good time (a.e.
  differentiability of the coordinates, the arc-length normalization `∑_e c_e |∂_t b_t(e)| = 1` a.e., and the a.e.
  derivative `r_z' = m_z` of every `r_z`);
* `crossGood_ae_levelMeasure`: hence the level measure is carried by `{ω ∉ Ω} ∪ {t ∈ 𝒟(ω)}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

theorem crossGood_mShift_zero (B : Config → ℝ → Cocycle) (ω : Config) (t : ℝ) :
    mShift B ω 0 t = ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (B ω r) e) t| := by
  simp [mShift, shiftEdge]

section Pointwise

variable {ω : Config} {Gm Ga Gb : Config → Vertex → Ray} {L : Config → ℝ} {B : Config → ℝ → Cocycle}
  {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray} {Ba Bb : Config → Cocycle}

theorem crossGood_continuousOn_edge
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) (e : EdgeIndex) :
    ContinuousOn (fun t => edgeValue (B ω t) e) (Icc 0 (L ω)) := by
  have hc : 0 ≤ (edgeCoeff e)⁻¹ := inv_nonneg.2 (edgeCoeff_pos e).le
  have hlip : LipschitzOnWith (edgeCoeff e)⁻¹.toNNReal (fun q => edgeValue (B ω q) e)
      (Icc 0 (L ω)) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hc]
    exact hω.edge_lipschitz e s t hs ht
  exact hlip.continuousOn

theorem crossGood_intervalIntegrable_mShift
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) (z : Vertex) :
    IntervalIntegrable (fun t => mShift B ω z t) volume 0 (L ω) := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have hbd := Marked.speed_bounds hω hspeed z
  have hbd' : ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      (Marked.shiftConst z)⁻¹ ≤ mShift B ω z t ∧ mShift B ω z t ≤ Marked.shiftConst z :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hbd
  have hm : Measurable (fun t => mShift B ω z t) := hsec (Marked.measurable_mShift hd z)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hω.length_pos.le]
  exact Marked.integrableOn_of_bounds hm hbd'

theorem crossGood_continuousOn_rParam
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) (z : Vertex) :
    ContinuousOn (fun t => rParam L B ω z t) (Icc 0 (L ω)) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (crossGood_intervalIntegrable_mShift hd hω z) (a := 0) (by simp [hω.length_pos.le])
  rw [uIcc_of_le hω.length_pos.le] at h
  exact h

theorem crossGood_ae_hasDerivAt_rParam
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) (z : Vertex) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      HasDerivAt (fun r => rParam L B ω z r) (mShift B ω z t) t := by
  have hI := crossGood_intervalIntegrable_mShift hd hω z
  have h := hI.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h] with t ht htm
  exact ht (by rw [uIcc_of_le hω.length_pos.le]; exact ⟨htm.1.le, htm.2.le⟩) 0
    (by rw [uIcc_of_le hω.length_pos.le]; exact ⟨le_rfl, hω.length_pos.le⟩)

theorem crossGood_ae_speedSum
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hω : VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (L ω)),
      ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (B ω r) e) t| = 1 := by
  have hsec : ∀ {f : Config × ℝ → ℝ}, Measurable f → Measurable (fun t => f (ω, t)) :=
    fun hf => hf.comp measurable_prodMk_left
  have hspeed : ∀ e, Measurable (Marked.speedE (B ω) e) := fun e =>
    continuous_abs.measurable.comp (hsec (Marked.measurable_deriv_edge hd e))
  have h := Marked.ae_speedSum_eq_one hω hspeed
  have h' := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self h
  filter_upwards [h'] with t ht
  have := Marked.tsum_toReal_nonneg (fun e => edgeCoeff e * Marked.speedE (B ω) e t)
    fun e => mul_nonneg (edgeCoeff_pos e).le (Marked.speedE_nonneg _ e t)
  rw [ht, ENNReal.toReal_one] at this
  exact this

end Pointwise

section Good

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- `{(ω, t) | ω ∈ Ω ∧ t ∈ 𝒟(ω)}` is measurable. -/
theorem crossGood_measurableSet (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    MeasurableSet {q : Config × ℝ | q.1 ∈ Ω ∧ q.2 ∈ D.goodTimes q.1} := by
  have hfam := hD.family
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hE : ∀ e : EdgeIndex, ∃ M : Set (Config × ℝ), MeasurableSet M ∧
      ∀ a ∈ Ω, ∀ t ∈ Ioo 0 (D.L a), ((a, t) ∈ M ↔
        HasDerivAt (fun r => edgeValue (D.b a r) e) (deriv (fun r => edgeValue (D.b a r) e) t) t) := by
    intro e
    refine crossDeriv_exists_measurableSet hΩ.measurableSet hL
      (F := fun p => edgeValue (D.b p.1 p.2) e)
      (ℓ := fun p => deriv (fun r => edgeValue (D.b p.1 r) e) p.2)
      (hfam.coordinate_measurable e.1 (edgeHead e)) (Marked.measurable_deriv_edge hd e) ?_
    intro a ha
    exact ⟨(hΩ.path a ha).length_pos.le, crossGood_continuousOn_edge (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ) (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) (hΩ.path a ha) e⟩
  have hR : ∀ z : Vertex, ∃ M : Set (Config × ℝ), MeasurableSet M ∧
      ∀ a ∈ Ω, ∀ t ∈ Ioo 0 (D.L a), ((a, t) ∈ M ↔
        HasDerivAt (fun r => rParam D.L D.b a z r) (mShift D.b a z t) t) := by
    intro z
    refine crossDeriv_exists_measurableSet hΩ.measurableSet hL
      (F := fun p => rParam D.L D.b p.1 z p.2) (ℓ := fun p => mShift D.b p.1 z p.2)
      (Marked.measurable_rParam hd D.L z) (Marked.measurable_mShift hd z) ?_
    intro a ha
    exact ⟨(hΩ.path a ha).length_pos.le, crossGood_continuousOn_rParam (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ) (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd (hΩ.path a ha) z⟩
  choose M hMm hMiff using hE
  choose M' hM'm hM'iff using hR
  have hsum : MeasurableSet {q : Config × ℝ | mShift D.b q.1 0 q.2 = 1} :=
    measurableSet_eq_fun (Marked.measurable_mShift hd 0) measurable_const
  have hwin : MeasurableSet {q : Config × ℝ | 0 < q.2 ∧ q.2 < D.L q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hL.comp measurable_fst))
  have hW : {q : Config × ℝ | q.1 ∈ Ω ∧ q.2 ∈ D.goodTimes q.1} =
      (Prod.fst ⁻¹' Ω ∩ {q : Config × ℝ | 0 < q.2 ∧ q.2 < D.L q.1} ∩ (⋂ e, M e) ∩
        {q : Config × ℝ | mShift D.b q.1 0 q.2 = 1}) ∩ ⋂ z, M' z := by
    ext ⟨a, t⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, VarData.goodTimes, mem_Ioo]
    constructor
    · rintro ⟨ha, ht, hdiff, hs, hz⟩
      refine ⟨⟨⟨⟨ha, ht⟩, fun e => ?_⟩, ?_⟩, fun z => ?_⟩
      · exact (hMiff e a ha t ht).2 (hdiff e).hasDerivAt
      · rw [crossGood_mShift_zero]; exact hs
      · exact (hM'iff z a ha t ht).2 (hz z)
    · rintro ⟨⟨⟨⟨ha, ht⟩, hMe⟩, hs⟩, hMz⟩
      refine ⟨ha, ht, fun e => ?_, ?_, fun z => ?_⟩
      · exact ((hMiff e a ha t ht).1 (hMe e)).differentiableAt
      · rw [crossGood_mShift_zero] at hs; exact hs
      · exact (hM'iff z a ha t ht).1 (hMz z)
  rw [hW]
  exact (((hΩ.measurableSet.preimage measurable_fst).inter hwin).inter
    (MeasurableSet.iInter hMm)).inter hsum |>.inter (MeasurableSet.iInter hM'm)

/-- For every `ω ∈ Ω`, Lebesgue-almost every `t ∈ (0, 𝔏(ω))` is a good time. -/
theorem crossGood_ae_goodTimes (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ω : Config} (hω : ω ∈ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω)), t ∈ D.goodTimes ω := by
  have hd := hD.family.deriv_measurable
  have hp := hΩ.path ω hω
  have h1 := Cur.ae_differentiableAt_coordinate (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ) (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hp
  have h2 := crossGood_ae_speedSum (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ) (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd hp
  have h3 : ∀ᵐ t ∂volume.restrict (Ioo 0 (D.L ω)), ∀ z : Vertex,
      HasDerivAt (fun r => rParam D.L D.b ω z r) (mShift D.b ω z t) t :=
    ae_all_iff.2 fun z => crossGood_ae_hasDerivAt_rParam (L := D.L) (B := D.b) (τ := D.τ) (σ := D.σ) (Ba := fun ω => D.b ω 0) (Bb := fun ω => D.b ω (D.L ω)) hd hp z
  filter_upwards [h1, h2, h3, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3 ht4
  exact ⟨ht4, fun e => ht1 e.1 (edgeHead e), ht2, ht3⟩

/-- The level measure is carried by `{ω ∉ Ω} ∪ {t ∈ 𝒟(ω)}`. -/
theorem crossGood_ae_levelMeasure [IsProbabilityMeasure P] (hD : IsVarParam P Ga Gb D)
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    ∀ᵐ p ∂levelMeasure P D.L, p.1 ∈ Ω → p.2.1 ∈ D.goodTimes p.1 := by
  refine Cur.ae_levelMeasure_of_fibre hD.family.length_measurable
    (Q := fun ω t => ω ∈ Ω → t ∈ D.goodTimes ω) ?_ (Eventually.of_forall fun ω => ?_)
  · have : {q : Config × ℝ | q.1 ∈ Ω → q.2 ∈ D.goodTimes q.1} =
        {q : Config × ℝ | q.1 ∈ Ω ∧ q.2 ∈ D.goodTimes q.1} ∪ (Prod.fst ⁻¹' Ω)ᶜ := by
      ext q
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [this]
    exact (crossGood_measurableSet hD hΩ).union (hΩ.measurableSet.preimage measurable_fst).compl
  · by_cases hω : ω ∈ Ω
    · filter_upwards [crossGood_ae_goodTimes hD hΩ hω] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hω

end Good

end AhlbergHoffman.A2.PartE
