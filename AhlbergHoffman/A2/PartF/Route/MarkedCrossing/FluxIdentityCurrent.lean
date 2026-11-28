/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionExists

/-!
# Integration against the marked current

Helpers for the marked flux identity. Prove completed-set and Fubini formulas
from the current specification, and obtain measurable kernel evaluations from
the Borel slope enumeration and jointly measurable profiles.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCrossingAux

/-- A measure specified on measurable sets has the same formula on completed sets. -/
theorem measure_lintegral_nullMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {M : Measure β} {κ : α → Measure β}
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => κ ω A) P)
    (hspec : ∀ A, MeasurableSet A → M A = ∫⁻ ω, κ ω A ∂P)
    {A : Set β} (hA : NullMeasurableSet A M) : M A = ∫⁻ ω, κ ω A ∂P := by
  obtain ⟨B, hBA, hB, hBeq⟩ := hA.exists_measurable_subset_ae_eq
  have hn : M (A \ B) = 0 := by
    exact (ae_eq_set.mp hBeq).2
  let N := toMeasurable M (A \ B)
  have hN : M N = 0 := by
    change M (toMeasurable M (A \ B)) = 0
    rw [measure_toMeasurable, hn]
  have hκN : ∀ᵐ ω ∂P, κ ω N = 0 := by
    apply (lintegral_eq_zero_iff' ?_).mp
    · rw [← hspec N (measurableSet_toMeasurable _ _), hN]
    · exact hm N (measurableSet_toMeasurable _ _)
  have he : ∀ᵐ ω ∂P, κ ω A = κ ω B := by
    filter_upwards [hκN] with ω hω
    apply le_antisymm
    · calc κ ω A ≤ κ ω (B ∪ N) := measure_mono fun x hx => by
             by_cases hb : x ∈ B
             · exact Or.inl hb
             · exact Or.inr (subset_toMeasurable M (A \ B) ⟨hx, hb⟩)
           _ ≤ κ ω B + κ ω N := measure_union_le _ _
           _ = κ ω B := by rw [hω, add_zero]
    · exact measure_mono hBA
  rw [← measure_congr hBeq, hspec B hB, lintegral_congr_ae he]

/-- The measurable-set specification determines all nonnegative integrals. -/
theorem lintegral_measure_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {M : Measure β} {κ : α → Measure β}
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => κ ω A) P)
    (hspec : ∀ A, MeasurableSet A → M A = ∫⁻ ω, κ ω A ∂P)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂M) = ∫⁻ ω, ∫⁻ x, f x ∂κ ω ∂P ∧
      AEMeasurable (fun ω => ∫⁻ x, f x ∂κ ω) P := by
  refine Measurable.ennreal_induction (motive := fun f =>
    (∫⁻ x, f x ∂M) = ∫⁻ ω, ∫⁻ x, f x ∂κ ω ∂P ∧
      AEMeasurable (fun ω => ∫⁻ x, f x ∂κ ω) P) ?_ ?_ ?_ hf
  · intro c A hA
    simp only [lintegral_indicator hA, setLIntegral_const]
    exact ⟨by rw [hspec A hA, lintegral_const_mul'' _ (hm A hA)],
      (hm A hA).const_mul c⟩
  · intro f g hfg hfm hgm ihf ihg
    simp only [Pi.add_apply, lintegral_add_left hfm]
    exact ⟨by rw [lintegral_add_left' ihf.2, ihf.1, ihg.1], ihf.2.add ihg.2⟩
  · intro f hfm hmono ih
    simp only [lintegral_iSup hfm hmono]
    have hmi : Monotone (fun n ω => ∫⁻ x, f n x ∂κ ω) :=
      fun i j hij ω => lintegral_mono (fun x => hmono hij x)
    exact ⟨by rw [lintegral_iSup' (fun n => (ih n).2) (ae_of_all _ fun ω i j hij => hmi hij ω)]; simp only [(ih _).1],
      AEMeasurable.iSup (fun n => (ih n).2)⟩

/-- Fubini for an integrable real observable under the current specification. -/
theorem integral_measure_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {M : Measure β} {κ : α → Measure β}
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => κ ω A) P)
    (hspec : ∀ A, MeasurableSet A → M A = ∫⁻ ω, κ ω A ∂P)
    {f : β → ℝ} (hf : Measurable f) (hi : Integrable f M) :
    (∫ x, f x ∂M) = ∫ ω, ∫ x, f x ∂κ ω ∂P ∧
      Integrable (fun ω => ∫ x, f x ∂κ ω) P := by
  have hnorm := lintegral_measure_lintegral hm hspec hf.enorm
  have hκ : ∀ᵐ ω ∂P, Integrable f (κ ω) := by
    have hfinite : (∫⁻ ω, ∫⁻ x, ‖f x‖ₑ ∂κ ω ∂P) ≠ ⊤ := by
      rw [← hnorm.1]
      exact hi.2.ne
    filter_upwards [ae_lt_top' hnorm.2 hfinite] with ω hω
    exact ⟨hf.aestronglyMeasurable, hω⟩
  have hp := lintegral_measure_lintegral hm hspec hf.ennreal_ofReal
  have hn := lintegral_measure_lintegral hm hspec
    (f := fun x => ENNReal.ofReal (-f x)) hf.neg.ennreal_ofReal
  have hpf : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂κ ω ∂P) < ⊤ := by
    rw [← hp.1]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2
  have hnf : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (-f x) ∂κ ω ∂P) < ⊤ := by
    rw [← hn.1]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.neg.2
  have hIp := integrable_toReal_of_lintegral_ne_top hp.2 hpf.ne
  have hIn := integrable_toReal_of_lintegral_ne_top hn.2 hnf.ne
  have he : (fun ω => ∫ x, f x ∂κ ω) =ᵐ[P]
      (fun ω => (∫⁻ x, ENNReal.ofReal (f x) ∂κ ω).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂κ ω).toReal) := by
    filter_upwards [hκ] with ω hω
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  refine ⟨?_, (hIp.sub hIn).congr he.symm⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_congr_ae he, integral_sub hIp hIn,
    integral_toReal hp.2 (ae_lt_top' hp.2 hpf.ne),
    integral_toReal hn.2 (ae_lt_top' hn.2 hnf.ne), ← hp.1, ← hn.1]

/-- Almost sure assertions for the current hold on almost every fibre. -/
theorem ae_fibre_of_measure_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {M : Measure β} {κ : α → Measure β}
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => κ ω A) P)
    (hspec : ∀ A, MeasurableSet A → M A = ∫⁻ ω, κ ω A ∂P)
    {p : β → Prop} (h : ∀ᵐ x ∂M, p x) : ∀ᵐ ω ∂P, ∀ᵐ x ∂κ ω, p x := by
  let N := toMeasurable M {x | ¬ p x}
  have hn : M N = 0 := by
    change M (toMeasurable M {x | ¬p x}) = 0
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hh : ∀ᵐ ω ∂P, κ ω N = 0 :=
    (lintegral_eq_zero_iff' (hm N (measurableSet_toMeasurable _ _))).mp
      ((hspec N (measurableSet_toMeasurable _ _)).symm.trans hn)
  filter_upwards [hh] with ω hω
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable M _) hω)

/-- An integrable real observable is integrable on almost every current fibre. -/
theorem ae_integrable_fibre_of_measure_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {M : Measure β} {κ : α → Measure β}
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => κ ω A) P)
    (hspec : ∀ A, MeasurableSet A → M A = ∫⁻ ω, κ ω A ∂P)
    {f : β → ℝ} (hi : Integrable f M) : ∀ᵐ ω ∂P, Integrable f (κ ω) := by
  have hf := hi.aemeasurable
  have he := hf.ae_eq_mk
  have hi' := hi.congr he
  have hnorm := lintegral_measure_lintegral hm hspec hf.measurable_mk.enorm
  have hfinite : (∫⁻ ω, ∫⁻ x, ‖hf.mk f x‖ₑ ∂κ ω ∂P) ≠ ⊤ := by
    rw [← hnorm.1]
    exact hi'.2.ne
  filter_upwards [ae_lt_top' hnorm.2 hfinite,
    ae_fibre_of_measure_lintegral hm hspec he] with ω hfin hω
  exact (show Integrable (hf.mk f) (κ ω) from
    ⟨hf.measurable_mk.aestronglyMeasurable, hfin⟩).congr (hω.mono fun x hx => hx.symm)

/-- Real Fubini also applies to completed observables. -/
theorem integral_measure_lintegral_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {M : Measure β} {κ : α → Measure β}
    (hm : ∀ A, MeasurableSet A → AEMeasurable (fun ω => κ ω A) P)
    (hspec : ∀ A, MeasurableSet A → M A = ∫⁻ ω, κ ω A ∂P)
    {f : β → ℝ} (hi : Integrable f M) :
    (∫ x, f x ∂M) = ∫ ω, ∫ x, f x ∂κ ω ∂P ∧
      Integrable (fun ω => ∫ x, f x ∂κ ω) P := by
  have hf := hi.aemeasurable
  have he := hf.ae_eq_mk
  have hκ := ae_fibre_of_measure_lintegral hm hspec he
  have hI := integral_measure_lintegral hm hspec hf.measurable_mk (hi.congr he)
  have heI : (fun ω => ∫ x, f x ∂κ ω) =ᵐ[P]
      (fun ω => ∫ x, hf.mk f x ∂κ ω) := by
    filter_upwards [hκ] with ω hω
    exact integral_congr_ae hω
  exact ⟨(integral_congr_ae he).trans (hI.1.trans (integral_congr_ae heI).symm),
    hI.2.congr heI.symm⟩

end MarkedCrossingAux

theorem MarkedCrossingAux.markedKernel_apply_aemeasurable (hF534 : Stmt.F534) (hF735 : Stmt.F735) (hF742 : Stmt.F742) :
    ∀ (P : Measure Config) [IsProbabilityMeasure P] (_ : AssumptionA2 P)
      {μ : PlaneNorm} (_ : IsShapeNorm P μ) {Q : Set Slope} (_ : IsSlopeNet (slopeSet P) Q)
      {C : Canon} (_ : IsCanon P C) {J : Chart} (_ : IsChart P μ Q J) {O : OneSided}
      (_ : IsOneSided P μ Q J C O) (Ms : ℝ) (Xb : Set (Config × Slope))
      (_ : MeasurableSet Xb) (D : MarkedVarData) (_ : IsMarkedVarParam P μ C J O Ms Xb D)
      (A : Set (MarkedState D)), MeasurableSet A →
      AEMeasurable (fun ω => markedKernel P μ J O Ms Xb D ω A) P := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO Ms Xb hXb D hD A hA
  classical
  obtain ⟨E, hmE, hzE, hW, _, hprof, _⟩ := hF742 P hP hμ hQ hC hJ hO Ms Xb hXb D hD
  obtain ⟨E₀, hm₀, hz₀, hgraph⟩ := hF735 P hP hμ hQ hC hJ hO Ms Xb hXb
  obtain ⟨Ω, dom, r, _, hΩ, hdom, hr, henum⟩ := hF534 P hP hμ hQ hC hJ hO
  let W := {q : Config × Slope × ℝ | q.1 ∈ E ∧ q.2.1 ∈ jumpSetIntPlus P μ J O Ms Xb q.1 ∧
    0 < q.2.2 ∧ q.2.2 < D.L q.1 q.2.1}
  have hext (x : Vertex) := (MeasurableEmbedding.subtype_coe hW).exists_measurable_extend
    (hprof x) (fun _ => (inferInstance : Nonempty ℝ))
  choose v hvm hveq using hext
  let f : Config × Slope × ℝ → Vertex → ℝ := fun q x => v x q
  have hf : ∀ x, Measurable (fun q => f q x) := hvm
  have hfeq (q : Config × Slope × ℝ) (hq : q ∈ W) (x : Vertex) :
      f q x = Profile (D.bAt q.2.1) q.1 q.2.2 x := congrFun (hveq x) ⟨q, hq⟩
  change ∃ B, MeasurableSet B ∧ MarkedState.coord ⁻¹' B = A at hA
  obtain ⟨B, hB, rfl⟩ := hA
  let j : Config × Slope → ℝ≥0∞ := fun q =>
    ∑ i : Fin 4, (volume.prod volume) (Prod.mk q ⁻¹' outgoingCoordinateSet W f B i)
  have hj : Measurable j := by
    apply Finset.measurable_sum
    intro i hi
    exact measurable_measure_prodMk_left (measurableSet_outgoingCoordinateSet hW hf hB i)
  let V : ℕ → Set Config := fun m => dom m ∩
    (fun ω => (ω, r m ω)) ⁻¹' {p : Config × Slope | p.1 ∈ E₀ ∧ p.2 ∈ jumpSetIntPlus P μ J O Ms Xb p.1}
  have hV m : MeasurableSet (V m) := (hdom m).inter
    (hgraph.preimage (measurable_id.prodMk (hr m)))
  have hmeas : Measurable (fun ω => ∑' m : ℕ, (V m).indicator (fun ω => j (ω, r m ω)) ω) :=
    Measurable.tsum fun m => (hj.comp (measurable_id.prodMk (hr m))).indicator (hV m)
  apply hmeas.aemeasurable.congr
  filter_upwards [mem_ae_iff.mpr hzE, mem_ae_iff.mpr hz₀, hΩ] with ω hω hω₀ hωΩ
  have hslice (ρ : Slope) (hρ : ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω) :
      ((currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ)).map (MarkedState.mk (D := D) ρ))
        (MarkedState.coord ⁻¹' B) = j (ω, ρ) := by
    apply marked_slice_coordinate_apply D ω ρ _ _ hB
    · intro t
      exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hω, hρ, h.1, h.2⟩⟩
    · intro t ht x
      exact hfeq (ω, ρ, t) ⟨hω, hρ, ht⟩ x
  have hk : markedKernel P μ J O Ms Xb D ω (MarkedState.coord ⁻¹' B) =
      ∑' ρ : jumpSetIntPlus P μ J O Ms Xb ω, j (ω, ρ) := by
    rw [markedKernel, Measure.sum_apply _ ((measurable_marked_coord D) hB)]
    exact tsum_congr fun ρ => hslice ρ ρ.2
  rw [hk, tsum_enumeration_subfamily (jumpSetIntPlus_subset_jumpSet P μ J O Ms Xb ω)
    (fun m => ω ∈ dom m) (fun m => r m ω)
    (fun a => by rw [(henum ω hωΩ).1]; rfl) (henum ω hωΩ).2 (fun ρ => j (ω, ρ))]
  apply tsum_congr
  intro m
  by_cases hm : ω ∈ dom m ∧ r m ω ∈ jumpSetIntPlus P μ J O Ms Xb ω
  · rw [indicator_of_mem (show m ∈ {n : ℕ | ω ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from hm), indicator_of_mem (show ω ∈ V m from ⟨hm.1, hω₀, hm.2⟩)]
  · rw [indicator_of_notMem (show m ∉ {n : ℕ | ω ∈ dom n ∧ r n ω ∈ jumpSetIntPlus P μ J O Ms Xb ω} from hm), indicator_of_notMem (show ω ∉ V m from fun h => hm ⟨h.1, h.2.2⟩)]

end AhlbergHoffman.A2.PartF
