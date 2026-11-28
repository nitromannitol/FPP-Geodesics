/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0AcCounts
public import AhlbergHoffman.Infra.Analytic.NullMeasurable
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Finiteness, positivity and absolute continuity of the Palm measure

Count each heavy slope through one of the four incident heavy edges, integrate,
and use the defining counting identity of the Palm measure.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem palm_count_le_edges {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H₀ : ℝ}
    (ω : Config) :
    (∑' _ : ↥(heavyBigeoSlopes μ J t₀ ω 0),
      (heavyEventA μ C J t₀ H₀ 0).indicator (fun _ => (1 : ℝ≥0∞)) ω) ≤
      ∑' e : {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)}, heavyEdgeCount μ C J t₀ H₀ e ω := by
  classical
  by_cases ha : ω ∈ heavyEventA μ C J t₀ H₀ 0
  · let I := {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)}
    let : Finite I := finite_origin_edges
    let : Fintype I := Fintype.ofFinite I
    let E : I → Set Slope := fun e =>
      if ω ∈ heavyConeEvent C J t₀ H₀ e then slopesThroughEdge μ J ω e else ∅
    have hsub : heavyBigeoSlopes μ J t₀ ω 0 ⊆ ⋃ e : I, E e := by
      intro ρ hρ
      obtain ⟨hr, e, he, ht, q, hq, hl, hu⟩ := hρ
      apply mem_iUnion.mpr
      refine ⟨⟨e, he⟩, ?_⟩
      have hcone : ω ∈ heavyConeEvent C J t₀ H₀ e := ⟨ht, ha.1⟩
      simp only [E, ite_eq_left hcone]
      exact ⟨hr, q, hq.2.1, hq.2.2.1, hu, hl⟩
    have hh := (encard_mono hsub).trans (encard_iUnion_le_of_fintype E)
    have hc : ((heavyBigeoSlopes μ J t₀ ω 0).encard : ℝ≥0∞) ≤
        ∑ e : I, ((E e).encard : ℝ≥0∞) := by
      have hcast := ENat.toENNReal_mono hh
      change ENat.toENNRealRingHom _ ≤ ENat.toENNRealRingHom _ at hcast
      simpa only [map_sum, ENat.toENNRealRingHom_apply] using hcast
    simp only [indicator_of_mem ha, ENNReal.tsum_set_one]
    rw [tsum_fintype]
    exact hc.trans_eq (Finset.sum_congr rfl fun e _ => by
      by_cases he : ω ∈ heavyConeEvent C J t₀ H₀ e
      · simp only [E, ite_eq_left he, heavyEdgeCount, indicator_of_mem he]
      · simp only [E, ite_eq_right he, encard_empty, ENat.toENNReal_zero,
          heavyEdgeCount, indicator_of_notMem he])
  · simp only [indicator_of_notMem ha, tsum_zero]
    exact bot_le

end PalmSystemAux

theorem Route.F506 (hF503 : Stmt.F503) (hF303 : Stmt.F303) (hF338 : Stmt.F338)
    (hF339 : Stmt.F339) : Stmt.F506 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ hA Q₀ hQ₀
  let S := palmSpace μ C J t₀ (H₀ : ℝ)
  let A := heavyEventA μ C J t₀ (H₀ : ℝ) 0
  obtain ⟨Ω, hΩ, hΩae, hSm⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  let S' : Set (Config × Slope) := {z | z.1 ∈ Ω ∧ z ∈ S}
  have hS'm : MeasurableSet S' := hSm
  let I := {e : Edge // (0 : Vertex) ∈ (e : Sym2 Vertex)}
  let : Finite I := PalmSystemAux.finite_origin_edges
  let : Fintype I := Fintype.ofFinite I
  have hHr : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀
  have hcount (e : I) : AEMeasurable (heavyEdgeCount μ C J t₀ (H₀ : ℝ) e) P :=
    PalmSystemAux.aemeasurable_heavyEdgeCount hF303 hF338 P hP hμ hQ hC hJ hc hHr e.property
  have hsum : (∑' e : I, ∫⁻ ω, heavyEdgeCount μ C J t₀ (H₀ : ℝ) e ω ∂P) < ⊤ := by
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro e _
    exact (hF339 P hP hμ hQ hC hJ hc hHr e.property).trans_lt ENNReal.ofReal_lt_top
  have hpalm (F : Set (Config × Slope)) (hF : MeasurableSet F) :
      Q₀ F = ∫⁻ ω, ∑' ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0),
        F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope)) * A.indicator (fun _ => 1) ω ∂P :=
    hQ₀ F hF
  have hnull : Q₀ S'ᶜ = 0 := by
    rw [hpalm _ hS'm.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hΩae] with ω hω
    apply ENNReal.tsum_eq_zero.mpr
    intro ρ
    by_cases ha : ω ∈ A
    · have hs : (ω, (ρ : Slope)) ∈ S' := ⟨hω, ρ.property.1, ha, ρ.property⟩
      simp only [indicator_of_notMem (notMem_compl_iff.mpr hs), zero_mul]
    · simp only [indicator_of_notMem ha, mul_zero]
  have hsupp : Q₀ Sᶜ = 0 := measure_mono_null (compl_subset_compl.mpr (fun _ h => h.2)) hnull
  have htotal : Q₀ S = Q₀ univ := by
    apply le_antisymm (measure_mono (subset_univ _))
    calc
      Q₀ univ ≤ Q₀ S + Q₀ Sᶜ := by simpa only [union_compl_self] using measure_union_le S Sᶜ
      _ = Q₀ S := by rw [hsupp, add_zero]
  have hupper : Q₀ S ≤ ∑' e : I, ∫⁻ ω, heavyEdgeCount μ C J t₀ (H₀ : ℝ) e ω ∂P := by
    rw [htotal, hpalm _ MeasurableSet.univ]
    simp only [indicator_univ, one_mul]
    calc
      _ ≤ ∫⁻ ω, ∑' e : I, heavyEdgeCount μ C J t₀ (H₀ : ℝ) e ω ∂P :=
        lintegral_mono (PalmSystemAux.palm_count_le_edges (μ := μ) (C := C) (J := J))
      _ = _ := lintegral_tsum hcount
  have hfinite : IsFiniteMeasure Q₀ := ⟨by rw [← htotal]; exact hupper.trans_lt hsum⟩
  have hAnull : NullMeasurableSet A P := by
    apply (nullMeasurableSet_image_fst hS'm P).congr
    filter_upwards [hΩae] with ω hω
    apply propext
    constructor
    · rintro ⟨z, hz, heq⟩
      exact heq ▸ hz.2.2.1
    · intro ha
      obtain ⟨ρ, hρ⟩ := ha.2
      exact ⟨(ω, ρ), ⟨hω, hρ.1, ha, hρ⟩, rfl⟩
  have hlower : P A ≤ Q₀ S := by
    rw [htotal, hpalm _ MeasurableSet.univ]
    simp only [indicator_univ, one_mul]
    have hi : (∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P) = P A := by
      simpa only [one_mul] using lintegral_indicator_const₀ hAnull (1 : ℝ≥0∞)
    rw [← hi]
    apply lintegral_mono
    intro ω
    by_cases ha : ω ∈ A
    · obtain ⟨ρ, hρ⟩ := ha.2
      simpa only [indicator_of_mem ha] using
        (ENNReal.le_tsum (f := fun _ : ↥(heavyBigeoSlopes μ J t₀ ω 0) => (1 : ℝ≥0∞)) ⟨ρ, hρ⟩)
    · simp only [indicator_of_notMem ha, tsum_zero, le_refl]
  have hac : Measure.map Prod.fst Q₀ ≪ P := by
    apply Measure.AbsolutelyContinuous.mk
    intro N hN hPN
    rw [Measure.map_apply measurable_fst hN, hpalm _ (hN.preimage measurable_fst)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [show ∀ᵐ ω ∂P, ω ∉ N from (measure_eq_zero_iff_ae_notMem.mp hPN)] with ω hω
    apply ENNReal.tsum_eq_zero.mpr
    intro ρ
    have hn : (ω, (ρ : Slope)) ∉ Prod.fst ⁻¹' N := hω
    simp only [indicator_of_notMem hn, zero_mul]
  exact ⟨hfinite, hsupp, hlower, hA.trans_le hlower, hupper, hsum, hac⟩

end AhlbergHoffman.A2.PartF
