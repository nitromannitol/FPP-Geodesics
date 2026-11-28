/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingE0
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Probability

/-!
# Measurable selected rays and eventual defect cutoffs

Helpers for the resampling count for large windows. Extend selected coordinates to the
whole configuration space, keeping their identities on the selector domain.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

theorem exists_selected_ray_cocycle (hF604 : Stmt.F604) (hF605 : Stmt.F605)
    (hF213 : Stmt.F213) (hF214 : Stmt.F214) (hF222 : Stmt.F222)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) (w : Vertex) (p : List Vertex) :
    ∃ E : Set Config, MeasurableSet E ∧ P E = 1 ∧
      ∃ (r : Config → Slope) (g : Config → Ray) (B : Config → Vertex → ℝ),
        Measurable g ∧ Measurable B ∧
        ∀ ω ∈ E, ∀ ρ, IsRhoStar C J ω w p ρ → ρ ∈ slopeSet P ∩ J.int μ →
          r ω = ρ ∧ g ω = O.Gp ρ ω 0 ∧ B ω = O.Bm ρ ω 0 := by
  classical
  have hI := measurableSet_slope_domain hF213 hF214 P hP hμ hQ hJ
  obtain ⟨E, hE, hPE, D, hD, _, hdom, r, hr, hmr⟩ :=
    exists_measurable_selection_on_domain hF604 hF605 P hP hμ hQ hC hJ hO w p
  obtain ⟨M, hM, hPM, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨r', hmr', hrr⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend hmr
    (fun _ => inferInstance)
  have hrr' (ω : Config) (hω : ω ∈ D) : r' ω = r ω := congrFun hrr ⟨ω, hω⟩
  let K := D ∩ M ∩ r' ⁻¹' (slopeSet P ∩ J.int μ)
  have hK : MeasurableSet K := (hD.inter hM).inter (hI.preimage hmr')
  let pair : K → M × ↥(slopeSet P ∩ J.int μ) := fun ω =>
    (⟨ω.val, ω.property.1.2⟩, ⟨r' ω, ω.property.2⟩)
  have hpair : Measurable pair := measurable_subtype_coe.subtype_mk.prodMk
    ((hmr'.comp measurable_subtype_coe).subtype_mk)
  obtain ⟨g, hg, hgEq⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend
    ((hjoint 0 0).1.comp hpair) (fun _ => inferInstance)
  have hb : Measurable (fun ω : K => O.Bm (r' ω) ω 0) :=
    measurable_pi_iff.mpr fun y => (hjoint 0 y).2.2.2.1.comp hpair
  obtain ⟨B, hB, hBEq⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend hb
    (fun _ => inferInstance)
  have hfull : P (E ∩ M) = 1 := (mem_ae_iff_prob_eq_one (hE.inter hM)).1 (by
    filter_upwards [(mem_ae_iff_prob_eq_one hE).2 hPE, ae_iff.2 hPM] with ω he hm
    exact ⟨he, hm⟩)
  refine ⟨E ∩ M, hE.inter hM, hfull, r', g, B, hg, hB, ?_⟩
  intro ω hω ρ hρ hρI
  have hd := (hdom ω).2 ⟨hω.1, ρ, hρ⟩
  have heq : r' ω = ρ := (hrr' ω hd).trans (rhoStar_unique (hr ω hd) hρ)
  have hk : ω ∈ K := ⟨⟨hd, hω.2⟩, by simpa only [mem_preimage, heq] using hρI⟩
  have hgeq : g ω = O.Gp (r' ω) ω 0 := congrFun hgEq ⟨ω, hk⟩
  have hbeq : B ω = O.Bm (r' ω) ω 0 := congrFun hBEq ⟨ω, hk⟩
  exact ⟨heq, by simpa only [heq] using hgeq, by simpa only [heq] using hbeq⟩

/-- If a monotone defect has supremum above `b`, all sufficiently remote
vertices have defect above `b`. The cutoff events increase to the whole space. -/
theorem exists_defect_cutoff (P : Measure Config) [IsProbabilityMeasure P]
    {A : Set Config} (hA : MeasurableSet A) {g : Config → Ray} (hg : Measurable g)
    {B : Config → Vertex → ℝ} (hB : Measurable B) (b : ℝ)
    (hmono : ∀ ω ∈ A, Monotone (fun k => (passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k)))
    (hlarge : ∀ ω ∈ A, ∃ k, b < (passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k)) :
    ∃ Cut : ℕ → Set Config, (∀ n, MeasurableSet (Cut n)) ∧
      Tendsto (fun n => P (Cut n)) atTop (𝓝 1) ∧
      ∀ n ω, ω ∈ A ∩ Cut n → ∀ k,
        (n : ℤ) < max |(g ω k).1| |(g ω k).2| → b < (passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k) := by
  let Cut : ℕ → Set Config := fun n => {ω | ω ∈ A → ∀ k,
    (n : ℤ) < max |(g ω k).1| |(g ω k).2| → b < (passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k)}
  have hcoord k := (measurable_pi_apply k).comp hg
  have hT : Measurable (fun v : Config × Vertex => (passageTime v.1 0 v.2 : ℝ)) :=
    measurable_from_prod_countable_left fun y => Shape.measurable_passageTime_real 0 y
  have hBV : Measurable (fun v : Config × Vertex => B v.1 v.2) :=
    measurable_from_prod_countable_left fun y => (measurable_pi_apply y).comp hB
  have hCut (n : ℕ) : MeasurableSet (Cut n) := by
    apply PartB.Transfer.measurableSet_imp hA
    apply PartB.Transfer.measurableSet_all
    intro k
    apply PartB.Transfer.measurableSet_imp
      (measurableSet_lt measurable_const ((measurable_of_countable
        (fun v : Vertex => max |v.1| |v.2|)).comp (hcoord k)))
    exact measurableSet_lt measurable_const ((hT.comp (measurable_id.prodMk (hcoord k))).sub
      (hBV.comp (measurable_id.prodMk (hcoord k))))
  have hmon : Monotone Cut := by
    intro n m hnm ω hω ha k hk
    exact hω ha k (lt_of_le_of_lt (by exact_mod_cast hnm) hk)
  have hcover : (⋃ n, Cut n) = univ := by
    apply eq_univ_of_forall
    intro ω
    by_cases ha : ω ∈ A
    · obtain ⟨k, hk⟩ := hlarge ω ha
      let n : ℕ := (Finset.range k).sup fun i => (max |(g ω i).1| |(g ω i).2|).toNat
      refine mem_iUnion.mpr ⟨n, fun _ i hi => ?_⟩
      by_cases hik : k ≤ i
      · exact hk.trans_le (hmono ω ha hik)
      · have hik' : i ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have hh : (max |(g ω i).1| |(g ω i).2|).toNat ≤ n := Finset.le_sup (f := fun i => (max |(g ω i).1| |(g ω i).2|).toNat) hik'
        have hh' : max |(g ω i).1| |(g ω i).2| ≤ (n : ℤ) :=
          by omega
        exact (not_lt_of_ge hh' hi).elim
    · exact mem_iUnion.mpr ⟨0, fun hh => (ha hh).elim⟩
  refine ⟨Cut, hCut, ?_, fun n ω hω => hω.2 hω.1⟩
  have hh := tendsto_measure_iUnion_atTop (μ := P) hmon
  simpa only [Function.comp_def, hcover, measure_univ] using hh

end AnchoredExcessRedrawAux
end AhlbergHoffman.A2.PartF
