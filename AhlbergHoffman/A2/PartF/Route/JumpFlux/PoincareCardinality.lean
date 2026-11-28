/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.Infra.Analytic

/-!
# Measurable cardinality events

Express cardinality at least k by k distinct witnesses
in the jointly measurable relation. Measurable projection gives a
null-measurable event; removing a measurable null set makes it Borel.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF
namespace JumpFluxAux

theorem natCast_le_encard_iff_injective {α : Type*} (s : Set α) (k : ℕ) :
    (k : ℕ∞) ≤ s.encard ↔ ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ s := by
  classical
  constructor
  · intro h
    obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq h
    have hfin := finite_of_encard_eq_coe ht
    let := hfin.fintype
    have hcard : Fintype.card t = k := by
      exact_mod_cast ((coe_fintypeCard (s := t)).trans ht : (Fintype.card t : ℕ∞) = k)
    let e : Fin k ≃ t := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => hts (e i).property⟩
  · rintro ⟨f, hf, hfs⟩
    have hr := hf.encard_range
    have hle := encard_le_encard (range_subset_iff.mpr hfs)
    simpa only [hr, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hle

/-- A null-measurable event is measurable after restriction to a measurable full set. -/
theorem exists_full_measurable_inter {α : Type*} [MeasurableSpace α]
    (P : Measure α) {s : Set α} (hs : NullMeasurableSet s P) :
    ∃ Ω : Set α, MeasurableSet Ω ∧ (∀ᵐ ω ∂P, ω ∈ Ω) ∧ MeasurableSet (Ω ∩ s) := by
  obtain ⟨t, hts, htm, ht⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨u, hsu, hum, hu⟩ := hs.exists_measurable_superset_ae_eq
  refine ⟨(u \ t)ᶜ, (hum.diff htm).compl, ?_, ?_⟩
  · filter_upwards [ht, hu] with ω htω huω
    simp only [mem_compl_iff, Set.mem_sdiff]
    exact fun h => h.2 (htω.mpr (huω.mp h.1))
  · have heq : (u \ t)ᶜ ∩ s = t := by
      ext ω
      constructor
      · intro h
        by_contra hnot
        exact h.1 ⟨hsu h.2, hnot⟩
      · intro h
        exact ⟨fun hn => hn.2 h, hts h⟩
    rw [heq]
    exact htm

end JumpFluxAux

open OneSidedLimitsAux JumpFluxAux in
theorem Route.F533 (hF222 : Stmt.F222) : Stmt.F533 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO x y n k a b _ _ _
  classical
  obtain ⟨E, hE, hEnull, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  let S := slopeSet P ∩ J.int μ
  have hS : MeasurableSet S :=
    (PartA.isCompact_slopeSet P hP).isClosed.measurableSet.inter (measurableSet_chart_int μ J)
  let : StandardBorelSpace E := hE.standardBorel
  let : StandardBorelSpace S := hS.standardBorel
  let A : Config → Set Slope := fun ω =>
    {ρ | ρ ∈ S ∧ (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
      1 / ((n : ℝ) + 1) < |O.Bp ρ ω x y - O.Bm ρ ω x y|}
  let D : Set (E × (Fin k → S)) := {p | Function.Injective p.2 ∧ ∀ i,
    (a : ℝ) < Chart.r (p.2 i).val ∧ Chart.r (p.2 i).val < b ∧
      1 / ((n : ℝ) + 1) < |O.Bp (p.2 i).val p.1.val x y - O.Bm (p.2 i).val p.1.val x y|}
  have hcoord (i : Fin k) : Measurable (fun p : E × (Fin k → S) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hr (i : Fin k) : Measurable (fun p : E × (Fin k → S) => Chart.r (p.2 i).val) :=
    continuous_r.measurable.comp (measurable_subtype_coe.comp (hcoord i))
  have hD : MeasurableSet D := by
    have hinj : MeasurableSet {p : E × (Fin k → S) | Function.Injective p.2} := by
      simp only [Function.Injective]
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases h : i = j
      · simp only [h, implies_true, Set.ofPred_true]
        exact MeasurableSet.univ
      · simpa only [h, imp_false, Set.compl_ofPred] using (measurableSet_eq_fun (hcoord i) (hcoord j)).compl
    refine hinj.inter ?_
    change MeasurableSet {p : E × (Fin k → S) | ∀ i,
      (a : ℝ) < Chart.r (p.2 i).val ∧ Chart.r (p.2 i).val < b ∧
        1 / ((n : ℝ) + 1) < |O.Bp (p.2 i).val p.1.val x y - O.Bm (p.2 i).val p.1.val x y|}
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hf := (hjoint x y).2.2.1.comp (measurable_fst.prodMk (hcoord i))
    have hg := (hjoint x y).2.2.2.1.comp (measurable_fst.prodMk (hcoord i))
    exact (measurableSet_lt measurable_const (hr i)).inter
      ((measurableSet_lt (hr i) measurable_const).inter
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf.sub hg))))
  have himage : (fun p : E × (Fin k → S) => p.1.val) '' D =
      {ω | ω ∈ E ∧ (k : ℕ∞) ≤ (A ω).encard} := by
    ext ω
    constructor
    · rintro ⟨⟨ω', f⟩, ⟨hf, h⟩, rfl⟩
      refine ⟨ω'.property, (natCast_le_encard_iff_injective _ _).mpr ?_⟩
      refine ⟨fun i => (f i).val, ?_, fun i => ⟨(f i).property, h i⟩⟩
      exact fun i j hij => hf (Subtype.ext hij)
    · rintro ⟨hω, h⟩
      obtain ⟨f, hf, hfs⟩ := (natCast_le_encard_iff_injective _ _).mp h
      let g : Fin k → S := fun i => ⟨f i, (hfs i).1⟩
      refine ⟨(⟨ω, hω⟩, g), ⟨?_, ?_⟩, rfl⟩
      · exact fun i j hij => hf (congrArg Subtype.val hij)
      · exact fun i => (hfs i).2
  have hnull : NullMeasurableSet {ω | ω ∈ E ∧ (k : ℕ∞) ≤ (A ω).encard} P := by
    rw [← himage]
    exact nullMeasurableSet_image_of_measurable
      (measurable_subtype_coe.comp measurable_fst) hD P
  obtain ⟨Ω, hΩ, hΩae, hΩs⟩ := exists_full_measurable_inter P hnull
  refine ⟨Ω ∩ E, hΩ.inter hE, ?_, ?_⟩
  · exact hΩae.and (ae_iff.mpr hEnull)
  · convert hΩs using 1
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, A, S, and_assoc]

end AhlbergHoffman.A2.PartF
