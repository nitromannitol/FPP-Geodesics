/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.HEdge
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.BothArms.JointBorelFormTest
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExceptionalEntryMeasurable
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasureNoCompulsoryEdgeEqZero

/-!
# Helpers: conditioning on the first configuration

Deterministic and measure-theoretic parts of the Fubini step over the list (8.5) (Part I, Section 11). For a fixed
form `-φ s` the compulsory-common-edge test fails on a null event of the second configuration; the bad set of pairs
`(ω⁺, ω⁻)` at the entry `r(ω⁺)` of the list of `ω⁺` is measurable, and by Tonelli its product measure is the integral
over `ω⁺` of the measures of its sections, which vanish.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.FubiniOverExceptionalListAux

/-- The negative of a supporting form of a norm is supporting. -/
theorem isSupporting_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (h : IsSupporting μ ρ) :
    IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hρp, hq⟩ := h
  refine ⟨-p, by rwa [map_neg_eq_map], by simpa using hρp, fun q hqμ => ?_⟩
  have := hq (-q) (by rwa [map_neg_eq_map])
  simpa using this

/-- Every finite set of sites misses some edge of the grid. -/
theorem exists_edge_avoiding (Q : Finset (ℤ × ℤ)) :
    ∃ e : Edge, ∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ)) := by
  obtain ⟨N, hN⟩ := (Q.image Prod.fst).bddAbove
  refine ⟨hEdge (N + 1, 0), fun y hy hmem => ?_⟩
  have hyN : y.1 ≤ N := hN (Finset.mem_image_of_mem _ hy)
  have hmem' : y = (N + 1, 0) ∨ y = (N + 1, 0) + (1, 0) := by
    simpa [hEdge] using hmem
  rcases hmem' with rfl | rfl <;> simp at hyN

/-- For a fixed form `s ∈ [lo, hi]`, the compulsory-common-edge test holds almost surely in the second configuration. -/
theorem ae_compulsoryEdgeTest (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s)) {s : ℝ} (hs : s ∈ Icc lo hi) :
    ∀ᵐ ω ∂P, ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact (contactArc μ (-φ s)), ∀ b ∈ X, (∃ w : grid.Walk b z, IsGeodesic ω w) ∧
        ∀ w : grid.Walk b z, IsGeodesic ω w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges := by
  rw [ae_all_iff]
  intro X
  rw [ae_all_iff]
  intro Q
  rcases X.eq_empty_or_nonempty with rfl | hX
  · obtain ⟨e, he⟩ := exists_edge_avoiding Q
    exact Filter.Eventually.of_forall fun ω => ⟨e, he, Filter.Eventually.of_forall fun z b hb => by simp at hb⟩
  · have h0 := measure_noCompulsoryEdge_eq_zero P hP μ hμ (-φ s) (isSupporting_neg (hφs s hs)) Q X hX
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [Set.mem_ofPred_eq, not_exists, not_and] at hω ⊢
    exact hω

/-- **Conditioning on the first configuration.** Let `T ⊆ Config × ℝ` be jointly measurable and let `e` be a measurable
`EReal`-valued function of the first configuration. If for every `s ∈ [lo, hi]` almost every second configuration `ω`
has `(ω, s) ∈ T`, then almost surely in a pair of independent configurations, whenever `e ω⁺` equals a coefficient
`r ∈ [lo, hi]` the pair `(ω⁻, r)` lies in `T`. -/
theorem ae_prod_mem_of_entry_eq (P : Measure Config) [IsProbabilityMeasure P] {T : Set (Config × ℝ)}
    (hT : MeasurableSet T) (lo hi : ℝ) (hTae : ∀ s ∈ Icc lo hi, ∀ᵐ ω ∂P, (ω, s) ∈ T)
    (e : Config → EReal) (he : Measurable e) :
    ∀ᵐ p ∂(P.prod P), ∀ r : ℝ, r ∈ Icc lo hi → e p.1 = (r : EReal) → (p.2, r) ∈ T := by
  let r : Config → ℝ := fun ω => (e ω).toReal
  have hr : Measurable r := he.ereal_toReal
  let G : Set (Config × Config) := {p | e p.1 = ((r p.1 : ℝ) : EReal) ∧ r p.1 ∈ Icc lo hi → (p.2, r p.1) ∈ T}
  have hG : MeasurableSet G := by
    have h1 : Measurable fun p : Config × Config => e p.1 = ((r p.1 : ℝ) : EReal) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun (he.comp measurable_fst)
        (hr.comp measurable_fst).coe_real_ereal)
    have h2 : Measurable fun p : Config × Config => r p.1 ∈ Icc lo hi :=
      measurableSet_setOfPred.mp ((measurableSet_Icc).preimage (hr.comp measurable_fst))
    have h3 : Measurable fun p : Config × Config => (p.2, r p.1) ∈ T :=
      measurableSet_setOfPred.mp (hT.preimage (measurable_snd.prodMk (hr.comp measurable_fst)))
    exact measurableSet_setOfPred.mpr ((h1.and h2).imp h3)
  have hae : ∀ᵐ p ∂(P.prod P), p ∈ G := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hG]
    refine Filter.Eventually.of_forall fun ω₁ => ?_
    by_cases h : e ω₁ = ((r ω₁ : ℝ) : EReal) ∧ r ω₁ ∈ Icc lo hi
    · filter_upwards [hTae _ h.2] with ω₂ hω₂ using fun _ => hω₂
    · exact Filter.Eventually.of_forall fun ω₂ hh => absurd hh h
  filter_upwards [hae] with p hp s hs hes
  have hsr : r p.1 = s := by simp [r, hes]
  have := hp ⟨by rw [hsr]; exact hes, by rw [hsr]; exact hs⟩
  rwa [hsr] at this

end AhlbergHoffman.Ordinary.FubiniOverExceptionalListAux
