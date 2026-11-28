/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.ArmFieldsEqualAuxContact
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ArmFieldsPathwise
public import AhlbergHoffman.Ordinary.Obligations.BothArms.IndependentCompletions
public import AhlbergHoffman.Ordinary.Obligations.BothArms.FubiniOverExceptionalList
public import AhlbergHoffman.Ordinary.Obligations.BothArms.CountableArcCover
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoBranchingVertex
public import AhlbergHoffman.Ordinary.Obligations.Contact.Confinement
public import AhlbergHoffman.Ordinary.Obligations.Contact.ConfinementLower
public import AhlbergHoffman.Ordinary.Obligations.Contact.CalibratedRay
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExceptionalCoefficientList
public import AhlbergHoffman.Ordinary.Obligations.Inputs.SimpleMinimizers
public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopes
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Completion
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann

/-!
# Lines of the same positive slope have the same forward arm field: the Fubini assembly

Source: Part I, Section 11 (two independent full-plane environments; Fubini gives
a measurable full set of physical samples for which almost every pair of fillings passes these tests; one such pair
suffices there for the pathwise conclusions).

On the triple space `Config × Config × Config` with the law `P ⊗ P ⊗ P` of `(ω, ξ⁺, ξ⁻)`, put `ω⁺` the upper
completion of `ω` by `ξ⁺` and `ω⁻` the lower completion of `ω` by `ξ⁻`. By the coupling `(ω⁺, ω⁻)` has law `P ⊗ P`,
and `ω⁺`, `ω⁻`, `ω` each have law `P`; hence the almost sure events of the earlier sections (for `ω`, `ω⁺`, `ω⁻`
separately) and the full-measure event of the exceptional-list test (for the pair) all hold at almost every triple.
For almost every `ω` some triple through it satisfies all of them, and the pathwise implication applies.

* `ae_of_ae_triple`: an almost sure statement about the first coordinate of a triple is almost sure under `P`.
* `ae_busemann_eq`: the statement of `ae_busemann_eq_of_forward_slope_pos`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ArmFieldsEqualAux

/-- An almost sure statement about the first coordinate of a triple of independent samples is almost sure under the
law of one sample: if it holds for almost every `(ω, ξ⁺, ξ⁻)`, then (Fubini) for almost every `ω` it holds. -/
theorem ae_of_ae_triple (P : Measure Config) [IsProbabilityMeasure P] {p : Config → Prop}
    (h : ∀ᵐ t ∂(P.prod (P.prod P)), p t.1) : ∀ᵐ ω ∂P, p ω := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  obtain ⟨ξ, hξ⟩ := hω.exists
  exact hξ

/-- **The Fubini assembly** (Part I, Section 11). This is the statement of
`ae_busemann_eq_of_forward_slope_pos`: under A1, almost surely any two injective bigeodesics whose forward arms are
Busemann-linear to the same supporting form with positive second coefficient have the same forward Busemann
function. -/
theorem ae_busemann_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → 0 < f (!₂[0, 1]) →
        BusemannLinearTo ω (fun j : ℕ => p j) f → BusemannLinearTo ω (fun j : ℕ => q j) f →
          ∀ B C : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p j) B → IsBusemann ω (fun j : ℕ => q j) C →
            B = C := by
  have hbl : BroaderLaw P := hP.broaderLaw
  have hdiff := Main.differentiableAt_of_broaderLaw P hbl μ hμ
  obtain ⟨F, hF, hiid, -⟩ := id hP
  have : IsProbabilityMeasure F := hF
  have hsym := shapeNorm_swap_and_reflect P F hiid μ hμ
  obtain ⟨ι, hι, lo, hi, φ, U, -, hφc, hφs, hUU, hord, hcover⟩ :=
    exists_countable_supportingFamily_cover μ (fun x => (hsym x).1) (fun x => (hsym x).2) hdiff
  have := hι
  -- the triple space and the laws of the three environments
  have hmc : Measurable (fun t : Config × Config × Config =>
      (upperCompletion t.1 t.2.1, lowerCompletion t.1 t.2.2)) :=
    (measurable_upperCompletion.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_lowerCompletion.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hpair : (P.prod (P.prod P)).map (fun t : Config × Config × Config =>
      (upperCompletion t.1 t.2.1, lowerCompletion t.1 t.2.2)) = P.prod P := map_completions_eq_prod P F hiid
  have hphys : (P.prod (P.prod P)).map (fun t : Config × Config × Config => t.1) = P := by
    rw [Measure.map_fst_prod]
    simp
  have hmu : (P.prod (P.prod P)).map (fun t : Config × Config × Config => upperCompletion t.1 t.2.1) = P := by
    have h := Measure.map_map (μ := P.prod (P.prod P)) measurable_fst hmc
    rw [hpair, Measure.map_fst_prod] at h
    simpa [Function.comp_def] using h.symm
  have hml : (P.prod (P.prod P)).map (fun t : Config × Config × Config => lowerCompletion t.1 t.2.2) = P := by
    have h := Measure.map_map (μ := P.prod (P.prod P)) measurable_snd hmc
    rw [hpair, Measure.map_snd_prod] at h
    simpa [Function.comp_def] using h.symm
  -- transport of almost sure events to the triple space
  have hfst : ∀ {p : Config → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ t ∂(P.prod (P.prod P)), p t.1 :=
    fun {p} h => ae_of_ae_map (f := fun t : Config × Config × Config => t.1) measurable_fst.aemeasurable
      (by rwa [hphys])
  have hup : ∀ {p : Config → Prop}, (∀ᵐ ω ∂P, p ω) →
      ∀ᵐ t ∂(P.prod (P.prod P)), p (upperCompletion t.1 t.2.1) :=
    fun {p} h => ae_of_ae_map (f := fun t : Config × Config × Config => upperCompletion t.1 t.2.1)
      (measurable_fst.comp hmc).aemeasurable (by rwa [hmu])
  have hlow : ∀ {p : Config → Prop}, (∀ᵐ ω ∂P, p ω) →
      ∀ᵐ t ∂(P.prod (P.prod P)), p (lowerCompletion t.1 t.2.2) :=
    fun {p} h => ae_of_ae_map (f := fun t : Config × Config × Config => lowerCompletion t.1 t.2.2)
      (measurable_snd.comp hmc).aemeasurable (by rwa [hml])
  have hpr : ∀ {p : Config × Config → Prop}, (∀ᵐ x ∂(P.prod P), p x) →
      ∀ᵐ t ∂(P.prod (P.prod P)), p (upperCompletion t.1 t.2.1, lowerCompletion t.1 t.2.2) :=
    fun {p} h => ae_of_ae_map hmc.aemeasurable (by rwa [hpair])
  -- the exceptional-list test of the pair, along the countable index
  have hfub := fun i => ae_prod_compulsoryEdgeTest_of_entry_eq P hP μ hμ (lo i) (hi i) (φ i) (hφc i)
    (fun s hs => (hφs i s hs).1) (coeffSet (lo i) (hi i)) (coeffSet_countable _ _)
  refine ae_of_ae_triple P ?_
  filter_upwards [hfst (ae_exists_isPath_isGeodesic P hbl μ hμ), hfst (ae_confinement P hbl μ hμ),
    hfst (ae_confinement_lower P hbl μ hμ), hfst (ae_exists_calibratedRay P hbl μ hμ),
    hfst (ae_busemannLinearTo_of_injective_ray P hbl μ hμ), hfst (ae_eq_comp_add_of_tail_eq P hP),
    hup (ae_exists_isPath_isGeodesic P hbl μ hμ), hup (ae_confinement P hbl μ hμ),
    hup (ae_exists_entry_eq_of_pos_width P hbl μ hμ),
    hlow (ae_exists_isPath_isGeodesic P hbl μ hμ), hlow (ae_confinement_lower P hbl μ hμ),
    hlow (ae_forall_pos_and_existsUnique_isGeodesic P hP), hpr (ae_all_iff.2 hfub)] with t hs hconf hconfl hcalib
    hlinear hnb hsp hconfp hlistp hsm hconfm hgeo hfam
  intro p q hp hbp hq hbq f hf hf2 hlp hlq B C hB hC
  obtain ⟨i, hi1, hi2, hfeq⟩ := hcover f hf hf2
  obtain ⟨hUc, hU1, hUd⟩ := hUU i
  have hr : f (!₂[1, 0]) ∈ Ioo (lo i) (hi i) := ⟨hi1, hi2⟩
  rw [hfeq] at hlp hlq
  -- confinement for the arc, for the reflected arc, and the calibrated rays
  have hUl : IsCompact {u : Plane | -u ∈ U i} := hUc.neg
  have hUl1 : ∀ u ∈ {u : Plane | -u ∈ U i}, ‖u‖ = 1 ∧ u 1 < 0 := fun u hu => by
    obtain ⟨h1, h2⟩ := hU1 (-u) hu
    refine ⟨by simpa using h1, ?_⟩
    simpa using h2
  have hUld := contactArc_subset_neg μ hUd
  refine busemann_eq_of_forward_slope t.1 (upperCompletion t.1 t.2.1) (lowerCompletion t.1 t.2.2) μ (lo i) (hi i)
    (φ i) (U i) (hφc i) (hφs i) hUc hU1 (coeffSet (lo i) (hi i)) (coeffSet_subset _ _) (coeffSet_countable _ _)
    (coeffSet_dense _ _) (fun e he => upperCompletion_apply_of _ _ he) (fun e he => lowerCompletion_apply_of _ _ he)
    hs hsp hsm ?_ ?_ ?_ ?_ ?_ (hlistp (U i) hUc hU1 hUd (φ i) (Icc (lo i) (hi i)) (coeffSet (lo i) (hi i))
      (coeffSet_countable _ _) (coeffSet_subset _ _) (hφs i) (hord i)) (hfam i) hgeo.1 hgeo.2 hlinear
    (fun q hq ρ ρ' hρ hρ' => add_eq_zero_of_isBigeodesic t.1 q hq ρ ρ' hρ hρ') hnb p q hp hbp hq hbq
    (f (!₂[1, 0])) hr hlp hlq B C hB hC
  · intro ε hε
    exact (hconf (U i) hUc hU1 hUd 1 ε hε).mono fun R hR a ha => hR a (by rwa [one_mul])
  · intro ε hε
    exact (hconfp (U i) hUc hU1 hUd 1 ε hε).mono fun R hR a ha => hR a (by rwa [one_mul])
  · intro ε hε
    exact (hconfl _ hUl hUl1 hUld 1 ε hε).mono fun R hR a ha => hR a (by rwa [one_mul])
  · intro ε hε
    exact (hconfm _ hUl hUl1 hUld 1 ε hε).mono fun R hR a ha => hR a (by rwa [one_mul])
  · intro s hs Pl hPl x
    obtain ⟨g, -, hginj, hgdir, -, -, hg8⟩ := hcalib (contactArc μ (φ i s)) (φ i s)
      (isCompact_contactArc μ _) (fun u hu => ⟨hu.1, hasFDerivAt_of_mem_contactArc μ hdiff (hφs i s hs).1 hu⟩)
      Pl hPl x
    exact ⟨g, hginj, hgdir, hg8⟩

end AhlbergHoffman.Ordinary.ArmFieldsEqualAux
