/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartA.CompareAuxMain
public import AhlbergHoffman.A2.PartA.FamilyArrowsAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Main

/-!
# Comparison and cyclic order of canonical families

The comparison lemma, with uniqueness of canonical families and the order of canonical families.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

/-- **Comparison of graphs with the same slope**: under A2, two stationary coalescing
geodesic arrow graphs on a common stationary extension (a joining) with the same deterministic slope `r`
agree almost surely at all roots. -/
theorem ae_arrowPath_eq_of_slope_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config}
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : R418.IsStationaryExtension P Q τ π) {dA dH : Ω → ℤ × ℤ → ℤ × ℤ}
    (hdA : ∀ x, Measurable fun w => dA w x) (hdH : ∀ x, Measurable fun w => dH w x)
    (hcovA : ∀ᵐ w ∂Q, ∀ z x, dA (τ z w) x = dA w (x + z))
    (hcovH : ∀ᵐ w ∂Q, ∀ z x, dH (τ z w) x = dH w (x + z))
    (hgeoA : ∀ᵐ w ∂Q, ∀ x, arrowPath (dA w) x ∈ rays (π w) x)
    (hgeoH : ∀ᵐ w ∂Q, ∀ x, arrowPath (dH w) x ∈ rays (π w) x)
    (hcoalA : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (dA w) x) (arrowPath (dA w) y))
    (hcoalH : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (dH w) x) (arrowPath (dH w) y))
    (r : Plane →L[ℝ] ℝ) (hrA : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (arrowPath (dA w) 0) r)
    (hrH : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (arrowPath (dH w) 0) r) :
    ∀ᵐ w ∂Q, ∀ x, arrowPath (dA w) x = arrowPath (dH w) x := by
  obtain ⟨A, hA, hAeq⟩ := exists_coalescing_arrowPath_modification hE hdA hcovA hgeoA hcoalA
  obtain ⟨H, hH, hHeq⟩ := exists_coalescing_arrowPath_modification hE hdH hcovH hgeoH hcoalH
  have hAr : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (A w 0) r := by
    filter_upwards [hAeq, hrA] with w he hlin
    simpa only [he] using hlin
  have hHr : ∀ᵐ w ∂Q, BusemannLinearTo (π w) (H w 0) r := by
    filter_upwards [hHeq, hrH] with w he hlin
    simpa only [he] using hlin
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) := hE.ae_factor (ae_isMetricConfig P hP)
  obtain ⟨μ, hμ, _, hrot⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hsupp : IsSupporting μ r := isSupporting_of_family_slope hE hmetric μ hμ hA hAr
  obtain ⟨n, hn, hcone⟩ := exists_axialDiagonal_pos_on_contactArc μ (fun u => (hrot u).1) hsupp
  have hAf := ae_forward_of_pos_on_contactArc hE hmetric μ hμ hA hAr n hcone
  have hHf := ae_forward_of_pos_on_contactArc hE hmetric μ hμ hH hHr n hcone
  have heq : ∀ᵐ w ∂Q, ∀ x, A w x = H w x :=
    ae_eq_of_common_slope_of_normal_forward hE hmetric hA hH hAr hHr n hn (by
      filter_upwards [hAf, hHf] with w h₁ h₂ x
      exact ⟨h₁ x, h₂ x⟩)
  filter_upwards [heq, hAeq, hHeq] with w he h₁ h₂ x
  simpa only [h₁, h₂] using he x

/-- **Uniqueness of canonical families**: under A2, two canonical families with the same
slope agree almost surely at every root. -/
theorem ae_eq_of_isCanonicalFamily (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r)
    (hH : IsCanonicalFamily P H r) : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x := by
  let dG : Config → ℤ × ℤ → ℤ × ℤ := fun ω x => G ω x 1 - x
  let dH : Config → ℤ × ℤ → ℤ × ℤ := fun ω x => H ω x 1 - x
  have hE : R418.IsStationaryExtension P P R418.envAct id :=
    AhlbergHoffman.A2.isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  obtain ⟨_, hG_rays, _, hG_coal⟩ := hG.1
  obtain ⟨_, hH_rays, _, hH_coal⟩ := hH.1
  have hdG : ∀ x, Measurable (fun ω => dG ω x) := by
    intro x
    exact measurable_firstArrowField P hG.1 x
  have hdH : ∀ x, Measurable (fun ω => dH ω x) := by
    intro x
    exact measurable_firstArrowField P hH.1 x
  have hcovG : ∀ᵐ ω ∂P, ∀ z x, dG (R418.envAct z ω) x = dG ω (x + z) :=
    ae_firstArrowField_covariant P hG.1
  have hcovH : ∀ᵐ ω ∂P, ∀ z x, dH (R418.envAct z ω) x = dH ω (x + z) :=
    ae_firstArrowField_covariant P hH.1
  have hpathG : ∀ᵐ ω ∂P, ∀ x, arrowPath (dG ω) x = G ω x :=
    ae_arrowPath_eq_of_isCoalescingFamily P hP hG.1
  have hpathH : ∀ᵐ ω ∂P, ∀ x, arrowPath (dH ω) x = H ω x :=
    ae_arrowPath_eq_of_isCoalescingFamily P hP hH.1
  have hgeoG : ∀ᵐ ω ∂P, ∀ x, arrowPath (dG ω) x ∈ rays (id ω) x := by
    filter_upwards [hpathG, hG_rays] with ω hpath hrays
    intro x
    change arrowPath (fun y => G ω y 1 - y) x ∈ rays ω x
    rw [hpath x]
    exact hrays x
  have hgeoH : ∀ᵐ ω ∂P, ∀ x, arrowPath (dH ω) x ∈ rays (id ω) x := by
    filter_upwards [hpathH, hH_rays] with ω hpath hrays
    intro x
    change arrowPath (fun y => H ω y 1 - y) x ∈ rays ω x
    rw [hpath x]
    exact hrays x
  have hcoalG' : ∀ᵐ ω ∂P, ∀ x y, Coalesce (arrowPath (dG ω) x) (arrowPath (dG ω) y) := by
    filter_upwards [hpathG, hG_coal] with ω hpath hcoal
    intro x y
    change Coalesce (arrowPath (fun z => G ω z 1 - z) x)
      (arrowPath (fun z => G ω z 1 - z) y)
    rw [hpath x, hpath y]
    exact hcoal x y
  have hcoalH' : ∀ᵐ ω ∂P, ∀ x y, Coalesce (arrowPath (dH ω) x) (arrowPath (dH ω) y) := by
    filter_upwards [hpathH, hH_coal] with ω hpath hcoal
    intro x y
    change Coalesce (arrowPath (fun z => H ω z 1 - z) x)
      (arrowPath (fun z => H ω z 1 - z) y)
    rw [hpath x, hpath y]
    exact hcoal x y
  have hrG : ∀ᵐ ω ∂P, BusemannLinearTo (id ω) (arrowPath (dG ω) 0) r := by
    filter_upwards [hG.2, hpathG] with ω hlin hpath
    change BusemannLinearTo ω (arrowPath (fun y => G ω y 1 - y) 0) r
    rw [hpath 0]
    exact hlin
  have hrH : ∀ᵐ ω ∂P, BusemannLinearTo (id ω) (arrowPath (dH ω) 0) r := by
    filter_upwards [hH.2, hpathH] with ω hlin hpath
    change BusemannLinearTo ω (arrowPath (fun y => H ω y 1 - y) 0) r
    rw [hpath 0]
    exact hlin
  have hcompare := ae_arrowPath_eq_of_slope_eq hP hE hdG hdH hcovG hcovH hgeoG hgeoH
    hcoalG' hcoalH' r hrG hrH
  filter_upwards [hcompare, hpathG, hpathH] with ω heq hGpath hHpath
  intro x
  calc
    G ω x = arrowPath (dG ω) x := (hGpath x).symm
    _ = arrowPath (dH ω) x := heq x
    _ = H ω x := hHpath x

/-- **Order of ends and order of slopes**: under A2, for three
canonical families, almost surely at every root their ends are in counterclockwise order exactly when
their slopes are. -/
theorem ae_endsCCW_iff_slopeCCW (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ}
    (h₁ : IsCanonicalFamily P G₁ r₁) (h₂ : IsCanonicalFamily P G₂ r₂)
    (h₃ : IsCanonicalFamily P G₃ r₃) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃ := by
  classical
  by_cases h₁₂ : r₁ = r₂
  · subst r₂
    filter_upwards [ae_eq_of_isCanonicalFamily P hP h₁ h₂] with ω he x
    exact iff_of_false (fun h => (endsCCW_pairwise_ne h).1 (he x))
      (fun h => (slopeCCW_pairwise_ne h).1 rfl)
  by_cases h₂₃ : r₂ = r₃
  · subst r₃
    filter_upwards [ae_eq_of_isCanonicalFamily P hP h₂ h₃] with ω he x
    exact iff_of_false (fun h => (endsCCW_pairwise_ne h).2.1 (he x))
      (fun h => (slopeCCW_pairwise_ne h).2.1 rfl)
  by_cases h₁₃ : r₁ = r₃
  · subst r₃
    filter_upwards [ae_eq_of_isCanonicalFamily P hP h₁ h₃] with ω he x
    exact iff_of_false (fun h => (endsCCW_pairwise_ne h).2.2 (he x))
      (fun h => (slopeCCW_pairwise_ne h).2.2 rfl)
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  rcases slopeCCW_or_slopeCCW_of_supporting
    (isSupporting_of_isCanonicalFamily P hP μ hμ h₁)
    (isSupporting_of_isCanonicalFamily P hP μ hμ h₂)
    (isSupporting_of_isCanonicalFamily P hP μ hμ h₃) h₁₂ h₂₃ h₁₃ with ho | ho
  · filter_upwards [ae_endsCCW_of_slopeCCW P hP h₁ h₂ h₃ ho] with ω hω x
    exact iff_of_true (hω x) ho
  · filter_upwards [ae_endsCCW_of_slopeCCW P hP h₁ h₃ h₂ ho] with ω hω x
    exact iff_of_false (fun h => h.not_swap (hω x)) (fun h => h.not_swap ho)

end AhlbergHoffman.A2.PartA
