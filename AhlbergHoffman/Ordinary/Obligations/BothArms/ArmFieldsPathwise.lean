/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import Mathlib.Data.EReal.Basic
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WidthTransfer
public import AhlbergHoffman.Ordinary.Obligations.BothArms.RayTendsToContact
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LowerTailsCoalesce
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ArmFieldsPathwiseAuxGeometry

/-!
# Lines of the same positive slope have the same forward arm field: the pathwise implication

Source: Part I, Section 11 (suppose two physical lines of the same positive slope f = f_r have different positive arm fields; the implication records r in ω⁺; both negative tails have directions approaching S_{-f}; they agree with the prescribed ray in ω⁻ and coalesce by §9; §10 makes the two lines coincide, contrary to their different fields).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Lines of the same positive slope have the same forward arm field: the pathwise implication** (Part I, Section 11).
Let `ω` be a configuration and `ω⁺`, `ω⁻` its upper and lower completions (here: configurations agreeing with `ω` on
the edges wholly in `{y₂ ≥ 0}`, resp. `{y₂ ≤ -1}`). Suppose that, for an arc `(lo, hi, φ, U)` of supporting forms with a
countable dense set `D` of coefficients, `ω`, `ω⁺`, `ω⁻` have simple geodesics and the confinement; `ω` has calibrated
rays, linear rays, opposite arm slopes and no branching; `ω⁺` has the list (8.5) of exceptional coefficients; and `ω⁻`
has positive weights, unique finite geodesics and the compulsory-common-edge test at the contact of `-φ r` for every
coefficient `r` recorded by the list. Then any two injective bigeodesics of `ω` whose forward arms are Busemann-linear
to the same form `φ r`, `r ∈ (lo, hi)`, have the same forward Busemann function. -/
theorem busemann_eq_of_forward_slope (ω ωp ωm : Config) (μ : PlaneNorm) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (U : Set Plane) (_hφ : ContinuousOn φ (Icc lo hi))
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
      contactArc μ (φ s) ⊆ U)
    (_hU : IsCompact U) (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (D : Set ℝ) (_hDI : D ⊆ Icc lo hi) (_hDc : D.Countable)
    (hDd : ∀ r ∈ Ioo lo hi, ∀ η : ℝ, 0 < η → ∃ s ∈ D, r - η < s ∧ s < r)
    (hagp : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), 0 ≤ v.2) → ωp e = ω e)
    (hagm : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ωm e = ω e)
    (hs : (∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p)) (hsp : (∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ωp p)) (hsm : (∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ωm p))
    (hc : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hcp : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ωp p → ∀ w ∈ p.support, w.2 ≤ a.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hcl : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact {u : Plane | -u ∈ U},
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, a.2 ≤ w.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hcm : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact {u : Plane | -u ∈ U},
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ωm p → ∀ w ∈ p.support, a.2 ≤ w.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hcal : ∀ s ∈ Icc lo hi, ∀ Pl : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω (contactArc μ (φ s)) Pl → ∀ x : ℤ × ℤ,
      ∃ g : ℕ → ℤ × ℤ, Function.Injective g ∧ dir g ⊆ contactArc μ (φ s) ∧
        ∀ (K' : Set Plane) (Ql : ℤ × ℤ → ℤ × ℤ → ℝ), IsContactLimit ω K' Ql → ∀ (o : ℤ × ℤ) (i : ℕ),
          Pl o x - Ql o x ≤ Pl o (g i) - Ql o (g i))
    (hlist : ∀ r ∈ Icc lo hi, (∀ η : ℝ, 0 < η → ∃ s ∈ D, r - η < s ∧ s < r) →
      (∃ x y : ℤ × ℤ,
        Filter.limsup (fun z : ℤ × ℤ => (passageTime ωp x z : ℝ) - passageTime ωp y z)
            (toContact (contactArc μ (φ r))) ≠
          Filter.liminf (fun z : ℤ × ℤ => (passageTime ωp x z : ℝ) - passageTime ωp y z)
            (toContact (contactArc μ (φ r)))) →
      ∃ a b : ℤ × ℤ, a.2 = b.2 ∧ a.1 < b.1 ∧ ∃ v : ℚ,
        (⨆ s ∈ D, if Filter.limsup (fun z : ℤ × ℤ => (passageTime ωp a z : ℝ) - passageTime ωp b z)
        (toContact (contactArc μ (φ s))) < ((v : ℚ) : ℝ) then (s : EReal) else ⊥) = (r : EReal))
    (hfam : ∀ (a b : ℤ × ℤ) (v : ℚ) (r : ℝ), r ∈ Icc lo hi →
      (⨆ s ∈ D, if Filter.limsup (fun z : ℤ × ℤ => (passageTime ωp a z : ℝ) - passageTime ωp b z)
        (toContact (contactArc μ (φ s))) < ((v : ℚ) : ℝ) then (s : EReal) else ⊥) = (r : EReal) →
        ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact (contactArc μ (-φ r)), ∀ b ∈ X, (∃ w : grid.Walk b z, IsGeodesic ωm w) ∧
        ∀ w : grid.Walk b z, IsGeodesic ωm w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges)
    (hpos : ∀ e : Edge, 0 < ωm e) (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ωm p)
    (hlin : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
      ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    (hslope : ∀ q : ℤ → ℤ × ℤ, IsBigeodesic ω q → ∀ ρ ρ' : Plane →L[ℝ] ℝ,
      BusemannLinearTo ω (fun j : ℕ => q j) ρ → BusemannLinearTo ω (fun j : ℕ => q (-(j : ℤ))) ρ' → ρ + ρ' = 0)
    (hnb : ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
      IsBigeodesic ω q → ∀ a b : ℤ, (∀ i : ℕ, p (a + i) = q (b + i)) → ∀ i : ℤ, p i = q (i - a + b)) :
    ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q → IsBigeodesic ω q →
      ∀ r ∈ Ioo lo hi, BusemannLinearTo ω (fun j : ℕ => p j) (φ r) → BusemannLinearTo ω (fun j : ℕ => q j) (φ r) →
        ∀ B C : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p j) B → IsBusemann ω (fun j : ℕ => q j) C →
          B = C := by
  intro p q hpi hp hqi hq r hr hBp hBq B C hB hC
  by_contra hne
  have hr' : r ∈ Icc lo hi := Ioo_subset_Icc_self hr
  obtain ⟨hsupp, -, -, hKU⟩ := hφs r hr'
  -- step 1: the forward arms are rays of slope `φ r`, so their Busemann functions are ordinary limits at `K`
  obtain ⟨ρp, -, hρp, hdp⟩ := hlin (p 0) _ (ArmFieldsPathwiseAux.forward_mem_rays hp)
    (ArmFieldsPathwiseAux.injective_forward hpi)
  obtain ⟨ρq, -, hρq, hdq⟩ := hlin (q 0) _ (ArmFieldsPathwiseAux.forward_mem_rays hq)
    (ArmFieldsPathwiseAux.injective_forward hqi)
  rw [ArmFieldsPathwiseAux.linearTo_unique hρp hBp] at hdp
  rw [ArmFieldsPathwiseAux.linearTo_unique hρq hBq] at hdq
  have hBc := (tendsto_toContact_of_dir_subset ω μ (φ r) _ (ArmFieldsPathwiseAux.injective_forward hpi) hdp).2 B hB
  have hCc := (tendsto_toContact_of_dir_subset ω μ (φ r) _ (ArmFieldsPathwiseAux.injective_forward hqi) hdq).2 C hC
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ × ℤ, B x y ≠ C x y := by
    by_contra h
    exact hne (funext fun x => funext fun y => by_contra fun hxy => h ⟨x, y, hxy⟩)
  -- step 2: positive width transfers to the upper completion
  have hK1 : ∀ u ∈ contactArc μ (φ r), ‖u‖ = 1 ∧ 0 < u 1 := fun u hu => hU1 u (hKU hu)
  obtain ⟨x', y', hne'⟩ := exists_limsup_ne_liminf_of_contactLimit_ne ω ωp U hagp hs hsp hc hcp
    (contactArc μ (φ r)) (ArmFieldsPathwiseAux.isCompact_contactArc μ (φ r)) hKU hK1 (hcal r hr') B C hBc hCc x y hxy
  -- step 3: so `r` is recorded in the list of `ωp`, and the lower completion has the common-edge test at `-φ r`
  obtain ⟨a, b, -, -, v, hv⟩ := hlist r hr' (hDd r hr) ⟨x', y', hne'⟩
  have hcomp := hfam a b v r hr' hv
  -- step 4: the reversed arms are rays of slope `-φ r`, tending to the contact of `-φ r`
  obtain ⟨ρp', -, hρp', hdp'⟩ := hlin (p 0) _ (ArmFieldsPathwiseAux.backward_mem_rays hp)
    (ArmFieldsPathwiseAux.injective_backward hpi)
  obtain ⟨ρq', -, hρq', hdq'⟩ := hlin (q 0) _ (ArmFieldsPathwiseAux.backward_mem_rays hq)
    (ArmFieldsPathwiseAux.injective_backward hqi)
  rw [eq_neg_of_add_eq_zero_right (hslope p hp (φ r) ρp' hBp hρp')] at hdp'
  rw [eq_neg_of_add_eq_zero_right (hslope q hq (φ r) ρq' hBq hρq')] at hdq'
  have htp := (tendsto_toContact_of_dir_subset ω μ (-φ r) _ (ArmFieldsPathwiseAux.injective_backward hpi) hdp').1
  have htq := (tendsto_toContact_of_dir_subset ω μ (-φ r) _ (ArmFieldsPathwiseAux.injective_backward hqi) hdq').1
  have hK'U : contactArc μ (-φ r) ⊆ {u : Plane | -u ∈ U} := fun u hu =>
    hKU (ArmFieldsPathwiseAux.neg_mem_contactArc_of_mem_neg hu)
  have hK'ne : (contactArc μ (-φ r)).Nonempty := by
    obtain ⟨u, hu⟩ := ArmFieldsPathwiseAux.contactArc_nonempty hsupp
    exact ⟨-u, ArmFieldsPathwiseAux.neg_mem_contactArc_neg hu⟩
  have hK'1 : ∀ u ∈ contactArc μ (-φ r), ‖u‖ = 1 ∧ u 1 < 0 := by
    intro u hu
    have h1 := hU1 (-u) (hK'U hu)
    have h2 : 0 < -u 1 := by simpa using h1.2
    exact ⟨by simpa using h1.1, by linarith⟩
  have hcomp' : ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact (contactArc μ (-φ r)), ∀ c ∈ X, ∀ w : grid.Walk c z, IsGeodesic ωm w →
        (e : Sym2 (ℤ × ℤ)) ∈ w.edges := fun X Q => by
    obtain ⟨e, he, hev⟩ := hcomp X Q
    exact ⟨e, he, hev.mono fun z hz c hc' => (hz c hc').2⟩
  -- the two reversed arms coalesce in `ωm`: a common ordered tail
  obtain ⟨N₁, N₂, m, n, hmn⟩ := exists_common_tail_of_tendsto_toContact ω ωm {u : Plane | -u ∈ U}
    (contactArc μ (-φ r)) (ArmFieldsPathwiseAux.isCompact_contactArc μ (-φ r)) hK'U hK'ne hK'1 hagm hs hsm hcl hcm
    hpos huniq hcomp' (fun j : ℕ => p (-(j : ℤ))) (fun j : ℕ => q (-(j : ℤ)))
    (ArmFieldsPathwiseAux.isRay_backward hp) (ArmFieldsPathwiseAux.isRay_backward hq) htp htq
  -- step 5: no branching makes the lines coincide up to an index shift
  have hrev := hnb (fun j : ℤ => p (-j)) (fun j : ℤ => q (-j)) (ArmFieldsPathwiseAux.injective_neg hpi)
    (R418.Sector.isBigeodesic_neg hp) (ArmFieldsPathwiseAux.injective_neg hqi) (R418.Sector.isBigeodesic_neg hq)
    ((N₁ + m : ℕ) : ℤ) ((N₂ + n : ℕ) : ℤ) fun i => by
      have h := hmn i
      push_cast at h ⊢
      exact h
  have hshift := ArmFieldsPathwiseAux.shift_of_reversed (p := p) (q := q) ((N₁ + m : ℕ) : ℤ) ((N₂ + n : ℕ) : ℤ) hrev
  -- step 6: so the forward Busemann functions agree, a contradiction
  exact hne (ArmFieldsPathwiseAux.busemann_eq_of_shift _ hshift hB hC)

end AhlbergHoffman.Ordinary
