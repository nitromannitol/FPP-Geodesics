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
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopes
public import AhlbergHoffman.Ordinary.Obligations.BothArms.GradientAlongLine
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoLineOfPositiveSlopeAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoLineOfPositiveSlopeAuxShift

/-!
# No line of positive slope: the pathwise argument

Source: Part I, Sections 12 and 13.

On a configuration satisfying the almost sure events (every injective ray is Busemann-linear, the confinement of
geodesics from every site, the induction step of Section 12 at every site, and no marked origin after translation),
no injective bigeodesic has a forward arm Busemann-linear to a supporting form with positive second coefficient:
the slopes of the two arms are `f` and `-f`, the arc of the cover containing `f` carries the gradients along the
line, so the line witnesses (12.1); the induction step gives a witness with excess `δ` at all late row sites, and
finite offsets at the site turn it into a marked site for some spacing.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.NoLineOfPositiveSlopeAux

/-- The derivative of the norm at `u` gives the derivative at `-u` of the negated form. -/
theorem hasFDerivAt_neg (μ : PlaneNorm) {u : Plane} {f : Plane →L[ℝ] ℝ} (h : HasFDerivAt (⇑μ.1) f u) :
    HasFDerivAt (⇑μ.1) (-f) (-u) := by
  have h1 : HasFDerivAt (fun y : Plane => -y) (-ContinuousLinearMap.id ℝ Plane) (-u) :=
    (hasFDerivAt_id (-u)).neg
  have h2 : HasFDerivAt (⇑μ.1) f (-(-u)) := by rwa [neg_neg]
  have h3 := h2.comp (-u) h1
  have e1 : (⇑μ.1 ∘ fun y : Plane => -y) = ⇑μ.1 := by
    funext y
    exact map_neg_eq_map μ.1 y
  have e2 : f.comp (-ContinuousLinearMap.id ℝ Plane) = -f := by
    ext1 x
    simp
  rwa [e1, e2] at h3

/-- The reflected set `{u | -u ∈ U}` of directions inherits the contact property of the derivatives. -/
theorem contact_neg (μ : PlaneNorm) (U : Set Plane)
    (hUd : ∀ u ∈ U, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U) :
    ∀ u ∈ {u : Plane | -u ∈ U}, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u →
      contactArc μ g ⊆ {u : Plane | -u ∈ U} := by
  intro u hu g hg v hv
  have hmem : -v ∈ contactArc μ (-g) := by
    refine ⟨by simpa using hv.1, ?_⟩
    rw [map_neg_eq_map μ.1 v, hv.2]
    simp
  have hu' : -u ∈ U := hu
  have hg' := hasFDerivAt_neg μ hg
  exact hUd (-u) hu' (-g) hg' hmem

/-- The pathwise core: on a configuration with the almost sure properties there is no injective bigeodesic whose
forward arm is Busemann-linear to a supporting form with positive second coefficient. -/
theorem false_of_pos_slope_line (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {ι : Type} (lo hi : ι → ℝ)
    (φ : ι → ℝ → Plane →L[ℝ] ℝ) (U : ι → Set Plane)
    (hφs : ∀ i, ∀ s ∈ Icc (lo i) (hi i), IsSupporting μ (φ i s) ∧ φ i s !₂[1, 0] = s ∧ 0 < φ i s !₂[0, 1])
    (hUc : ∀ i, IsCompact (U i)) (hU1 : ∀ i, ∀ u ∈ U i, ‖u‖ = 1 ∧ 0 < u 1)
    (hUd : ∀ i, ∀ u ∈ U i, ∀ g : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) g u → contactArc μ g ⊆ U i)
    (hcover : ∀ g : Plane →L[ℝ] ℝ, IsSupporting μ g → 0 < g !₂[0, 1] →
      ∃ i, lo i < g !₂[1, 0] ∧ g !₂[1, 0] < hi i ∧ g = φ i (g !₂[1, 0]))
    (δ : ℝ) (ω : Config)
    (hlin : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
      ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    (hconf : ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) →
      (∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) →
      ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
        ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ ε * R)
    (hconfl : ∀ U : Set Plane, IsCompact U → (∀ u ∈ U, ‖u‖ = 1 ∧ u 1 < 0) →
      (∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) →
      ∀ A ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ A * R →
        ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
          ∀ w ∈ p.support, a.2 ≤ w.2 → ‖toPlane (w - a)‖ ≤ ε * R)
    (hstep : ∀ (i : ι) (o : ℤ × ℤ) (n₀ : ℕ),
      ¬ (Witness μ (φ i '' Icc (lo i) (hi i)) o n₀ ∅ δ 0 ω ∧
        ¬ Witness μ (φ i '' Icc (lo i) (hi i)) o n₀ ∅ δ (0 + 1) ω))
    (hmark : ∀ (i : ι) (o : ℤ × ℤ) (n₀ k : ℕ), 0 < k →
      ¬ Marked μ (lo i) (hi i) (φ i) (U i) n₀ k δ (Shape.shift o ω))
    (q : ℤ → ℤ × ℤ) (hq : Function.Injective q) (hb : IsBigeodesic ω q) (f : Plane →L[ℝ] ℝ)
    (hf : IsSupporting μ f) (hf2 : 0 < f !₂[0, 1]) (hfl : BusemannLinearTo ω (fun j : ℕ => q j) f) :
    False := by
  -- the two arms are rays from `q 0`
  have hfwd : (fun j : ℕ => q j) ∈ rays ω (q 0) := ⟨by simp, by simpa using hb 0⟩
  have hbwd : (fun j : ℕ => q (-(j : ℤ))) ∈ rays ω (q 0) :=
    ⟨by simp, by simpa using R418.Sector.isBigeodesic_neg hb 0⟩
  have hinjf : Function.Injective (fun j : ℕ => q j) := fun a b hab => Nat.cast_injective (hq hab)
  have hinjb : Function.Injective (fun j : ℕ => q (-(j : ℤ))) := fun a b hab =>
    Nat.cast_injective (neg_injective (hq hab))
  obtain ⟨ρp, -, hBp, hdp⟩ := hlin _ _ hfwd hinjf
  obtain ⟨ρm, -, hBm, hdm⟩ := hlin _ _ hbwd hinjb
  have hs1 := add_eq_zero_of_isBigeodesic ω q hb f ρm hfl hBm
  have hs2 := add_eq_zero_of_isBigeodesic ω q hb ρp ρm hBp hBm
  have hρp : ρp = f := add_right_cancel (hs2.trans hs1.symm)
  have hρm : ρm = -f := (neg_eq_of_add_eq_zero_right hs1).symm
  rw [hρp] at hdp
  rw [hρm] at hdm
  -- the arc of the cover and the gradients along the line
  obtain ⟨i, hi1, hi2, -⟩ := hcover f hf hf2
  set V : Set (Plane →L[ℝ] ℝ) :=
    {g | lo i < g !₂[1, 0] ∧ g !₂[1, 0] < hi i ∧ 0 < g !₂[0, 1]} with hVdef
  have hVopen : IsOpen V := by
    have c1 : Continuous fun g : Plane →L[ℝ] ℝ => g !₂[1, 0] :=
      (ContinuousLinearMap.apply ℝ ℝ (!₂[1, 0] : Plane)).continuous
    have c2 : Continuous fun g : Plane →L[ℝ] ℝ => g !₂[0, 1] :=
      (ContinuousLinearMap.apply ℝ ℝ (!₂[0, 1] : Plane)).continuous
    exact ((isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
      (isOpen_lt continuous_const c2)))
  have hV : V ∈ 𝓝 f := hVopen.mem_nhds ⟨hi1, hi2, hf2⟩
  obtain ⟨n₁, hn₁⟩ := eventually_fderiv_mem_of_directions μ hd q hq f hf hdp hdm V hV
  set n₀ : ℕ := max n₁ 1 with hn₀
  set J : Set (Plane →L[ℝ] ℝ) := φ i '' Icc (lo i) (hi i) with hJ
  have hφs' := hφs i
  have h121 : ∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - q 0)) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - q 0)) ∈ J := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    obtain ⟨ha, hbb⟩ := hn₁ j (le_trans (le_max_left _ _) hj)
    have hne : (j : ℤ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hx1 : q j - q 0 ≠ 0 := sub_ne_zero.2 fun h => hne (hq h)
    have hx2 : q (-(j : ℤ)) - q 0 ≠ 0 := sub_ne_zero.2 fun h => hne (neg_eq_zero.1 (hq h))
    exact ⟨fderiv_mem_image μ hswap hrefl hd hφs' (Shape.toPlane_ne_zero hx1) ha.1 ha.2.1 ha.2.2,
      fderiv_mem_image μ hswap hrefl hd hφs' (neg_ne_zero.2 (Shape.toPlane_ne_zero hx2)) hbb.1 hbb.2.1 hbb.2.2⟩
  -- the line witnesses (12.1) at level 0
  have hW0 : Witness μ J (q 0) n₀ ∅ δ 0 ω :=
    ⟨q, hq, hb, rfl, h121, by simp, ⟨0, fun i' _ N => by
      rw [Nat.cast_zero, zero_mul]
      exact passExcess_nonneg _ _ _ _⟩⟩
  have hW1 : Witness μ J (q 0) n₀ ∅ δ (0 + 1) ω := by
    by_contra h1
    exact hstep i (q 0) n₀ ⟨hW0, h1⟩
  obtain ⟨q', hq', hb', h0', h121', -, i₁, hi₁⟩ := hW1
  -- finite offsets at the site `q 0`
  have hoff : ∃ R₁ R₂ : ℝ, 1 ≤ R₁ ∧ 1 ≤ R₂ ∧
      (∀ᶠ z in toContact (U i), ∀ p : grid.Walk (q 0) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (q 0).2 → ‖toPlane (w - q 0)‖ ≤ R₁) ∧
      (∀ᶠ z in toContact {u : Plane | -u ∈ U i}, ∀ p : grid.Walk (q 0) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, (q 0).2 ≤ w.2 → ‖toPlane (w - q 0)‖ ≤ R₂) := by
    have hA : ∀ R : ℝ, 1 ≤ R → ‖toPlane (q 0)‖ ≤ (‖toPlane (q 0)‖ + 1) * R := fun R hR => by
      nlinarith [norm_nonneg (toPlane (q 0))]
    obtain ⟨R₁, hR₁, hR₁1⟩ := ((hconf (U i) (hUc i) (hU1 i) (hUd i) (‖toPlane (q 0)‖ + 1) 1 one_pos).and
      (eventually_ge_atTop 1)).exists
    have hlow1 : ∀ u ∈ {u : Plane | -u ∈ U i}, ‖u‖ = 1 ∧ u 1 < 0 := fun u hu => by
      have := hU1 i (-u) hu
      refine ⟨by simpa using this.1, ?_⟩
      have h2 := this.2
      simp only [PiLp.neg_apply] at h2
      linarith
    obtain ⟨R₂, hR₂, hR₂1⟩ := ((hconfl {u : Plane | -u ∈ U i} (hUc i).neg hlow1 (contact_neg μ (U i) (hUd i))
      (‖toPlane (q 0)‖ + 1) 1 one_pos).and (eventually_ge_atTop 1)).exists
    refine ⟨1 * R₁, 1 * R₂, by linarith, by linarith, hR₁ (q 0) (hA R₁ hR₁1), hR₂ (q 0) (hA R₂ hR₂1)⟩
  obtain ⟨R₁, R₂, hR₁1, hR₂1, hup0, hlow0⟩ := hoff
  -- the spacing
  set K : ℕ := ⌈max R₁ R₂⌉₊ + i₁.toNat with hK
  set k : ℕ := 2 * K + 1 with hk
  have hkK : (k - 1) / 2 = K := by omega
  have hRK : max R₁ R₂ ≤ (K : ℝ) := by
    calc max R₁ R₂ ≤ (⌈max R₁ R₂⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (K : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  have hi₁k : i₁ ≤ (k : ℤ) := by
    have := Int.self_le_toNat i₁
    omega
  have hup : ∀ᶠ z in toContact (U i), ∀ p : grid.Walk (q 0) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ (q 0).2 → ‖toPlane (w - q 0)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ) := by
    refine hup0.mono fun z hz p hp hg w hw hw2 => (hz p hp hg w hw hw2).trans ?_
    rw [hkK]
    exact (le_max_left _ _).trans hRK
  have hlow : ∀ᶠ z in toContact {u : Plane | -u ∈ U i}, ∀ p : grid.Walk (q 0) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, (q 0).2 ≤ w.2 → ‖toPlane (w - q 0)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ) := by
    refine hlow0.mono fun z hz p hp hg w hw hw2 => (hz p hp hg w hw hw2).trans ?_
    rw [hkK]
    exact (le_max_right _ _).trans hRK
  have hex : ∀ i' : ℤ, (k : ℤ) ≤ i' → ∀ N : ℕ,
      δ ≤ passExcess ω (q 0 + (i', 0)) (q' (-(N : ℤ))) (q' N) := fun i' hi' N => by
    simpa using hi₁ i' (hi₁k.trans hi') N
  exact hmark i (q 0) n₀ k (by omega)
    (marked_shift_of_witness μ (lo i) (hi i) (φ i) (U i) (hUc i) n₀ k δ ω (q 0) q' hq' hb' h0' h121' hex hup hlow)

end AhlbergHoffman.Ordinary.NoLineOfPositiveSlopeAux
