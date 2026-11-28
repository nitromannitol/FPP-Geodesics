/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExpectedWidthBound
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactOrder
public import AhlbergHoffman.Ordinary.Obligations.Contact.WidthMeasurable
public import AhlbergHoffman.Ordinary.Obligations.Contact.ZeroWidthAuxSubadd

/-!
# Zero width on every row: zero width on the marked event

Source: Part I, Section 8 ("Let `s, t → r` ... counting grid origins and integer
spacings gives zero width at every horizontal pair whose two offsets are each less than half its spacing").

For a grid origin `x₀` and a spacing `k ≥ 1` the marked event says that the sites `x₀` and `x₀ + (k, 0)` both have
offset at most `(k - 1) / 2`. The expected width of the pair at the coefficient `r` over the marked event is at most
`k (t - s)` for every `s < r < t` in the family of supporting forms, hence zero; so the width vanishes almost surely
on the marked event.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ZeroWidthAux

/-- The marked event of the grid origin `x₀` and spacing `k`: the sites `x₀` and `x₀ + (k, 0)` both have their late
simple geodesics (to terminals tending to `U`) within `(k - 1) / 2` of the site, on or below its row. -/
def marked (U : Set Plane) (x₀ : ℤ × ℤ) (k : ℕ) : Set Config :=
  {ω : Config | (∀ᶠ z in toContact U, ∀ p : grid.Walk x₀ z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ x₀.2 → ‖toPlane (w - x₀)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
      (∀ᶠ z in toContact U, ∀ p : grid.Walk (x₀ + ((k : ℤ), 0)) z, p.IsPath → IsGeodesic ω p →
        ∀ w ∈ p.support, w.2 ≤ (x₀ + ((k : ℤ), 0)).2 →
          ‖toPlane (w - (x₀ + ((k : ℤ), 0)))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))}

/-- The offset bounds `Ha`, `Hc` of the far-site statement, with `2 Ha` and `2 Hc` below the spacing, put the pair
`(a, c)` in the marked event for the spacing `k = c₁ - a₁`. -/
theorem mem_marked_of_bounds (ω : Config) (U : Set Plane) (a c : ℤ × ℤ) (k : ℕ) (hk : (k : ℤ) = c.1 - a.1)
    (hc2 : c.2 = a.2) (Ha Hc : ℕ) (hHa : 2 * (Ha : ℤ) < c.1 - a.1) (hHc : 2 * (Hc : ℤ) < c.1 - a.1)
    (hEa : ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ Ha)
    (hEc : ∀ᶠ z in toContact U, ∀ p : grid.Walk c z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ c.2 → ‖toPlane (w - c)‖ ≤ Hc) :
    a + ((k : ℤ), 0) = c ∧ ω ∈ marked U a k := by
  have hceq : a + ((k : ℤ), 0) = c := Prod.ext (by simp [hk]) (by simp [hc2])
  have hA : Ha ≤ (k - 1) / 2 := by omega
  have hC : Hc ≤ (k - 1) / 2 := by omega
  have hA' : (Ha : ℝ) ≤ (((k - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hA
  have hC' : (Hc : ℝ) ≤ (((k - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hC
  refine ⟨hceq, ?_, ?_⟩
  · exact hEa.mono fun z hz p hp hg w hw hwa => (hz p hp hg w hw hwa).trans hA'
  · subst hceq
    exact hEc.mono fun z hz p hp hg w hw hwa => (hz p hp hg w hw hwa).trans hC'

/-- **Zero width on the marked event.** Almost surely, on the marked event of the grid origin `x₀` and spacing
`k ≥ 1`, the limsup and the liminf of the differences of `x₀` against `x₀ + (k, 0)`, along the terminals tending to
the contact of `f`, agree. -/
theorem ae_limsup_eq_liminf_of_marked (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x) (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f)
    (hf2 : 0 < f (!₂[0, 1])) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane) (hU : IsCompact U)
    (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1) (hlo : lo < f (!₂[1, 0])) (hhi : f (!₂[1, 0]) < hi)
    (hφr : φ (f (!₂[1, 0])) = f)
    (hφ : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ φ s (!₂[1, 0]) = s ∧ 0 < φ s (!₂[0, 1]) ∧
      contactArc μ (φ s) ⊆ U)
    (x₀ : ℤ × ℤ) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂P, ω ∈ marked U x₀ k →
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) =
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) := by
  have hKc : IsCompact (contactArc μ f) := Convex.isCompact_contactArc (μ := μ.1) f
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  have : (toContact (contactArc μ f)).NeBot := toContact_neBot hu hu.1
  obtain ⟨m1, m2, -⟩ := measurable_limsup_sub_and_shift (contactArc μ f) hKc x₀ (x₀ + ((k : ℤ), 0))
  have hgm : Measurable fun ω : Config => ENNReal.ofReal
      (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) -
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f))) :=
    ENNReal.measurable_ofReal.comp (m1.sub m2)
  have hrmem : f (!₂[1, 0]) ∈ Icc lo hi := ⟨hlo.le, hhi.le⟩
  have hrU : contactArc μ f ⊆ U := by
    have := (hφ _ hrmem).2.2.2
    rwa [hφr] at this
  have hbound : ∀ n : ℕ, ∫⁻ ω in marked U x₀ k, ENNReal.ofReal
      (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) -
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f))) ∂P ≤ ENNReal.ofReal ((k : ℝ) * ((hi - lo) / ((n : ℝ) + 2))) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hs : f (!₂[1, 0]) - (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2) ∈ Icc lo hi := by
      have h1 : (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2) ≤ f (!₂[1, 0]) - lo :=
        div_le_self (by linarith) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have h2 : 0 ≤ (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2) := div_nonneg (by linarith) hn.le
      exact ⟨by linarith, by linarith⟩
    have ht : f (!₂[1, 0]) + (hi - f (!₂[1, 0])) / ((n : ℝ) + 2) ∈ Icc lo hi := by
      have h1 : (hi - f (!₂[1, 0])) / ((n : ℝ) + 2) ≤ hi - f (!₂[1, 0]) :=
        div_le_self (by linarith) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have h2 : 0 ≤ (hi - f (!₂[1, 0])) / ((n : ℝ) + 2) := div_nonneg (by linarith) hn.le
      exact ⟨by linarith, by linarith⟩
    have hslt : φ (f (!₂[1, 0]) - (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2)) (!₂[1, 0]) < f (!₂[1, 0]) := by
      rw [(hφ _ hs).2.1]
      have : 0 < (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2) := div_pos (by linarith) hn
      linarith
    have htgt : f (!₂[1, 0]) < φ (f (!₂[1, 0]) + (hi - f (!₂[1, 0])) / ((n : ℝ) + 2)) (!₂[1, 0]) := by
      rw [(hφ _ ht).2.1]
      have : 0 < (hi - f (!₂[1, 0])) / ((n : ℝ) + 2) := div_pos (by linarith) hn
      linarith
    have hord1 := (contactArc_pos_and_lt_of_firstCoeff_lt μ hswap hrefl hdiff
      (φ (f (!₂[1, 0]) - (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2))) f (hφ _ hs).1 hf (hφ _ hs).2.2.1 hf2).2 hslt
    have hord2 := (contactArc_pos_and_lt_of_firstCoeff_lt μ hswap hrefl hdiff f
      (φ (f (!₂[1, 0]) + (hi - f (!₂[1, 0])) / ((n : ℝ) + 2))) hf (hφ _ ht).1 hf2 (hφ _ ht).2.2.1).2 htgt
    have hst : φ (f (!₂[1, 0]) - (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2)) (!₂[1, 0]) ≤
        φ (f (!₂[1, 0]) + (hi - f (!₂[1, 0])) / ((n : ℝ) + 2)) (!₂[1, 0]) := (hslt.trans htgt).le
    have hmain := lintegral_width_le_of_marked P hP μ hμ U hU hU1
      (φ (f (!₂[1, 0]) - (f (!₂[1, 0]) - lo) / ((n : ℝ) + 2))) f
      (φ (f (!₂[1, 0]) + (hi - f (!₂[1, 0])) / ((n : ℝ) + 2)))
      (hφ _ hs).1 hf (hφ _ ht).1 (hφ _ hs).2.2.2 hrU (hφ _ ht).2.2.2 hord1 hord2 hst x₀ k hk
    refine hmain.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [(hφ _ ht).2.1, (hφ _ hs).2.1]
    congr 1
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((k : ℝ) * ((hi - lo) / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (k : ℝ) * ((hi - lo) / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop h1).const_mul (k : ℝ)
    simpa using ENNReal.tendsto_ofReal h2
  have hzero := le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hae := (lintegral_eq_zero_iff hgm).1 hzero
  have hae' := (ae_restrict_iff (hgm (measurableSet_singleton 0))).1 hae
  filter_upwards [hae'] with ω hω hmem
  have h0 : ENNReal.ofReal
      (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) -
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f))) = 0 := hω hmem
  have h1 := ENNReal.ofReal_eq_zero.1 h0
  exact le_antisymm (sub_nonpos.1 h1) (liminf_le_limsup_diff ω x₀ (x₀ + ((k : ℤ), 0)) _)

end AhlbergHoffman.Ordinary.ZeroWidthAux
