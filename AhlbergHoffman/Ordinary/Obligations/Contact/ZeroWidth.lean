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
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.Contact.SupportingFamily
public import AhlbergHoffman.Ordinary.Obligations.Contact.FarSite
public import AhlbergHoffman.Ordinary.Obligations.Contact.ZeroWidthAuxSubadd
public import AhlbergHoffman.Ordinary.Obligations.Contact.ZeroWidthAuxMarked

/-!
# Zero width on every row (the width part of (8.4))

Source: Part I, Section 8 ("Let `s, t → r` ... counting grid origins and integer spacings gives zero width at every horizontal pair ... `W_r(a, b) ≤ W_r(a, c) + W_r(b, c) = 0`").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Zero width on every row (the width part of (8.4))** (Part I, Section 8). Under the broader law, for each deterministic
supporting form `f` with `f e₂ > 0` (the standard frame), almost surely at every two sites on one horizontal row the
limsup and the liminf of `T(a, z) - T(b, z)` along the terminals `z → S_f` agree. -/
theorem ae_limsup_eq_liminf_of_sameRow (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : Plane →L[ℝ] ℝ) (hf : IsSupporting μ f)
    (hf2 : 0 < f (!₂[0, 1])) :
    ∀ᵐ ω ∂P, ∀ a b : ℤ × ℤ, a.2 = b.2 →
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact (contactArc μ f)) =
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z)
          (toContact (contactArc μ f)) := by
  obtain ⟨F, hFp, hPF⟩ := hP.exists_isIIDWeights
  have hsym := shapeNorm_swap_and_reflect P F hPF μ hμ
  have hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x := fun x => (hsym x).1
  have hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x := fun x => (hsym x).2
  have hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x := Main.differentiableAt_of_broaderLaw P hP μ hμ
  obtain ⟨lo, hi, φ, U, hlo, hhi, hφr, -, hφ, hUc, hU1, hUd⟩ :=
    exists_continuous_supporting_family μ hswap hrefl hdiff f hf hf2
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf
  have hne : (toContact (contactArc μ f)).NeBot := toContact_neBot hu hu.1
  have hmarks : ∀ᵐ ω ∂P, ∀ (x₀ : ℤ × ℤ) (k : ℕ), 0 < k → ω ∈ ZeroWidthAux.marked U x₀ k →
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) =
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x₀ z : ℝ) - passageTime ω (x₀ + ((k : ℤ), 0)) z)
          (toContact (contactArc μ f)) := by
    rw [ae_all_iff]
    intro x₀
    rw [ae_all_iff]
    intro k
    by_cases hk : 0 < k
    · filter_upwards [ZeroWidthAux.ae_limsup_eq_liminf_of_marked P hP μ hμ hswap hrefl hdiff f hf hf2 lo hi φ U
        hUc hU1 hlo hhi hφr hφ x₀ k hk] with ω hω _ hmem using hω hmem
    · exact Eventually.of_forall fun ω h => absurd h hk
  filter_upwards [ae_exists_farSite P hP μ hμ, hmarks] with ω hfar hmω
  intro a b hab
  obtain ⟨c, hc2, hac, hbc, Ha, Hb, Hc, hHa, hHc1, hHb, hHc2, hEa, hEb, hEc⟩ := hfar U hUc hU1 hUd a b hab
  obtain ⟨ka, hka⟩ : ∃ k : ℕ, (k : ℤ) = c.1 - a.1 := ⟨(c.1 - a.1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨kb, hkb⟩ : ∃ k : ℕ, (k : ℤ) = c.1 - b.1 := ⟨(c.1 - b.1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨hca, hma⟩ := ZeroWidthAux.mem_marked_of_bounds ω U a c ka hka hc2 Ha Hc hHa hHc1 hEa hEc
  obtain ⟨hcb, hmb⟩ := ZeroWidthAux.mem_marked_of_bounds ω U b c kb hkb (hc2.trans hab) Hb Hc hHb hHc2 hEb hEc
  have h1 := hmω a ka (by omega) hma
  have h2 := hmω b kb (by omega) hmb
  rw [hca] at h1
  rw [hcb] at h2
  exact ZeroWidthAux.limsup_eq_liminf_of_forall_eq ω _ a b c h1 h2

end AhlbergHoffman.Ordinary
