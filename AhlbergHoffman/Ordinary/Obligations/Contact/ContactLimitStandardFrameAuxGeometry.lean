/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExtremalContactLimits

/-!
# Helpers for convergence at a prescribed contact in the standard frame

Source: Part I, Section 8 (8.4).

* `isCompact_contactArc`, `contactArc_nonempty`: the contact of a supporting form is a nonempty compact set of unit
  vectors;
* `limsup_eq_liminf_of_persist`: if a strict difference of two ordinary limits always persists to a pair on one row, and
  the limsup and liminf agree on every row, then the limsup and the liminf agree at every pair (the contradiction of
  (8.4)), using the extremal ordinary limits;
* `tendsto_diff_of_limsup_eq_liminf`: a bounded family of differences whose limsup and liminf agree converges.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ContactLimitStandardFrameAux

/-- Every contact arc is compact (a closed subset of the unit circle). -/
theorem isCompact_contactArc (μ : PlaneNorm) (f : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ f) :=
  Convex.isCompact_contactArc (μ := μ.1) f

/-- The contact arc of a supporting form is nonempty. -/
theorem contactArc_nonempty {μ : PlaneNorm} {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f) :
    (contactArc μ f).Nonempty :=
  Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hf

/-- **The contradiction of (8.4)** (Part I, Section 8). Let `K` be a nonempty compact set of unit vectors. Suppose the
limsup and the liminf of `T(a, z) - T(b, z)` along `z → K` agree at every pair on one row, and every strict difference of
two ordinary limits at `K` persists to a pair on some row. Then the limsup and the liminf agree at every pair `(x, y)`. -/
theorem limsup_eq_liminf_of_persist (ω : Config) (K : Set Plane) (hK : IsCompact K) (hne : K.Nonempty)
    (hK1 : ∀ u ∈ K, ‖u‖ = 1)
    (hW : ∀ a b : ℤ × ℤ, a.2 = b.2 →
      Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact K) =
        Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact K))
    (hPers : ∀ Pl Ql : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω K Pl → IsContactLimit ω K Ql →
      ∀ x y : ℤ × ℤ, Pl x y ≠ Ql x y →
        ∀ᶠ n : ℤ in atTop, ∃ a b : ℤ × ℤ, a.2 = n ∧ b.2 = n ∧ Pl a b ≠ Ql a b)
    (x y : ℤ × ℤ) :
    Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K) =
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) (toContact K) := by
  obtain ⟨⟨Pl, hPl, hPlxy⟩, ⟨Ql, hQl, hQlxy⟩, -⟩ := exists_isContactLimit_eq_limsup_and_liminf ω K hK hne hK1 x y
  by_contra hne'
  have hxy : Pl x y ≠ Ql x y := by rwa [hPlxy, hQlxy]
  obtain ⟨n, a, b, ha, hb, hab⟩ := (hPers Pl Ql hPl hQl x y hxy).exists
  obtain ⟨-, -, hbd⟩ := exists_isContactLimit_eq_limsup_and_liminf ω K hK hne hK1 a b
  obtain ⟨hl1, hu1⟩ := hbd Pl hPl
  obtain ⟨hl2, hu2⟩ := hbd Ql hQl
  have hW' := hW a b (ha.trans hb.symm)
  exact hab (by linarith)

/-- The differences of passage times are bounded by the passage time between the two base sites. -/
theorem abs_diff_le (ω : Config) (x y z : ℤ × ℤ) :
    |(passageTime ω x z : ℝ) - passageTime ω y z| ≤ passageTime ω x y := by
  have h1 : (passageTime ω x z : ℝ) ≤ passageTime ω x y + passageTime ω y z := by
    exact_mod_cast Shape.passageTime_triangle ω x y z
  have h2 : (passageTime ω y z : ℝ) ≤ passageTime ω x y + passageTime ω x z := by
    have := Shape.passageTime_triangle ω y x z
    rw [Shape.passageTime_symm ω y x] at this
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

/-- A bounded family of differences whose limsup and liminf agree converges to the common value. -/
theorem tendsto_diff_of_limsup_eq_liminf (ω : Config) (l : Filter (ℤ × ℤ)) (x y : ℤ × ℤ)
    (h : Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l =
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l) :
    Tendsto (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l
      (𝓝 (Filter.limsup (fun z : ℤ × ℤ => (passageTime ω x z : ℝ) - passageTime ω y z) l)) := by
  have hb : ∀ z : ℤ × ℤ, |(passageTime ω x z : ℝ) - passageTime ω y z| ≤ passageTime ω x y :=
    fun z => abs_diff_le ω x y z
  refine tendsto_of_le_liminf_of_limsup_le h.le le_rfl ?_ ?_
  · exact isBoundedUnder_of ⟨(passageTime ω x y : ℝ), fun z => (abs_le.1 (hb z)).2⟩
  · exact isBoundedUnder_of ⟨-(passageTime ω x y : ℝ), fun z => (abs_le.1 (hb z)).1⟩

end AhlbergHoffman.Ordinary.ContactLimitStandardFrameAux
