/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Obligations.Contact.ContactLimitOrder
public import AhlbergHoffman.Ordinary.Obligations.Contact.ExtremalContactLimits

/-!
# The expected width on a marked grid: the width at the middle contact is at most the difference of the outer limits

Source: Part I, Section 8 ((8.2) bounds the width by
`(P_t - P_s)(x_i, x_{j(i)})`).

* `conf U h a`: the offset event at `a` (all late simple geodesics from `a` to terminals tending to `U` stay within
  distance `h` of `a` on and below its row).
* `OrderAt ω U Ks Kt`: the conclusion of the ordering of ordinary limits (8.2) at the weights `ω` for the contacts
  `Ks`, `Kt`.
* `width_le`: at a separated marked pair, the width at the middle contact is at most `Pt - Ps`.
* `sub_nonneg_of_order`: at a separated marked pair, `Ps ≤ Pt`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.ExpectedWidthBoundAux

/-- The offset event at the site `a` with bound `h`: for all late terminals `z → U`, every simple geodesic from `a`
to `z` stays within distance `h` of `a` on and below the row of `a`. -/
def conf (U : Set Plane) (h : ℝ) (a : ℤ × ℤ) : Set Config :=
  {ω : Config | ∀ᶠ z in toContact U, ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p →
    ∀ w ∈ p.support, w.2 ≤ a.2 → ‖toPlane (w - a)‖ ≤ h}

/-- The conclusion of the ordering of ordinary limits (8.2) at the weights `ω`, for contacts `Ks`, `Kt`. -/
def OrderAt (ω : Config) (U Ks Kt : Set Plane) : Prop :=
  ∀ (a b : ℤ × ℤ) (Ha Hb : ℕ), a.2 = b.2 → a.1 + Ha + Hb < b.1 →
    ω ∈ conf U (Ha : ℝ) a → ω ∈ conf U (Hb : ℝ) b →
    ∀ Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ, IsContactLimit ω Ks Ps → IsContactLimit ω Kt Pt → Ps a b ≤ Pt a b

/-- Almost surely, the ordering of ordinary limits (8.2) holds for two supporting forms whose contacts lie in `U`,
with the first contact strictly to the left of the second. -/
theorem ae_orderAt (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) (U : Set Plane) (hU : IsCompact U) (hU1 : ∀ u ∈ U, ‖u‖ = 1 ∧ 0 < u 1)
    (fs ft : Plane →L[ℝ] ℝ) (hs : IsSupporting μ fs) (ht : IsSupporting μ ft)
    (hsU : contactArc μ fs ⊆ U) (htU : contactArc μ ft ⊆ U)
    (hst : ∀ u ∈ contactArc μ fs, ∀ v ∈ contactArc μ ft, u 0 * v 1 < v 0 * u 1) :
    ∀ᵐ ω ∂P, OrderAt ω U (contactArc μ fs) (contactArc μ ft) := by
  filter_upwards [ae_contactLimit_le_of_separated P hP μ hμ] with ω h
  intro a b Ha Hb hab hlt h1 h2 Ps Pt hPs hPt
  exact h U hU hU1 fs ft hs ht hsU htU hst a b Ha Hb hab hlt h1 h2 Ps Pt hPs hPt

/-- The width of the pair `(a, b)` at a contact is nonnegative: the liminf is at most the limsup. -/
theorem width_nonneg (ω : Config) (K : Set Plane) (hK : IsCompact K) (hne : K.Nonempty)
    (hK1 : ∀ u ∈ K, ‖u‖ = 1) (a b : ℤ × ℤ) :
    0 ≤ Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact K) -
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact K) := by
  obtain ⟨⟨Pl, hPl, hPle⟩, -, hmid⟩ := exists_isContactLimit_eq_limsup_and_liminf ω K hK hne hK1 a b
  have := (hmid Pl hPl).1
  rw [hPle] at this
  linarith

/-- At a separated pair of marked sites the width at the middle contact is at most the difference of the outer
ordinary limits (Part I, Section 8, (8.2)). -/
theorem width_le (ω : Config) (U Ks Kr Kt : Set Plane) (hKr : IsCompact Kr) (hne : Kr.Nonempty)
    (hKr1 : ∀ u ∈ Kr, ‖u‖ = 1) (hsr : OrderAt ω U Ks Kr) (hrt : OrderAt ω U Kr Kt) (a b : ℤ × ℤ) (Ha Hb : ℕ)
    (hab : a.2 = b.2) (hlt : a.1 + Ha + Hb < b.1) (h1 : ω ∈ conf U (Ha : ℝ) a) (h2 : ω ∈ conf U (Hb : ℝ) b)
    (Ps Pt : ℤ × ℤ → ℤ × ℤ → ℝ) (hPs : IsContactLimit ω Ks Ps) (hPt : IsContactLimit ω Kt Pt) :
    Filter.limsup (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact Kr) -
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω a z : ℝ) - passageTime ω b z) (toContact Kr) ≤
      Pt a b - Ps a b := by
  obtain ⟨⟨Pu, hPu, hPue⟩, ⟨Pl, hPl, hPle⟩, -⟩ :=
    exists_isContactLimit_eq_limsup_and_liminf ω Kr hKr hne hKr1 a b
  have h3 := hrt a b Ha Hb hab hlt h1 h2 Pu Pt hPu hPt
  have h4 := hsr a b Ha Hb hab hlt h1 h2 Ps Pl hPs hPl
  rw [← hPue, ← hPle]
  linarith

end AhlbergHoffman.Ordinary.ExpectedWidthBoundAux
