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
public import AhlbergHoffman.Ordinary.Obligations.BothArms.DistanceTransferLower
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsFamilyOfCompulsoryEdges
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LowerTailsCoalesceAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.LowerTailsCoalesceAuxMain

/-!
# Two rays tending to a lower contact have a common tail in the completion

Source: Part I, Section 11 (start each negative tail deep below the interface so that its remaining edges lie in H⁻ and the reflected (11.1a) holds at its start; its paths to its own late vertices minimize in ω⁻; each tail agrees with the prescribed limiting ray there, by testing its own vertices on the common-edge event, and the two tails coalesce by §9).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Two rays tending to a lower contact have a common tail in the completion** (Part I, Section 11). Let `ω'` agree
with `ω` in `{y₂ ≤ -1}`, both having simple geodesics and the lower confinement for `U`; let `ω'` have positive weights,
unique finite geodesics and the compulsory-common-edge test at a compact set `K ⊆ U` of unit vectors in the open lower
half-plane. If two rays `t₁`, `t₂` of `ω` tend to `K`, then, after discarding initial segments, they share an ordered
tail: `t₁ (N₁ + m + k) = t₂ (N₂ + n + k)` for all `k`. -/
theorem exists_common_tail_of_tendsto_toContact (ω ω' : Config) (U K : Set Plane) (hKc : IsCompact K)
    (hKU : K ⊆ U) (hKne : K.Nonempty) (hK1 : ∀ u ∈ K, ‖u‖ = 1 ∧ u 1 < 0)
    (hagree : ∀ e : Edge, (∀ v ∈ (e : Sym2 (ℤ × ℤ)), v.2 ≤ -1) → ω' e = ω e)
    (hsimple : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p)
    (hsimple' : ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω' p)
    (hconf : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω p → ∀ w ∈ p.support, a.2 ≤ w.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hconf' : (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ a : ℤ × ℤ, ‖toPlane a‖ ≤ R → ∀ᶠ z in toContact U,
      ∀ p : grid.Walk a z, p.IsPath → IsGeodesic ω' p → ∀ w ∈ p.support, a.2 ≤ w.2 →
        ‖toPlane (w - a)‖ ≤ ε * R))
    (hpos : ∀ e : Edge, 0 < ω' e) (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω' p)
    (hcomp : ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact K, ∀ b ∈ X, ∀ w : grid.Walk b z, IsGeodesic ω' w → (e : Sym2 (ℤ × ℤ)) ∈ w.edges)
    (t₁ t₂ : ℕ → ℤ × ℤ) (h₁ : IsRay ω t₁) (h₂ : IsRay ω t₂) (ht₁ : Tendsto t₁ atTop (toContact K))
    (ht₂ : Tendsto t₂ atTop (toContact K)) :
    ∃ N₁ N₂ m n : ℕ, ∀ k : ℕ, t₁ (N₁ + m + k) = t₂ (N₂ + n + k) := by
  have : (toContact K).NeBot := toContact_neBot hKne.some_mem (hK1 _ hKne.some_mem).1
  -- the uniform lower cone of `K` and the reflected (11.1a) at depth `c`
  obtain ⟨c, hc, hcone⟩ := LowerTailsCoalesceAux.exists_lowerCone hKc hKne hK1
  obtain ⟨R₀, hR₀⟩ := passageTime_eq_of_confinement_lower ω ω' U hagree hsimple hsimple' hconf hconf' c hc
  -- the prescribed family of rays of `ω'` with prefix stabilization on `toContact K`
  obtain ⟨G, -, hG⟩ := exists_family_of_compulsoryEdges ω' K hpos huniq hcomp
  obtain ⟨hg₁, hgeo₁⟩ := h₁
  obtain ⟨hg₂, hgeo₂⟩ := h₂
  -- each tail starts deep below the interface, with late segments that are geodesics of `ω'`
  obtain ⟨N₁, hN₁⟩ := LowerTailsCoalesceAux.exists_start_geodesic ω ω' U K hKU c R₀ hc hagree hcone hR₀ t₁ hg₁
    hgeo₁ ht₁
  obtain ⟨N₂, hN₂⟩ := LowerTailsCoalesceAux.exists_start_geodesic ω ω' U K hKU c R₀ hc hagree hcone hR₀ t₂ hg₂
    hgeo₂ ht₂
  -- so each tail is the prescribed ray from its own start
  have e₁ := LowerTailsCoalesceAux.tail_eq_family G hG t₁ hg₁ N₁ hN₁ ht₁
  have e₂ := LowerTailsCoalesceAux.tail_eq_family G hG t₂ hg₂ N₂ hN₂ ht₂
  -- and the two prescribed rays coalesce by the compulsory common edge
  obtain ⟨m, n, hmn⟩ := LowerTailsCoalesceAux.exists_family_tail_eq ω' K hpos huniq hcomp G hG (t₁ N₁) (t₂ N₂)
  refine ⟨N₁, N₂, m, n, fun k => ?_⟩
  rw [add_assoc, add_assoc, e₁, e₂]
  exact hmn k

end AhlbergHoffman.Ordinary
