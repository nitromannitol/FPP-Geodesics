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
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsFamilyOfCompulsoryEdgesAux

/-!
# The stabilized prefixes form a family of rays

Source: Part I, Section 9 (compulsory edges arbitrarily far away: prefixes stabilize on the whole contact, the limit is a ray).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The stabilized prefixes form a family of rays** (Part I, Section 9). Assume positive weights, unique finite geodesics,
and that for every finite set `X` of roots and finite set `Q` of sites there is a bond with both endpoints outside `Q`
lying on every geodesic walk from every `b ∈ X` to all late terminals `z → K`. Then there are injective rays `G x`
from every root `x` such that for every depth `i` all geodesic walks from `x` to sufficiently late terminals begin with
the first `i` steps of `G x`. -/
theorem exists_family_of_compulsoryEdges (ω : Config) (K : Set Plane) [(toContact K).NeBot]
    (hpos : ∀ e : Edge, 0 < ω e) (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hcomp : ∀ X Q : Finset (ℤ × ℤ), ∃ e : Edge, (∀ y ∈ Q, y ∉ (e : Sym2 (ℤ × ℤ))) ∧
      ∀ᶠ z in toContact K, ∀ b ∈ X, ∀ p : grid.Walk b z, IsGeodesic ω p → (e : Sym2 (ℤ × ℤ)) ∈ p.edges) :
    ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x, G x ∈ rays ω x ∧ Function.Injective (G x)) ∧
      ∀ (x : ℤ × ℤ) (i : ℕ), ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, IsGeodesic ω p →
        ∀ j : ℕ, j ≤ i → p.getVert j = G x j := by
  classical
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice fun x =>
    Classical.axiomOfChoice fun j =>
      ExistsFamilyOfCompulsoryEdgesAux.stable_vertex ω K hpos huniq hcomp x j
  have hprefix : ∀ (x : ℤ × ℤ) (i : ℕ), ∀ᶠ z in toContact K,
      ∀ p : grid.Walk x z, IsGeodesic ω p → ∀ j : ℕ, j ≤ i → p.getVert j = G x j := by
    intro x i
    have ht := (Filter.eventually_all (ι := Fin (i + 1))).2
      (fun j => hG x j.val)
    filter_upwards [ht] with z hz p hp j hj
    exact hz ⟨j, by omega⟩ p hp
  refine ⟨G, ?_, hprefix⟩
  intro x
  have hr : G x ∈ rays ω x := by
    apply R418.Trap.mem_rays_of_approx
    intro k
    obtain ⟨z, hz, hl⟩ := ((hprefix x k).and
      (ExistsFamilyOfCompulsoryEdgesAux.eventually_length K x k)).exists
    obtain ⟨p, hp, -⟩ := huniq x z
    exact ⟨z, p, hp, hl p, hz p hp⟩
  exact ⟨hr, (Glue.isRay_planar hpos hr.2).injective⟩

end AhlbergHoffman.Ordinary
