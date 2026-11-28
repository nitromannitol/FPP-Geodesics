/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Coal.Transport
public import AhlbergHoffman.R418.Shield.Cheap

/-!
# Coalescence of the extremes

* `ae_coalesce_upper`: for a frame `F` with `S_ρ` in its half-plane and barrier supports `B`, the
  upper extremes `G⁺(x)` coalesce almost surely, simultaneously for all roots. Otherwise the `three`
  lemma gives three disjoint selected rays from the base line, the `shield` lemma (with a cheap
  boundary competitor, `exists_cheap`) a protected ray with positive probability, and the
  mass-transport argument (`measure_protected_eq_zero`) a contradiction. The lower extremes are the
  upper extremes of the flipped frame (`ae_coalesce_lower`).
* `coal`: **coalescence of the extremes.** For every supporting `ρ` there is a frame `F` whose half-plane
  contains `S_ρ`, and two environment-measurable covariant coalescing families of rays
  (`IsCoalescingRayFamily P envAct id`) `G⁻, G⁺`, which almost surely are, at every root `x`, the
  lowest and the highest ray of `𝒯_x(S_ρ)` in the end order of `F`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.R418.Coal

open Trap Three Shield

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame} {P : Measure Config}

/-- **Coalescence of the upper extremes.** -/
theorem ae_coalesce_upper [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (B : Barriers μ ρ F) :
    ∀ᵐ ω ∂P, ∀ x y, Coalesce (upper F μ ρ ω x) (upper F μ ρ ω y) := by
  have hreg := ae_regular hP hμ hsmooth B
  obtain ⟨F₀, hF₀, hiid, hF0, -⟩ := id hP
  by_contra hnc
  obtain ⟨j₁, j₂, h12, hpair⟩ := exists_pairEv hP hreg hnc
  obtain ⟨c, hc, htrip⟩ := exists_tripleEv hP hreg h12 hpair
  obtain ⟨N, ta, tc, lam, hN, hlam, hcheap⟩ := exists_cheap hP hμ hreg hiid hF0 h12 hc htrip
  obtain ⟨R, xs, hxs, hprot⟩ := exists_protected hiid hF0 hreg h12 hc hN hlam hcheap
  exact hprot (measure_protected_eq_zero hP hreg N R xs hxs)

/-- **Coalescence of the lower extremes.** -/
theorem ae_coalesce_lower [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (B : Barriers μ ρ F) :
    ∀ᵐ ω ∂P, ∀ x y, Coalesce (upper F.flip μ ρ ω x) (upper F.flip μ ρ ω y) :=
  ae_coalesce_upper hP hμ hsmooth B.flip

/-- A measurable covariant modification of the upper extremes of a frame is a coalescing family. -/
theorem exists_family [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (B : Barriers μ ρ F) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCoalescingRayFamily P envAct id G ∧
      ∀ᵐ ω ∂P, ∀ x, G ω x = upper F μ ρ ω x ∧ IsTop F μ ρ ω x (G ω x) := by
  have hreg := ae_regular hP hμ hsmooth B
  have hE := isStationaryExtension_self_of_assumptionA1 hP
  obtain ⟨G, hGm, hGcov, hGae⟩ := hE.exists_covariant_family (G := fun ω => upper F μ ρ ω)
    (fun x n => aemeasurable_upper hreg x n) fun z => by
      filter_upwards [hreg] with ω hω x n
      exact upper_envAct_apply hω z x n
  have hgood : ∀ᵐ ω ∂P, ∀ x, G ω x = upper F μ ρ ω x ∧ IsTop F μ ρ ω x (G ω x) := by
    filter_upwards [hGae, hreg] with ω h1 h2 x
    rw [h1]
    exact ⟨rfl, isTop_upper h2 x⟩
  refine ⟨G, ⟨⟨hGm, hGcov, ?_⟩, ?_⟩, hgood⟩
  · filter_upwards [hgood] with ω hω x
    exact (hω x).2.1.1
  · filter_upwards [hgood, ae_coalesce_upper hP hμ hsmooth B] with ω hω hc x y
    rw [(hω x).1, (hω y).1]
    exact hc x y

/-- **Proposition `coal`.** For every supporting functional `ρ` there are a lattice frame whose
half-plane contains the contact sector `S_ρ` and two environment-measurable covariant coalescing
families of geodesic rays which, almost surely and at every root `x`, are the lowest (`G⁻`) and the
highest (`G⁺`) ray of `𝒯_x(S_ρ)` in the end order of the frame. -/
theorem coal [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) :
    ∃ F : Frame, (∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u) ∧
      ∃ Gm Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
        IsCoalescingRayFamily P envAct id Gm ∧ IsCoalescingRayFamily P envAct id Gp ∧
        ∀ᵐ ω ∂P, ∀ x,
          Gm ω x ∈ directedRays ω (contactArc μ ρ) x ∧
          Gp ω x ∈ directedRays ω (contactArc μ ρ) x ∧
          ∀ h ∈ directedRays ω (contactArc μ ρ) x,
            (h = Gm ω x ∨ Below F (Gm ω x) h) ∧ (h = Gp ω x ∨ Below F h (Gp ω x)) := by
  obtain ⟨F, hF⟩ := geometry_frame hP hμ hsmooth hρ
  obtain ⟨B⟩ := Barriers.nonempty hsmooth hρ hF
  obtain ⟨Gp, hGp, hGpae⟩ := exists_family hP hμ hsmooth B
  obtain ⟨Gm, hGm, hGmae⟩ := exists_family hP hμ hsmooth B.flip
  refine ⟨F, hF, Gm, Gp, hGm, hGp, ?_⟩
  filter_upwards [hGpae, hGmae] with ω hp hm x
  obtain ⟨-, hpt⟩ := hp x
  obtain ⟨-, hmt⟩ := hm x
  refine ⟨hmt.1, hpt.1, fun h hh => ⟨?_, hpt.2 h hh⟩⟩
  rcases hmt.2 h hh with e | e
  · exact Or.inl e
  · exact Or.inr (flip_below_iff.1 e)

end AhlbergHoffman.R418.Coal
