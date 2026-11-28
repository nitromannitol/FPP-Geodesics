/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# The non-coalescence bound: the sides of `Υ` and the defect bound

* `Route.F447`: on the almost sure event on which the conclusions on the sides of the line of two rays, the end order of the approximating geodesics and of `G_{ρ+}(z)`,
  and the ray properties of the canonical and one-sided families hold, put `a = G_{-ρ_ℓ}(x₂)`,
  `b = g₂ = G_{ρ+}(x₂)` (distinct rays of `rays ω x₂`). The ray `G_q(z)` has `EndsCCW a (G_q(z)) b` and does not
  coalesce with `a`, `b`, so its remote tail is on the right of `lineOfRays a b` (second clause of the statement on the sides); the ray
  `G_{ρ+}(z)` has `EndsCCW a b (G_{ρ+}(z))` and does not coalesce with `a`, `b`, so its remote tail is on the left
  (third clause).
* `Route.F452`: the defect chain gives the defect as `X(x₁, x₂) - X(z, x₂)` for `X = B_{ρ+} - B_{g₂}` and the
  bound `X(x₁, x₂) ≤ 2 T(x₁, x₂)`; the Busemann inequality gives `X(z, x₂) ≥ 0`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- The canonical rays of the slope net are geodesic rays from their roots, almost surely and simultaneously. -/
theorem ae_canon_net_mem_rays {P : Measure Config} {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x : Vertex, C.G q ω x ∈ rays ω x := by
  rw [ae_ball_iff hQ.2.1]
  intro q hq
  exact (hC q (hQ.1 hq)).1.1.2.1

end NonCoalescenceAux

/-- **The remote tails**: the remote tails of `G_q(z)` and `G_{ρ+}(z)` are on the right and on the
left of `Υ = lineOfRays (G_{-ρ_ℓ}(x₂)) g₂`. -/
theorem Route.F447 (hF219 : Stmt.F219) (hF465 : Stmt.F465) (hF466 : Stmt.F466) (hF467 : Stmt.F467) :
    Stmt.F447 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF219 P hP hμ hQ hC hJ hO, hF465 P hP, hF466 P hP hμ hQ hC hJ hO,
    hF467 P hP hμ hQ hC hJ hO, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC] with ω h219 h465 h466 h467 hrays
  intro ρ hρ x₁ x₂ hlt z hz
  obtain ⟨hne, h466'⟩ := h466 ρ hρ x₁ x₂ hlt
  have hGp : ∀ x, O.Gp ρ ω x ∈ rays ω x := fun x =>
    (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)).2.2.1 x
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  have ha : C.G (-J.ρl) ω x₂ ∈ rays ω x₂ := hrays _ hnegl x₂
  have hb : O.Gp ρ ω x₂ ∈ rays ω x₂ := hGp x₂
  refine ⟨fun q hq hrq => ?_, ?_⟩
  · obtain ⟨hccw, hnca, hncb⟩ := h466' z hz q hq hrq
    exact ((h465 x₂ z _ _ _ ha hb hne (hrays q hq.1 z) hnca hncb).2.1).1 hccw
  · obtain ⟨hccw, hnca, hncb⟩ := h467 ρ hρ x₁ x₂ hlt z hz
    obtain ⟨k, rfl⟩ := hz
    exact ((h465 x₂ _ _ _ _ ha hb hne (hGp _) hnca hncb).2.2).1 hccw

/-- **The non-coalescence defect bound.** -/
theorem Route.F452 (hF450 : Stmt.F450) (hF451 : Stmt.F451) : Stmt.F452 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF450 P hP hμ hQ hC hJ hO, hF451 P hP hμ hQ hC hJ hO] with ω h450 h451
  intro ρ hρ x₁ x₂ hlt B₂ hB₂ z hz
  obtain ⟨hdef, hbound⟩ := h451 ρ hρ x₁ x₂ hlt B₂ hB₂ z hz
  have hz2 := h450 ρ hρ x₁ x₂ hlt B₂ hB₂ z hz
  refine ⟨?_, hbound⟩
  rw [hdef]
  linarith

end AhlbergHoffman.A2.PartF
