/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Cone-separated monotonicity and the bad-slope case

* `Route.F255`: the fork lemma gives the common vertex `v` of `G_{q₁}(y)` and `G_{q₂}(x)`;
  the canonical rays are geodesic rays whose Busemann functions are `C.B q` (almost surely, simultaneously over the
  countable net `Q`), so the defect identity gives the identity and the signs of the two defects.
* `Route.F256`: on `D_bad ∩ int J` (countable) the one-sided objects are the
  canonical ones, `G_r(x)` is a geodesic ray whose Busemann function is `B_r`, hence calibrated, so the defect
  `T(x, G_r(x)_k) - B_r(x, G_r(x)_k)` vanishes.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeMonotoneAux

/-- The bad slopes lie in the slope set. -/
theorem badSlopes_subset_slopeSet {μ : PlaneNorm} {D Q : Set Slope} (hQ : Q ⊆ D) : badSlopes μ D Q ⊆ D := by
  rintro r ((⟨h, -⟩ | ⟨h, -⟩) | h)
  · exact h
  · exact h
  · exact hQ h

/-- The defect of the Busemann function of a ray vanishes at the vertices of the ray (calibration). -/
theorem bDefect_eq_zero_of_isBusemann {ω : Config} {g : Ray} {b : Vertex → Vertex → ℝ} {x : Vertex}
    (hg : g ∈ rays ω x) (hb : IsBusemann ω g b) (k : ℕ) : bDefect ω b x (g k) = 0 := by
  have h := R418.isBusemann_calibration hb hg.2 (Nat.zero_le k)
  rw [hg.1] at h
  unfold bDefect
  rw [h]
  ring

end ConeMonotoneAux

/-- **Cone-separated monotonicity.** -/
theorem Route.F255 (hF253 : Stmt.F253) (hF254 : Stmt.F254) : Stmt.F255 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  filter_upwards [NonCoalescenceAux.ae_canon_net_mem_rays hQ hC, NonCoalescenceAux.ae_canon_net_isBusemann hQ hC,
    hF253 P hP hμ hQ hC hJ] with ω hrays hbus h253
  intro H₀ hH₀ x y hy hℓ hHx hHy q₁ hq₁ q₂ hq₂ hr
  obtain ⟨v, hv1, hv2, hv3, hv4, hv5⟩ := h253 H₀ hH₀ x y hy hℓ hHx hHy q₁ hq₁ q₂ hq₂ hr
  obtain ⟨h1, h2, h3⟩ := hF254 (hrays q₂ hq₂.1 x) (hrays q₁ hq₁.1 y) (hbus q₂ hq₂.1 x) (hbus q₁ hq₁.1 y) hv2 hv1
  exact ⟨v, hv1, hv2, hv3, hv4, hv5, h1, by rw [h1]; exact add_nonneg h2 h3⟩

/-- **The bad-slope case** of the jump lower defect. -/
theorem Route.F256 (hF134 : Stmt.F134) (hF218 : Stmt.F218) : Stmt.F256 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hcount : (badSlopes μ (slopeSet P) Q ∩ J.int μ).Countable :=
    ((hF134 P hP hμ hQ).2.2.2).mono Set.inter_subset_left
  have hbus : ∀ᵐ ω ∂P, ∀ r ∈ badSlopes μ (slopeSet P) Q ∩ J.int μ, ∀ x : Vertex,
      C.G r ω x ∈ rays ω x ∧ IsBusemann ω (C.G r ω x) (C.B r ω) := by
    rw [ae_ball_iff hcount]
    intro r hr
    have hrD := ConeMonotoneAux.badSlopes_subset_slopeSet hQ.1 hr.1
    filter_upwards [(hC r hrD).1.1.2.1, (hC r hrD).2] with ω h1 h2 x
    exact ⟨h1 x, h2 x⟩
  filter_upwards [hF218 P hP hμ hQ hC hJ hO, hbus] with ω h218 hb
  intro r hr x y
  have hBm : O.Bm r ω = C.B r ω := funext fun a => funext fun b => (h218 r hr a b).2.2.2.1
  have hBp : O.Bp r ω = C.B r ω := funext fun a => funext fun b => (h218 r hr a b).2.2.1
  refine ⟨by rw [hBp, hBm], fun k => ?_, fun k => ?_⟩
  · rw [hBm, (h218 r hr x x).1]
    exact ConeMonotoneAux.bDefect_eq_zero_of_isBusemann (hb r hr x).1 (hb r hr x).2 k
  · rw [hBp, (h218 r hr y y).2.1]
    exact ConeMonotoneAux.bDefect_eq_zero_of_isBusemann (hb r hr y).1 (hb r hr y).2 k

end AhlbergHoffman.A2.PartF
