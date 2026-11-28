/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.ConeMonotone.ConeMonotoneDefect
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Final
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMaxOrder

/-!
# The jump lower defect

`Route.F258`. The first vertices `z⁺` of `G_{ρ+}(x)` and `z⁻` of `G_{ρ-}(y)` exist since both rays
are Busemann linear to `ρ ∈ J`, hence lie in the upper cones, and rise to infinity.
For `ρ ∈ D_bad` the claim is the bad-slope case. Otherwise `ρ ∈ D_acc^- ∩ D_acc^+`: prefix stabilization makes
`z⁺` the first vertex of `G_{q₂}(x)` and `z⁻` the first vertex of `G_{q₁}(y)` for `q₁ < ρ < q₂` close to `ρ`; the common vertex
`v` of the fork lemma lies at height `≥ c` on both, so by monotonicity of the defects along the rays both defects at `z^±` are at most
`B_{q₂}(x, y) - B_{q₁}(x, y)`. Let `q₂ ↓ ρ`, then `q₁ ↑ ρ` (the spec `IsOneSided`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The jump lower defect.** -/
theorem Route.F258 (hF255 : Stmt.F255) (hF257 : Stmt.F257) (hF256 : Stmt.F256) (hF213 : Stmt.F213)
    (hF238 : Stmt.F238) (hF220 : Stmt.F220) (hF219 : Stmt.F219) : Stmt.F258 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have h213 := hF213 P hP hμ hQ hJ.isChartArc
  filter_upwards [ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    NonCoalescenceAux.ae_canon_net_isBusemann hQ hC, hF255 P hP hμ hQ hC hJ, hF256 P hP hμ hQ hC hJ hO,
    hF257 P hP hμ hQ hC hJ hO, hF238 P hP hμ hQ hC hJ, hF220 P hP hμ hQ hC hJ hO,
    hF219 P hP hμ hQ hC hJ hO, hO] with
    ω hω hrays hbus h255 h256 h257 h238 h220 h219 hone
  intro H₀ hH₀ x y hy hℓ hHx hHy ρ hρ
  generalize hc : (1 / 2 : ℝ) * sJ * ((y.1 : ℝ) - x.1) - H₀ = c
  have hρarc : ρ ∈ slopeSet P ∩ J.arc μ := ⟨hρ.1, Chart.int_subset_arc μ J hρ.2⟩
  -- the first vertices exist
  obtain ⟨z₁, hz₁⟩ : ∃ z, IsFirstVertexAbove (O.Gp ρ ω x) x c z := by
    have hl := (h220 ρ hρ x).1.1
    exact ConeMonotoneAux.exists_isFirstVertexAbove_of_cone hω hl.1
      (h238 x H₀ hHx _ hl.1 ρ hρarc hl.2) c
  obtain ⟨z₂, hz₂⟩ : ∃ z, IsFirstVertexAbove (O.Gm ρ ω y) y c z := by
    have hl := (h220 ρ hρ y).2.1
    exact ConeMonotoneAux.exists_isFirstVertexAbove_of_cone hω hl.1
      (h238 y H₀ hHy _ hl.1 ρ hρarc hl.2) c
  have hdomBm : IsDominated ω (O.Bm ρ ω) := (h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.1
  have hnn : 0 ≤ bDefect ω (O.Bm ρ ω) x z₁ :=
    sub_nonneg.2 ((le_abs_self _).trans (hdomBm x z₁))
  refine ⟨z₁, z₂, hz₁, hz₂, ?_, le_max_of_le_left hnn⟩
  by_cases hbad : ρ ∈ badSlopes μ (slopeSet P) Q
  · -- the bad-slope case
    obtain ⟨hB, hd1, hd2⟩ := h256 ρ ⟨hbad, hρ.2⟩ x y
    have e1 : bDefect ω (O.Bm ρ ω) x z₁ = 0 := by
      obtain ⟨k, hk, -, -⟩ := hz₁
      rw [← hk]
      exact hd1 k
    have e2 : bDefect ω (O.Bp ρ ω) y z₂ = 0 := by
      obtain ⟨k, hk, -, -⟩ := hz₂
      rw [← hk]
      exact hd2 k
    rw [e1, e2, hB, sub_self, max_self]
  · -- ρ is accumulated from both sides
    obtain ⟨haccL, haccR⟩ := h213.1 ⟨⟨hρ.1, hbad⟩, hρ.2⟩
    have := OneSidedLimitsAux.minMax_leftFilter_neBot haccL
    have := OneSidedLimitsAux.minMax_rightFilter_neBot haccR
    obtain ⟨δ₁, hδ₁, hwR⟩ := (h257 ρ hρ x c z₁).1 haccR hz₁
    obtain ⟨δ₂, hδ₂, hwL⟩ := (h257 ρ hρ y c z₂).2 haccL hz₂
    have tR : ∀ a b : Vertex, Tendsto (fun q => C.B q ω a b) (rightFilter μ Q J ρ) (𝓝 (O.Bp ρ ω a b)) :=
      fun a b => ((hone ρ hρ a b).1.1 haccR).2.1
    have tL : ∀ a b : Vertex, Tendsto (fun q => C.B q ω a b) (leftFilter μ Q J ρ) (𝓝 (O.Bm ρ ω a b)) :=
      fun a b => ((hone ρ hρ a b).2.1 haccL).2.1
    -- first limit: `q₂ ↓ ρ` for a fixed `q₁` to the left of `ρ`
    have hstep : ∀ q₁ ∈ Q ∩ J.arc μ, Chart.r ρ - δ₂ < Chart.r q₁ → Chart.r q₁ < Chart.r ρ →
        bDefect ω (C.B q₁ ω) x z₁ ≤ O.Bp ρ ω x y - C.B q₁ ω x y ∧
          bDefect ω (O.Bp ρ ω) y z₂ ≤ O.Bp ρ ω x y - C.B q₁ ω x y := by
      intro q₁ hq₁ h1 h2
      have hpair : ∀ᶠ q₂ in rightFilter μ Q J ρ,
          bDefect ω (C.B q₁ ω) x z₁ ≤ C.B q₂ ω x y - C.B q₁ ω x y ∧
            bDefect ω (C.B q₂ ω) y z₂ ≤ C.B q₂ ω x y - C.B q₁ ω x y := by
        filter_upwards [ConeMonotoneAux.eventually_right_window (μ := μ) (Q := Q) (J := J) ρ hδ₁] with
          q₂ hq₂
        obtain ⟨hq₂Q, h3, h4⟩ := hq₂
        obtain ⟨v, hv1, hv2, -, -, hvc, hid, -⟩ :=
          h255 H₀ hH₀ x y hy hℓ hHx hHy q₁ hq₁ q₂ hq₂Q (h2.trans h3)
        rw [hc] at hvc
        exact ConeMonotoneAux.pair_defect_le (hrays q₂ hq₂Q.1 x) (hrays q₁ hq₁.1 y) (hbus q₂ hq₂Q.1 x)
          (hbus q₁ hq₁.1 y) hv1 hv2 hvc hy hid (hwR q₂ hq₂Q h3 h4) (hwL q₁ hq₁ h1 h2)
      have hlim : Tendsto (fun q₂ => C.B q₂ ω x y - C.B q₁ ω x y) (rightFilter μ Q J ρ)
          (𝓝 (O.Bp ρ ω x y - C.B q₁ ω x y)) := (tR x y).sub_const _
      exact ⟨ge_of_tendsto hlim (hpair.mono fun q h => h.1),
        le_of_tendsto_of_tendsto
          (ConeMonotoneAux.tendsto_bDefect (b := fun q => C.B q ω) (tR y z₂)) hlim
          (hpair.mono fun q h => h.2)⟩
    -- second limit: `q₁ ↑ ρ`
    have hall : ∀ᶠ q₁ in leftFilter μ Q J ρ,
        bDefect ω (C.B q₁ ω) x z₁ ≤ O.Bp ρ ω x y - C.B q₁ ω x y ∧
          bDefect ω (O.Bp ρ ω) y z₂ ≤ O.Bp ρ ω x y - C.B q₁ ω x y := by
      filter_upwards [ConeMonotoneAux.eventually_left_window (μ := μ) (Q := Q) (J := J) ρ hδ₂] with q₁ hq₁
      exact hstep q₁ hq₁.1 hq₁.2.1 hq₁.2.2
    have hlim : Tendsto (fun q₁ => O.Bp ρ ω x y - C.B q₁ ω x y) (leftFilter μ Q J ρ)
        (𝓝 (O.Bp ρ ω x y - O.Bm ρ ω x y)) := (tL x y).const_sub _
    exact max_le
      (le_of_tendsto_of_tendsto
        (ConeMonotoneAux.tendsto_bDefect (b := fun q => C.B q ω) (tL x z₁)) hlim
        (hall.mono fun q h => h.1))
      (ge_of_tendsto hlim (hall.mono fun q h => h.2))

end AhlbergHoffman.A2.PartF
