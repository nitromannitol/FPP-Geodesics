/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Tail
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# The non-coalescence bound: the Busemann inequality and the choice of `z`

* `Route.F450`: `ρ ∈ D_acc^+`, so `rightFilter` is a proper filter
  along which `B_q(z, x₂) → B_{ρ+}(z, x₂)`. For `q ∈ Q` close to `ρ` the geodesic `G_q(z)` meets `g₂[N, ∞)` at a
  vertex `w`; the Busemann function `B_q` is calibrated along `G_q(z)` and dominated by `T`, so
  `B_q(z, x₂) ≥ T(z, w) - T(x₂, w)`, which is within `ε` of `B₂(z, x₂)` for `N` large (Busemann limit along `g₂`).
* `Route.F454`: a ray of a metric configuration is injective and balls are finite,
  so `T(x₁, (g₁)_k) → ∞`; the second inequality follows from the bound on the detour excess, additivity of `B₂` and `|B₂| ≤ T`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- The Busemann cocycles of the canonical rays of the slope net are Busemann functions, almost surely and
simultaneously. -/
theorem ae_canon_net_isBusemann {P : Measure Config} {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x : Vertex, IsBusemann ω (C.G q ω x) (C.B q ω) := by
  rw [ae_ball_iff hQ.2.1]
  intro q hq
  exact (hC q (hQ.1 hq)).2

/-- If `ρ ∈ D_acc^+` then the approach `q ∈ Q ∩ J`, `r(q) ↓ r(ρ)` is a proper filter. -/
theorem rightFilter_neBot {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (h : ρ ∈ accRight μ D Q J) : (rightFilter μ Q J ρ).NeBot := by
  unfold rightFilter
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨t, ht, htU⟩ := Filter.mem_comap.1 hU
  obtain ⟨u, hu, hut⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 ht
  obtain ⟨q, hq, hq1, hq2⟩ := h.2.2 (u - Chart.r ρ) (sub_pos.2 hu)
  exact ⟨q, htU (hut ⟨hq1, by linarith⟩), hq⟩

/-- Along a ray `g` from `z`, a Busemann function satisfies `B(z, x) ≥ T(z, w) - T(x, w)` for a vertex `w` of the ray. -/
theorem sub_le_busemann_of_mem_range {ω : Config} {z : Vertex} {g : Ray} (hg : g ∈ rays ω z)
    {B : Vertex → Vertex → ℝ} (hB : IsBusemann ω g B) {w : Vertex} (hw : w ∈ Set.range g) (x : Vertex) :
    (passageTime ω z w : ℝ) - passageTime ω x w ≤ B z x := by
  obtain ⟨j, rfl⟩ := hw
  have hcal := R418.isBusemann_calibration hB hg.2 (Nat.zero_le j)
  rw [hg.1] at hcal
  have hadd := R418.isBusemann_add hB z (g j) x
  have habs := (abs_le.1 (R418.isBusemann_abs_le hB (g j) x)).1
  have hcomm := R418.passageTime_comm ω x (g j)
  linarith

/-- A ray of a metric configuration leaves every metric ball: `T(x, g k)` exceeds any bound for some `k`. -/
theorem exists_lt_passageTime_of_mem_rays {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {g : Ray}
    (hg : g ∈ rays ω x) (c : ℝ) : ∃ k : ℕ, c < (passageTime ω x (g k) : ℝ) := by
  have hinj : Function.Injective g := R418.isRay_injective_of_pos hω.1 hg.2
  have hfin : {k : ℕ | (passageTime ω x (g k) : ℝ) ≤ c}.Finite := (hω.2.1 x c).preimage hinj.injOn
  by_contra hno
  push Not at hno
  exact Set.infinite_univ (hfin.subset fun k _ => hno k)

end NonCoalescenceAux

/-- **The Busemann inequality**: `B₂(z, x₂) ≤ B_{ρ+}(z, x₂)` for the vertices `z` of `g₁`. -/
theorem Route.F450 (hF449 : Stmt.F449) (hF446 : Stmt.F446) : Stmt.F450 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF449 P hP hμ hQ hC hJ hO, hF446 P hP hμ hQ hC hJ hO, hO,
    NonCoalescenceAux.ae_canon_net_mem_rays hQ hC, NonCoalescenceAux.ae_canon_net_isBusemann hQ hC] with
    ω h449 h446 hOω hrays hbus
  intro ρ hρ x₁ x₂ hlt B₂ hB₂ z hz
  have hacc : ρ ∈ accRight μ (slopeSet P) Q J := (h446 ρ hρ x₁ x₂ hlt).2
  have hBt := (((hOω ρ hρ z x₂).1).1 hacc).2.1
  have hne := NonCoalescenceAux.rightFilter_neBot hacc
  have hQev : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q :=
    Filter.mem_inf_of_right (Filter.mem_principal.2 fun q hq => hq.1)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hB₂ z x₂).eventually (lt_mem_nhds (sub_lt_self (B₂ z x₂) hε2)))
  obtain ⟨q, ⟨w, hw, k, hk, hkw⟩, hq2, hq3⟩ :=
    ((h449 ρ hρ x₁ x₂ hlt z hz N).and
      ((hBt.eventually (gt_mem_nhds (lt_add_of_pos_right (O.Bp ρ ω z x₂) hε2))).and hQev)).exists
  have h1 := NonCoalescenceAux.sub_le_busemann_of_mem_range (hrays q hq3 z) (hbus q hq3 z) hw x₂
  have h2 := hN k hk
  rw [hkw] at h2
  linarith

/-- **The choice of `z`**: a vertex `z` of `g₁` far from `x₁` with `T(x₁, z) - B₂(x₂, z) ≤ 3 T(x₁, x₂)`. -/
theorem Route.F454 (hF452 : Stmt.F452) (hF219 : Stmt.F219) : Stmt.F454 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF452 P hP hμ hQ hC hJ hO, hF219 P hP hμ hQ hC hJ hO, ae_isMetricConfig P hP] with
    ω h452 h219 hω
  intro ρ hρ x₁ x₂ hlt B₂ hB₂ m Cm _
  have hg₁ : O.Gp ρ ω x₁ ∈ rays ω x₁ :=
    (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)).2.2.1 x₁
  obtain ⟨k, hk⟩ := NonCoalescenceAux.exists_lt_passageTime_of_mem_rays hω hg₁
    (Cm + 3 * (passageTime ω x₁ x₂ : ℝ) + 1)
  refine ⟨O.Gp ρ ω x₁ k, ⟨k, rfl⟩, hk, ?_⟩
  obtain ⟨hd, hb⟩ := h452 ρ hρ x₁ x₂ hlt B₂ hB₂ _ ⟨k, rfl⟩
  unfold bDefect at hd
  have hadd := R418.isBusemann_add hB₂ x₂ x₁ (O.Gp ρ ω x₁ k)
  have habs := (abs_le.1 (R418.isBusemann_abs_le hB₂ x₂ x₁)).1
  have hcomm := R418.passageTime_comm ω x₂ x₁
  linarith

end AhlbergHoffman.A2.PartF
