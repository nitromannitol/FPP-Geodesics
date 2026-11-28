/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.TailAvoid
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.Infra.RayGlue

/-!
# The non-coalescence bound: the approximating geodesics meet `g₂` far out

`Route.F449`: the avoidance statement gives `k` with `u = G_{ρ+}(z)_k ∈ L(Υ)` and, along `rightFilter`, `G_q(z)_k = u` and `G_q(z)_j` off
`G_{-ρ_ℓ}(x₂) ∪ g₂[0, M]` for `j ≥ k`. For `q ∈ Q ∩ J` with `r(q) > r(ρ)` (eventually along `rightFilter`), the statement on the remote tails gives
`j ≥ k` with `G_q(z)_j ∈ R(Υ)`. The segment `G_q(z)[k, j]` is a lattice walk (`seqWalk`; `G_q(z)` is a planar ray on the
metric configuration) from `u ∈ L(Υ)` to a vertex of `R(Υ)` avoiding `G_{-ρ_ℓ}(x₂) ∪ g₂[0, M]`, so by Jordan separation
(with `a = G_{-ρ_ℓ}(x₂)`, `b = g₂`, `a ≠ b` by the end order) it has a vertex `g₂(n)` with `n ≥ M`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- **The approximating geodesics `G_q(z)` meet `g₂[M, ∞)`.** -/
theorem Route.F449 (hF219 : Stmt.F219) (hF447 : Stmt.F447) (hF466 : Stmt.F466) (hF469 : Stmt.F469)
    (hF470 : Stmt.F470) : Stmt.F449 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJ hO, hF447 P hP hμ hQ hC hJ hO,
    hF466 P hP hμ hQ hC hJ hO, hF469 P hP hμ hQ hC hJ hO, hF470 P hP,
    NonCoalescenceAux.ae_canon_net_mem_rays hQ hC] with ω hω h219 h447 h466 h469 h470 hrays
  intro ρ hρ x₁ x₂ hlt z hz M
  obtain ⟨k, hleft, hev⟩ := h469 ρ hρ x₁ x₂ hlt z hz M
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  have ha : C.G (-J.ρl) ω x₂ ∈ rays ω x₂ := hrays _ hnegl x₂
  have hb : O.Gp ρ ω x₂ ∈ rays ω x₂ :=
    (h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (Set.mem_insert _ _)).2.2.1 x₂
  have hne := (h466 ρ hρ x₁ x₂ hlt).1
  have h1 : ∀ᶠ q in rightFilter μ Q J ρ, Chart.r ρ < Chart.r q :=
    (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
  have h2 : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [hev, h1, h2] with q ⟨hqk, havoid⟩ hrq hq
  have hqray : C.G q ω z ∈ rays ω z := hrays q hq.1 z
  obtain ⟨j, hjk, hjright⟩ :=
    ((eventually_ge_atTop k).and ((h447 ρ hρ x₁ x₂ hlt z hz).1 q hq hrq)).exists
  have hadj := (Glue.isRay_planar hω.1 hqray.2).adj
  obtain ⟨y, hy, n, hn, hbn⟩ := h470 x₂ _ _ ha hb hne M _ _
    ((Planar.seqWalk (C.G q ω z) hadj k (j - k)).copy rfl (by rw [Nat.add_sub_cancel' hjk]))
    (by rwa [hqk]) hjright (fun y hy => by
      rw [SimpleGraph.Walk.support_copy, Planar.mem_support_seqWalk_iff] at hy
      obtain ⟨i, -, rfl⟩ := hy
      exact havoid (k + i) (Nat.le_add_right k i))
  rw [SimpleGraph.Walk.support_copy, Planar.mem_support_seqWalk_iff] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact ⟨_, ⟨k + i, rfl⟩, n, hn, hbn⟩

end AhlbergHoffman.A2.PartF
