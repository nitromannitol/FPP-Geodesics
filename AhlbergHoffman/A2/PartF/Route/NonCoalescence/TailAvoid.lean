/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Tail

/-!
# The non-coalescence bound: the approximating geodesics avoid `Υ`'s incoming ray and the box

`Route.F469`: let `F` be the finite set `g₂[0, M] ∪ (Q^+(z, H_J(z)) ∩ Q^-(x₂, H_J(x₂)))` (finite by the cone intersection statement and the finiteness of the
cone heights), and `L` the bound on the visiting indices for `z` and `F`. The remote tail of `G_{ρ+}(z)` lies in `L(Υ)`, so
there is `k > L` with `u = G_{ρ+}(z)_k ∈ L(Υ)`. Since `ρ ∈ D_acc^+`, `G_q(z) → G_{ρ+}(z)` in prefix along
`rightFilter`, so `G_q(z)_k = u` eventually. For `j ≥ k > L` the vertex `G_q(z)_j` is not in `F`; it lies in
`Q^+(z, H_J(z))` while `G_{-ρ_ℓ}(x₂) ⊆ Q^-(x₂, H_J(x₂))`, so it is not on `G_{-ρ_ℓ}(x₂)` and not on `g₂[0, M]`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- A finite cone height (nonnegative, below `⊤`) is bounded by a real number. -/
theorem exists_real_coneHeight_le {C : Canon} {J : Chart} {ω : Config} {z : Vertex}
    (h : 0 ≤ coneHeight C J ω z ∧ coneHeight C J ω z < ⊤) : ∃ H : ℝ, coneHeight C J ω z ≤ (H : EReal) :=
  ⟨(coneHeight C J ω z).toReal, (EReal.coe_toReal h.2.ne (lt_of_lt_of_le EReal.bot_lt_zero h.1).ne').ge⟩

/-- Prefix convergence along a filter gives eventual equality of every fixed coordinate. -/
theorem eventually_eq_of_tendsto_ray {ι : Type*} {l : Filter ι} {f : ι → Ray} {g : Ray}
    (h : Tendsto f l (𝓝 g)) (k : ℕ) : ∀ᶠ i in l, f i k = g k := by
  have hk : Tendsto (fun i => f i k) l (𝓝 (g k)) := (continuous_apply k).continuousAt.tendsto.comp h
  exact hk.eventually_mem ((isOpen_discrete {g k}).mem_nhds (Set.mem_singleton _))

end NonCoalescenceAux

/-- **Avoidance**: the approximating geodesics `G_q(z)` avoid `G_{-ρ_ℓ}(x₂)` and `g₂[0, M]`
after a vertex `u = G_{ρ+}(z)_k` of `L(Υ)`. -/
theorem Route.F469 (hF232 : Stmt.F232) (hF238 : Stmt.F238) (hF239 : Stmt.F239) (hF446 : Stmt.F446)
    (hF447 : Stmt.F447) (hF448 : Stmt.F448) (hF468 : Stmt.F468) : Stmt.F469 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF232 P hP hμ hQ hC hJ, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ,
    hF446 P hP hμ hQ hC hJ hO, hF447 P hP hμ hQ hC hJ hO, hF468 P hP, hO,
    NonCoalescenceAux.ae_canon_net hQ hC, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC] with
    ω h232 h238 h239 h446 h447 h468 hO' hnet hrays
  intro ρ hρ x₁ x₂ hlt z hz M
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  obtain ⟨H₁, hH₁⟩ := NonCoalescenceAux.exists_real_coneHeight_le (h232 z)
  obtain ⟨H₂, hH₂⟩ := NonCoalescenceAux.exists_real_coneHeight_le (h232 x₂)
  set F : Set Vertex := (O.Gp ρ ω x₂ '' Set.Iic M) ∪ (Qplus z H₁ ∩ Qminus x₂ H₂) with hF
  have hFfin : F.Finite := (Set.finite_Iic M).image _ |>.union (hF448 z x₂ H₁ H₂)
  obtain ⟨L, hL⟩ := h468 z F hFfin
  obtain ⟨k, hkL, hkleft⟩ := ((eventually_gt_atTop L).and (h447 ρ hρ x₁ x₂ hlt z hz).2).exists
  refine ⟨k, hkleft, ?_⟩
  have hacc := (hO' ρ hρ z z).1.1 (h446 ρ hρ x₁ x₂ hlt).2
  have h1 : ∀ᶠ q in rightFilter μ Q J ρ, Chart.r ρ < Chart.r q :=
    (tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin
  have h2 : ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2, NonCoalescenceAux.eventually_eq_of_tendsto_ray hacc.1 k] with q _ hq hqk
  refine ⟨hqk, fun j hj => ⟨?_, fun i hi hEq => ?_⟩⟩
  · rintro ⟨m, hm⟩
    have hup : C.G q ω z j ∈ Qplus z H₁ :=
      h238 z H₁ hH₁ (C.G q ω z) (hrays q hq.1 z) q ⟨hQ.1 hq.1, hq.2⟩ ((hnet q hq.1).2 z) j
    have hdown : C.G (-J.ρl) ω x₂ m ∈ Qminus x₂ H₂ :=
      h239 x₂ H₂ hH₂ (C.G (-J.ρl) ω x₂) (hrays _ hnegl x₂) (-J.ρl) (hQ.1 hnegl)
        (by rw [neg_neg]; exact ⟨hJ.2.2.2.1, Or.inl rfl⟩) ((hnet _ hnegl).2 x₂) m
    exact hL (C.G q ω z) (hrays q hq.1 z) j (lt_of_lt_of_le hkL hj) (Or.inr ⟨hup, hm ▸ hdown⟩)
  · exact hL (C.G q ω z) (hrays q hq.1 z) j (lt_of_lt_of_le hkL hj) (Or.inl ⟨i, hi, hEq.symm⟩)

end AhlbergHoffman.A2.PartF
