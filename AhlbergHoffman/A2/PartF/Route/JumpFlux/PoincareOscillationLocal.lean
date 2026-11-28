/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareIsolation

/-! # Local bounds for the oscillation formula -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
namespace JumpFluxAux
open PartB.CornerFlux OneSidedLimitsAux

theorem rightFilter_eq_bot_of_not_acc {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ D ∩ J.int μ) (ha : ρ ∉ accRight μ D Q J) : rightFilter μ Q J ρ = ⊥ := by
  have hn : ¬ ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε :=
    fun h => ha ⟨hρ.1, hρ.2, h⟩
  push Not at hn
  obtain ⟨ε, hε, hn⟩ := hn
  apply Filter.empty_mem_iff_bot.mp
  apply (((nhdsGT_basis (Chart.r ρ)).comap Chart.r).inf_principal (Q ∩ J.arc μ)).mem_iff.mpr
  refine ⟨Chart.r ρ + ε, by linarith, ?_⟩
  intro q hq
  exact (not_lt_of_ge (hn q hq.2 hq.1.1)) hq.1.2

theorem leftFilter_eq_bot_of_not_acc {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    (hρ : ρ ∈ D ∩ J.int μ) (ha : ρ ∉ accLeft μ D Q J) : leftFilter μ Q J ρ = ⊥ := by
  have hn : ¬ ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ :=
    fun h => ha ⟨hρ.1, hρ.2, h⟩
  push Not at hn
  obtain ⟨ε, hε, hn⟩ := hn
  apply Filter.empty_mem_iff_bot.mp
  apply (((nhdsLT_basis (Chart.r ρ)).comap Chart.r).inf_principal (Q ∩ J.arc μ)).mem_iff.mpr
  refine ⟨Chart.r ρ - ε, by linarith, ?_⟩
  intro q hq
  exact (not_lt_of_ge (hn q hq.2 hq.1.1)) hq.1.2

theorem abs_sub_le_of_near_two {u v a b ε : ℝ}
    (hu : |u - a| < ε ∨ |u - b| < ε) (hv : |v - a| < ε ∨ |v - b| < ε) :
    |u - v| ≤ |a - b| + 2 * ε := by
  have h (u v a b : ℝ) : |u - v| ≤ |u - a| + |a - b| + |v - b| := by
    calc |u - v| ≤ |u - a| + |a - v| := abs_sub_le _ _ _
      _ ≤ |u - a| + (|a - b| + |b - v|) := by linarith [abs_sub_le a b v]
      _ = _ := by rw [abs_sub_comm b v]; ring
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · have hh := h u v a a
    have hab := abs_nonneg (a - b)
    simp only [sub_self, abs_zero, add_zero] at hh
    linarith
  · linarith [h u v a b]
  · have hh := h u v b a
    rw [abs_sub_comm b a] at hh
    linarith
  · have hh := h u v b b
    have hab := abs_nonneg (a - b)
    simp only [sub_self, abs_zero, add_zero] at hh
    linarith

theorem nearby_canonical_pair_bound {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    {J : Chart} {C : Canon} {O : OneSided} {ω : Config} {ρ : Slope} {x y : Vertex}
    (hρ : ρ ∈ slopeSet P ∩ J.int μ)
    (hinj : InjOn Chart.r (J.arc μ))
    (hside : OneSideSpec C (ρ ∈ accRight μ (slopeSet P) Q J) (rightFilter μ Q J ρ)
      ρ ω x y (O.Gp ρ ω x) (O.Gnp ρ ω x) (O.Bp ρ ω x y) (O.Bnp ρ ω x y) ∧
      OneSideSpec C (ρ ∈ accLeft μ (slopeSet P) Q J) (leftFilter μ Q J ρ)
        ρ ω x y (O.Gm ρ ω x) (O.Gnm ρ ω x) (O.Bm ρ ω x y) (O.Bnm ρ ω x y))
    (heq : ρ ∈ Q → O.Bp ρ ω x y = C.B ρ ω x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l u : ℝ, l < Chart.r ρ ∧ Chart.r ρ < u ∧
      ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ,
        l < Chart.r q₁ → Chart.r q₁ < u → l < Chart.r q₂ → Chart.r q₂ < u →
          |C.B q₂ ω x y - C.B q₁ ω x y| ≤ |O.Bp ρ ω x y - O.Bm ρ ω x y| + ε := by
  have hp : Tendsto (fun q => C.B q ω x y) (rightFilter μ Q J ρ) (𝓝 (O.Bp ρ ω x y)) := by
    by_cases ha : ρ ∈ accRight μ (slopeSet P) Q J
    · exact (hside.1.1 ha).2.1
    · rw [rightFilter_eq_bot_of_not_acc hρ ha]
      exact tendsto_bot
  have hm : Tendsto (fun q => C.B q ω x y) (leftFilter μ Q J ρ) (𝓝 (O.Bm ρ ω x y)) := by
    by_cases ha : ρ ∈ accLeft μ (slopeSet P) Q J
    · exact (hside.2.1 ha).2.1
    · rw [leftFilter_eq_bot_of_not_acc hρ ha]
      exact tendsto_bot
  obtain ⟨l, hl, hleft⟩ := left_limit_interval (by linarith : 0 < ε / 2) hm
  obtain ⟨u, hu, hright⟩ := right_limit_interval (by linarith : 0 < ε / 2) hp
  have hnear (q : Slope) (hq : q ∈ Q ∩ J.arc μ) (hlo : l < Chart.r q) (hhi : Chart.r q < u) :
      |C.B q ω x y - O.Bp ρ ω x y| < ε / 2 ∨ |C.B q ω x y - O.Bm ρ ω x y| < ε / 2 := by
    rcases lt_trichotomy (Chart.r q) (Chart.r ρ) with h | h | h
    · exact Or.inr (hleft q hq hlo h)
    · have hqρ := hinj hq.2 (J.int_subset_arc μ hρ.2) h
      subst q
      left
      rw [heq hq.1, sub_self, abs_zero]
      linarith
    · exact Or.inl (hright q hq h hhi)
  refine ⟨l, u, hl, hu, fun q₁ hq₁ q₂ hq₂ hl₁ hu₁ hl₂ hu₂ => ?_⟩
  have hh := abs_sub_le_of_near_two (hnear q₂ hq₂ hl₂ hu₂) (hnear q₁ hq₁ hl₁ hu₁)
  linarith

end JumpFluxAux
end AhlbergHoffman.A2.PartF
