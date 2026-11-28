/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays.Origin

/-!
# Theorem `allrays`: all rays and all supports

`Allrays.allrays`: on one probability-one event, simultaneously at all lattice roots `x`, every ray
from `x` has a Busemann function uniformly asymptotic to a supporting functional `ρ`, with its
accumulation directions in `S_ρ`; and every supporting functional is realized by a ray from `x`.

The event is the countable intersection of: positive weights and unique geodesics; the shape
estimates; the sector theorem for every `ρ` in the reference family `Q`; the continuity lemma along the
chosen sequences for every `q ∈ Q`; and all lattice translates of these. The
argument at the origin is pathwise (`Allrays.linear_of_env`, `Allrays.realized_of_env`); other
roots follow by translation, and the supporting and directional claims come from the `rayb` lemma.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Allrays

open Trap Sector

variable {P : Measure Config} {μ : PlaneNorm}

/-- **Theorem `allrays`**: all rays and all supports. -/
theorem allrays [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
      (∀ g ∈ rays ω x, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
        dir g ⊆ contactArc μ ρ) ∧
      ∀ ρ, IsSupporting μ ρ → ∃ g ∈ rays ω x, BusemannLinearTo ω g ρ := by
  classical
  have hE := isStationaryExtension_self_of_assumptionA1 hP
  obtain ⟨Q, hQc, hQS, hQneg, hQnt, hQd⟩ := exists_family μ
  have hframe : ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ →
      ∃ F : Frame, ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u :=
    fun ρ hρ => geometry_frame hP hμ hsmooth hρ
  have : Nonempty Frame := ⟨Frame.std⟩
  choose! Fq hFq using hframe
  have hp : ∀ q : Plane →L[ℝ] ℝ, IsSupporting μ q → ∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ Q) ∧ Tendsto s atTop (𝓝 q) ∧ ∀ n, q (Fq q).e₂ < s n (Fq q).e₂ :=
    fun q hq => exists_seq_above hQd hsmooth hq (hFq q hq)
  have hm : ∀ q : Plane →L[ℝ] ℝ, IsSupporting μ q → ∃ s : ℕ → Plane →L[ℝ] ℝ,
      (∀ n, s n ∈ Q) ∧ Tendsto s atTop (𝓝 q) ∧ ∀ n, s n (Fq q).e₂ < q (Fq q).e₂ :=
    fun q hq => exists_seq_below hQd hsmooth hq (hFq q hq)
  choose! sp hsp using hp
  choose! sm hsm using hm
  have hsec : ∀ q : Plane →L[ℝ] ℝ, IsSupporting μ q → ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ,
      IsCoalescingRayFamily P envAct id G ∧ ∀ᵐ ω ∂P, IsSectorFamily μ q ω (G ω) :=
    fun q hq => sector hP hμ hsmooth hq
  choose! Gs hGs using hsec
  have hD : Data μ Q Fq sp sm :=
    { supp := hQS
      neg := hQneg
      nontriv := hQnt
      dense := hQd
      frame := fun ρ hρ => ⟨Fq ρ, hFq ρ hρ⟩
      frameQ := fun q hq => hFq q (hQS q hq)
      sp_mem := fun q hq => (hsp q (hQS q hq)).1
      sp_lim := fun q hq => (hsp q (hQS q hq)).2.1
      sp_gt := fun q hq => (hsp q (hQS q hq)).2.2
      sm_mem := fun q hq => (hsm q (hQS q hq)).1
      sm_lim := fun q hq => (hsm q (hQS q hq)).2.1
      sm_lt := fun q hq => (hsm q (hQS q hq)).2.2 }
  -- the countable event at the origin
  have hsecQ : ∀ᵐ ω ∂P, ∀ q ∈ Q, IsSectorFamily μ q ω (Gs q ω) :=
    (ae_ball_iff hQc).2 fun q hq => (hGs q (hQS q hq)).2
  have hcont : ∀ (s : (Plane →L[ℝ] ℝ) → ℕ → Plane →L[ℝ] ℝ),
      (∀ q ∈ Q, (∀ n, s q n ∈ Q) ∧ Tendsto (s q) atTop (𝓝 q)) →
      ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ k, ∀ᶠ n in atTop, ∀ i ≤ k, Gs (s q n) ω 0 i = Gs q ω 0 i := by
    intro s hs
    refine (ae_ball_iff hQc).2 fun q hq => ?_
    have := Continuity.continuity (P := P) (hs q hq).2 (hQS q hq)
      (fun n => hQS _ ((hs q hq).1 n)) (hGs q (hQS q hq)).2
      (fun n => (hGs _ (hQS _ ((hs q hq).1 n))).2)
    filter_upwards [this] with ω h k
    exact h 0 k
  have henv : ∀ᵐ ω ∂P, Env μ Q sp sm (fun q => Gs q ω) ω := by
    filter_upwards [ae_unique hP, ae_uniformShape_of_assumptionA1 hP hμ, hμ, hsecQ,
      hcont sp fun q hq => ⟨(hsp q (hQS q hq)).1, (hsp q (hQS q hq)).2.1⟩,
      hcont sm fun q hq => ⟨(hsm q (hQS q hq)).1, (hsm q (hQS q hq)).2.1⟩]
      with ω h1 h2 h3 h4 h5 h6
    exact ⟨h1.1, h1.2, h2, h3, h4, h5, h6⟩
  filter_upwards [hE.ae_forall_act henv, ae_unique hP, hμ] with ω hω hu0 hshape0 x
  have hx := hω x
  refine ⟨fun g hg => ?_, fun ρ hρ => ?_⟩
  · have hg' : (fun n => g n - x) ∈ rays (envAct x ω) 0 := by
      rw [mem_rays_envAct_iff]
      simpa using hg
    obtain ⟨ρ, hρ, hlin⟩ := linear_of_env hsmooth hD hx hg'
    have hlin' := busemannLinearTo_of_envAct hlin
    exact ⟨ρ, hρ, hlin', (rayb_supporting_direction ω μ hshape0 hg.2
      (isRay_injective_of_pos hu0.1 hg.2) hlin').2⟩
  · obtain ⟨h, hh, hlin⟩ := realized_of_env hsmooth hD hx hρ
    have e : (fun n => (fun n => h n + x) n - x) = h := funext fun n => by simp
    refine ⟨fun n => h n + x, ?_, busemannLinearTo_of_envAct (x := x) (by rw [e]; exact hlin)⟩
    have := (mem_rays_envAct_iff x ω 0 h).1 hh
    simpa using this

end AhlbergHoffman.R418.Allrays
