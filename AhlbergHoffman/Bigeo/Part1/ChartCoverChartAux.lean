/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ChartCoverBuildAux

/-!
# Countable chart cover: the chart around a label and the countable family (P1-24)
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem exists_chart_at (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀) (ρ : Plane →L[ℝ] ℝ)
    (hρ : IsSupporting μ ρ) (hρD : ρ ∉ D₀) :
    ∃ J : Chart μ D₀, J.F ∈ fourFrames ∧ ρ ∈ J.interior := by
  obtain ⟨d, hdm⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hρ
  have hsub : (contactArc μ ρ).Subsingleton := by
    by_contra h
    exact hρD (hD₀.2.2.2.1 ρ hρ (Set.not_subsingleton_iff.1 h))
  have hd1 : contactArc μ ρ = {d} := hsub.eq_singleton_of_mem hdm
  have hdn : ‖d‖ = 1 := hdm.1
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hdn
  obtain ⟨F, hF, hβ⟩ := exists_fourFrames_pos hd0
  set β := inner ℝ F.e₂ d with hβdef
  have hε₀ : 0 < min (β / 4) 1 := lt_min (by positivity) one_pos
  obtain ⟨δ₀, hδ₀, hnear⟩ := contactArc_singleton_eps μ ρ d hd1 _ hε₀
  obtain ⟨η, hη, hB⟩ := norm_sub_lt_of_r_close μ F ρ hρ d hd1 hβ hδ₀
  have he := frame_orth_swap F
  have hH : ∀ u ∈ Convex.contactArc μ.1 ρ, 0 < inner ℝ F.e₂ u := fun u hu => by
    have : u ∈ contactArc μ ρ := hu
    rw [hd1, mem_singleton_iff] at this
    rw [this]; exact hβ
  obtain ⟨-, -, -, ρp, hps, hplim, hpgt, -, -⟩ :=
    Convex.exists_seq_from_above (μ := μ.1) μ.2 hd he hρ hH
  obtain ⟨-, -, -, ρm, hms, hmlim, hmlt, -, -⟩ :=
    Convex.exists_seq_from_below (μ := μ.1) μ.2 hd he hρ hH
  obtain ⟨qr, hqrD, hqrn, hqr1, hqr2⟩ := exists_D0_above μ D₀ hD₀ F ρ ρp hps hplim hpgt hδ₀ hη
  obtain ⟨ql, hqlD, hqln, hql1, hql2⟩ := exists_D0_below μ D₀ hD₀ F ρ ρm hms hmlim hmlt hδ₀ hη
  -- labels near `ρ` are in the upper arc
  have hup : ∀ σ : Plane →L[ℝ] ℝ, IsSupporting μ σ → ‖σ - ρ‖ < δ₀ → σ ∈ upperDual μ F := by
    intro σ hσ hσn
    obtain ⟨v, hv⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hσ
    have hv' : v ∈ contactArc μ σ := hv
    refine ⟨hσ, v, hv', ?_⟩
    have := (cone_of_near F hdn hβ (hnear σ hσn v hv')).1
    linarith
  have hqlU := hup ql (hD₀.2.1 ql hqlD) hqln
  have hqrU := hup qr (hD₀.2.1 qr hqrD) hqrn
  refine ⟨⟨F, ql, qr, β / 2, β / 16, hqlD, hqrD, hqlU, hqrU, by linarith, by positivity,
    by positivity, ?_⟩, hF, ?_⟩
  · intro σ hσ v hv
    obtain ⟨hσU, h1, h2⟩ := hσ
    have hσs := hσU.1
    have hn : ‖σ - ρ‖ < δ₀ := hB σ hσs (by obtain ⟨d', hd'1, hd'2⟩ := hσU.2; exact ⟨d', hd'1, hd'2⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact cone_of_near F hdn hβ (hnear σ hn v hv)
  · refine ⟨⟨⟨hρ, d, hd1 ▸ mem_singleton d, hβ⟩, by linarith, by linarith⟩, ?_, ?_⟩
    · exact hql2
    · exact hqr1

theorem exists_chart_cover_of_smooth (μ : PlaneNorm)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) (D₀ : Set (Plane →L[ℝ] ℝ))
    (hD₀ : IsChartBase μ D₀) :
    ∃ C : Set (Chart μ D₀), C.Countable ∧
      ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ → ρ ∉ D₀ → ∃ J ∈ C, ρ ∈ J.interior := by
  classical
  let S : Set (R418.Frame × (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) :=
    {x | x ∈ fourFrames ×ˢ (D₀ ×ˢ D₀) ∧
      ∃ J : Chart μ D₀, J.F = x.1 ∧ J.ρl = x.2.1 ∧ J.ρr = x.2.2}
  have hS : S.Countable :=
    ((fourFrames_countable.prod (hD₀.1.prod hD₀.1))).mono fun x hx => hx.1
  let f : S → Chart μ D₀ := fun x => x.2.2.choose
  refine ⟨range f, haveI := hS.to_subtype; Set.countable_range f, fun ρ hρ hρD => ?_⟩
  obtain ⟨J, hF, hJ⟩ := exists_chart_at μ hd D₀ hD₀ ρ hρ hρD
  have hx : (J.F, J.ρl, J.ρr) ∈ S :=
    ⟨⟨hF, J.ρl_mem, J.ρr_mem⟩, J, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := (⟨(J.F, J.ρl, J.ρr), hx⟩ : S).2.2.choose_spec
  refine ⟨f ⟨(J.F, J.ρl, J.ρr), hx⟩, ⟨_, rfl⟩, ?_⟩
  have e : (f ⟨(J.F, J.ρl, J.ρr), hx⟩).interior = J.interior := by
    simp only [Chart.interior, Chart.arc, Chart.r, f, h1, h2, h3]
  rw [e]
  exact hJ

end AhlbergHoffman.Bigeo.Part1
