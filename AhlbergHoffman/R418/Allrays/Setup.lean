/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Squeeze

/-!
# Theorem `allrays`: the deterministic reference family

* `Allrays.exists_family`: a countable set `Q` of supporting functionals, dense among all supports,
  closed under negation, and containing every support with a nontrivial contact arc (countable by
  the `geometry` lemma). Negation gives the reference rays of the opposite half-plane used to cut the
  circular order.
* `Allrays.exists_seq_above`, `Allrays.exists_seq_below`: in a frame whose half-plane contains
  `S_ρ`, sequences in `Q` converging to `ρ` strictly from above and from below (`ρ e₂ < qₙ e₂`,
  resp. `>`).
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Allrays

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ}

theorem isSupporting_neg (h : IsSupporting μ ρ) : IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := h
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp1, by simp [hp2], fun q hq => ?_⟩
  have := hp3 (-q) (by rwa [map_neg_eq_map])
  simpa using this

theorem mem_contactArc_neg {u : Plane} (hu : u ∈ contactArc μ ρ) : -u ∈ contactArc μ (-ρ) := by
  obtain ⟨h1, h2⟩ := hu
  exact ⟨by rw [norm_neg]; exact h1, by rw [map_neg_eq_map]; simp [h2]⟩

theorem neg_mem_contactArc {u : Plane} (hu : u ∈ contactArc μ (-ρ)) : -u ∈ contactArc μ ρ := by
  have := mem_contactArc_neg hu
  rwa [neg_neg] at this

/-- **The countable reference family** `Q`. -/
theorem exists_family (μ : PlaneNorm) :
    ∃ Q : Set (Plane →L[ℝ] ℝ), Q.Countable ∧ (∀ q ∈ Q, IsSupporting μ q) ∧
      (∀ q ∈ Q, -q ∈ Q) ∧
      (∀ ρ, IsSupporting μ ρ → (contactArc μ ρ).Nontrivial → ρ ∈ Q) ∧
      ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ Q, ‖q - ρ‖ < ε := by
  set S := {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ}
  obtain ⟨D, hDS, hDc, hSD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  set N := {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ ∧ (contactArc μ ρ).Nontrivial}
  have hNc : N.Countable := geometry_countable
  set Q₀ := D ∪ N
  refine ⟨Q₀ ∪ (fun q => -q) '' Q₀, (hDc.union hNc).union ((hDc.union hNc).image _),
    ?_, ?_, ?_, ?_⟩
  · have h0 : ∀ q ∈ Q₀, IsSupporting μ q := fun q hq => hq.elim (fun h => hDS h) fun h => h.1
    rintro q (hq | ⟨q', hq', rfl⟩)
    · exact h0 q hq
    · exact isSupporting_neg (h0 q' hq')
  · rintro q (hq | ⟨q', hq', rfl⟩)
    · exact Or.inr ⟨q, hq, rfl⟩
    · rw [neg_neg]; exact Or.inl hq'
  · exact fun ρ hρ hnt => Or.inl (Or.inr ⟨hρ, hnt⟩)
  · intro ρ hρ ε hε
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 (hSD hρ) ε hε
    exact ⟨q, Or.inl (Or.inl hq), by rw [← dist_eq_norm, dist_comm]; exact hd⟩

/-- Approximation by elements of a dense set, keeping a strict inequality. -/
theorem exists_approx {Q : Set (Plane →L[ℝ] ℝ)}
    (hQd : ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ Q, ‖q - ρ‖ < ε) (e : Plane) (he : ‖e‖ = 1)
    {ρn : ℕ → Plane →L[ℝ] ℝ} (hρn : ∀ n, IsSupporting μ (ρn n)) (hlim : Tendsto ρn atTop (𝓝 ρ))
    (habove : ∀ n, ρ e < ρn n e) :
    ∃ q : ℕ → Plane →L[ℝ] ℝ, (∀ n, q n ∈ Q) ∧ Tendsto q atTop (𝓝 ρ) ∧ ∀ n, ρ e < q n e := by
  have hex : ∀ n : ℕ, ∃ q ∈ Q, ‖q - ρn n‖ < min (1 / ((n : ℝ) + 1)) ((ρn n e - ρ e) / 2) :=
    fun n =>
      hQd _ (hρn n) _ (lt_min (by positivity) (by linarith [habove n]))
  choose q hqQ hq using hex
  refine ⟨q, hqQ, ?_, fun n => ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + dist (ρn n) ρ) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).add
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h1
    calc dist (q n) ρ ≤ dist (q n) (ρn n) + dist (ρn n) ρ := dist_triangle _ _ _
      _ ≤ 1 / ((n : ℝ) + 1) + dist (ρn n) ρ := by
        gcongr; rw [dist_eq_norm]; exact (hq n).le.trans (min_le_left _ _)
  · have h1 : |(q n - ρn n) e| ≤ ‖q n - ρn n‖ := by
      rw [← Real.norm_eq_abs]
      exact ((q n - ρn n).le_opNorm e).trans (by rw [he, mul_one])
    have h2 := (hq n).trans_le (min_le_right _ _)
    rw [sub_apply, abs_le] at h1
    linarith [habove n]

/-- Sequences in `Q` converging to `ρ` strictly from above in a frame. -/
theorem exists_seq_above {Q : Set (Plane →L[ℝ] ℝ)}
    (hQd : ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ Q, ‖q - ρ‖ < ε)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) {F : Frame}
    (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u) :
    ∃ q : ℕ → Plane →L[ℝ] ℝ, (∀ n, q n ∈ Q) ∧ Tendsto q atTop (𝓝 ρ) ∧
      ∀ n, ρ F.e₂ < q n F.e₂ := by
  obtain ⟨-, -, -, ρn, hρn, hlim, habove, -, -⟩ :=
    Convex.exists_seq_from_above (μ := μ.1) μ.2 hsmooth F.orth hρ hH
  exact exists_approx hQd F.e₂ F.norm_e₂ hρn hlim habove

/-- Sequences in `Q` converging to `ρ` strictly from below in a frame. -/
theorem exists_seq_below {Q : Set (Plane →L[ℝ] ℝ)}
    (hQd : ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ Q, ‖q - ρ‖ < ε)
    (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x) (hρ : IsSupporting μ ρ) {F : Frame}
    (hH : ∀ u ∈ contactArc μ ρ, 0 < inner ℝ F.e₁ u) :
    ∃ q : ℕ → Plane →L[ℝ] ℝ, (∀ n, q n ∈ Q) ∧ Tendsto q atTop (𝓝 ρ) ∧
      ∀ n, q n F.e₂ < ρ F.e₂ := by
  obtain ⟨-, -, -, ρn, hρn, hlim, hbelow, -, -⟩ :=
    Convex.exists_seq_from_below (μ := μ.1) μ.2 hsmooth F.orth hρ hH
  -- apply the `above` construction to the negated functionals and `-e₂`
  obtain ⟨q, hqQ, hq, hlt⟩ := exists_approx (ρ := ρ) hQd (-F.e₂) (by rw [norm_neg, F.norm_e₂])
    hρn hlim (fun n => by simp only [map_neg]; linarith [hbelow n])
  exact ⟨q, hqQ, hq, fun n => by have := hlt n; simp only [map_neg] at this; linarith⟩

end AhlbergHoffman.R418.Allrays
