/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Cone separation, the Busemann defect identity, prefix localization

* `Route.F250`: the cone separation is arithmetic; `s_J ℓ(H₀) ≥ 2 H₀ + 10`.
* `Route.F254`: the Busemann function of a ray is the passage time between two of its own
  vertices (calibration), and Busemann functions are additive and dominated by the passage time.
* `Route.F257`: prefix convergence in the discrete product topology means
  that `G_q(x)` and `G_{ρ±}(x)` agree on any finite prefix along the approach filter.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeMonotoneAux

/-- The spacing `ℓ(H₀)` is large: `3 (2 H₀ + 10) + 2 ≤ ℓ(H₀)` (`s_J = 1/3`). -/
theorem ell_ge (H₀ : ℝ) : 3 * (2 * H₀ + 10) + 2 ≤ ((ell H₀ : ℕ) : ℝ) := by
  have h := Nat.le_ceil ((2 * H₀ + 10) / sJ)
  have e : (2 * H₀ + 10) / sJ = 3 * (2 * H₀ + 10) := by
    unfold sJ
    ring
  unfold ell
  push_cast
  linarith

/-- An event along the right approach filter holds for all `q ∈ Q ∩ J` with `r(ρ) < r(q) < r(ρ) + δ`. -/
theorem exists_delta_of_eventually_rightFilter {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope}
    {p : Slope → Prop} (h : ∀ᶠ q in rightFilter μ Q J ρ, p q) :
    ∃ δ > 0, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q → Chart.r q < Chart.r ρ + δ → p q := by
  unfold rightFilter at h
  rw [eventually_inf_principal, eventually_comap] at h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨u - Chart.r ρ, sub_pos.2 hu, fun q hq h1 h2 => ?_⟩
  exact hsub ⟨h1, by linarith⟩ q rfl hq

/-- An event along the left approach filter holds for all `q ∈ Q ∩ J` with `r(ρ) - δ < r(q) < r(ρ)`. -/
theorem exists_delta_of_eventually_leftFilter {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ : Slope}
    {p : Slope → Prop} (h : ∀ᶠ q in leftFilter μ Q J ρ, p q) :
    ∃ δ > 0, ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ - δ < Chart.r q → Chart.r q < Chart.r ρ → p q := by
  unfold leftFilter at h
  rw [eventually_inf_principal, eventually_comap] at h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  refine ⟨Chart.r ρ - l, sub_pos.2 hl, fun q hq h1 h2 => ?_⟩
  exact hsub ⟨by linarith, h2⟩ q rfl hq

/-- Prefix convergence in the discrete product topology: along the filter, the first `k + 1` vertices agree. -/
theorem eventually_prefix_eq {F : Filter Slope} {f : Slope → Ray} {g : Ray} (h : Tendsto f F (𝓝 g))
    (k : ℕ) : ∀ᶠ q in F, ∀ j ≤ k, f q j = g j := by
  have hj : ∀ j : ℕ, ∀ᶠ q in F, f q j = g j := fun j => by
    have := tendsto_pi_nhds.1 h j
    rwa [nhds_discrete, tendsto_pure] at this
  have := (Finset.range (k + 1)).eventually_all.2 fun j _ => hj j
  filter_upwards [this] with q hq j hjk
  exact hq j (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))

end ConeMonotoneAux

/-- **Cone separation**, `s_J ℓ(H₀) ≥ 2 H₀ + 10`. -/
theorem Route.F250 : Stmt.F250 := by
  intro H₀ hH₀ x y hy hℓ
  have hge := ConeMonotoneAux.ell_ge H₀
  have hℓ' : ((ell H₀ : ℕ) : ℝ) ≤ (y.1 : ℝ) - x.1 := by
    have h : (((ell H₀ : ℕ) : ℤ) : ℝ) ≤ ((y.1 - x.1 : ℤ) : ℝ) := Int.cast_le.2 hℓ
    push_cast at h
    exact h
  have hyr : (y.2 : ℝ) = x.2 := by rw [hy]
  have hs : sJ = 1 / 3 := rfl
  refine ⟨?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨h1, h2⟩ := hw
    rw [mem_Qplus] at h1
    rw [mem_Qminus] at h2
    have a1 := neg_abs_le ((w.1 : ℝ) - y.1)
    have a2 := le_abs_self ((w.1 : ℝ) - x.1)
    rw [hs] at h1 h2
    linarith
  · refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨h1, h2⟩ := hw
    have hb : w ∈ boxK 1 x := h2
    rw [mem_boxK, mem_cubeK] at hb
    obtain ⟨b1, b2, b3, b4⟩ := hb
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at b1 b2 b3 b4
    have a1 := neg_abs_le ((w.1 : ℝ) - y.1)
    rcases h1 with h1 | h1
    · rw [mem_Qplus] at h1
      rw [hs] at h1
      linarith
    · rw [mem_Qminus] at h1
      rw [hs] at h1
      linarith

/-- **The Busemann defect identity**: `b₂(x, y) - b₁(x, y) = d_{b₁}(x, v) + d_{b₂}(y, v)` and both defects are nonnegative. -/
theorem Route.F254 : Stmt.F254 := by
  intro ω g h b₂ b₁ x y v hg hh hb₂ hb₁ hvg hvh
  obtain ⟨i, hi⟩ := hvg
  obtain ⟨j, hj⟩ := hvh
  have e2 : b₂ x v = (passageTime ω x v : ℝ) := by
    have := R418.isBusemann_calibration hb₂ hg.2 (Nat.zero_le i)
    rwa [hg.1, hi] at this
  have e1 : b₁ y v = (passageTime ω y v : ℝ) := by
    have := R418.isBusemann_calibration hb₁ hh.2 (Nat.zero_le j)
    rwa [hh.1, hj] at this
  have a2 := R418.isBusemann_add hb₂ x v y
  have a2' := R418.isBusemann_add hb₂ y v y
  have a2'' := R418.isBusemann_add hb₂ y y y
  have a1 := R418.isBusemann_add hb₁ x v y
  have a1' := R418.isBusemann_add hb₁ y v y
  have a1'' := R418.isBusemann_add hb₁ y y y
  refine ⟨?_, ?_, ?_⟩
  · unfold bDefect
    linarith
  · exact sub_nonneg.2 ((le_abs_self _).trans (R418.isBusemann_abs_le hb₁ x v))
  · exact sub_nonneg.2 ((le_abs_self _).trans (R418.isBusemann_abs_le hb₂ y v))

/-- **Prefix localization**: the first vertex above a height is stabilized along the approach filters of `ρ±`. -/
theorem Route.F257 : Stmt.F257 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hO] with ω hω ρ hρ x c z
  obtain ⟨hR, hL⟩ := hω ρ hρ x x
  refine ⟨fun hacc hz => ?_, fun hacc hz => ?_⟩
  · obtain ⟨k, hk, hc, hlt⟩ := hz
    have hev := ConeMonotoneAux.eventually_prefix_eq (hR.1 hacc).1 k
    obtain ⟨δ, hδ, hq⟩ := ConeMonotoneAux.exists_delta_of_eventually_rightFilter hev
    refine ⟨δ, hδ, fun q hqQ h1 h2 => ?_⟩
    have heq := hq q hqQ h1 h2
    exact ⟨k, (heq k le_rfl).trans hk, hc, fun j hj => (heq j hj.le).symm ▸ hlt j hj⟩
  · obtain ⟨k, hk, hc, hlt⟩ := hz
    have hev := ConeMonotoneAux.eventually_prefix_eq (hL.1 hacc).1 k
    obtain ⟨δ, hδ, hq⟩ := ConeMonotoneAux.exists_delta_of_eventually_leftFilter hev
    refine ⟨δ, hδ, fun q hqQ h1 h2 => ?_⟩
    have heq := hq q hqQ h1 h2
    exact ⟨k, (heq k le_rfl).trans hk, hc, fun j hj => (heq j hj.le).symm ▸ hlt j hj⟩

end AhlbergHoffman.A2.PartF
