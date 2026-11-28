/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ExcB.Maps
public import AhlbergHoffman.Bigeo.Part1.BuseMonoAux

/-!
# The deterministic core of the Busemann-jump cover (step 4 of `exceptional_countable_cover`)

On the configurations where Busemann monotonicity at separated confined pairs holds and the canonical rays of
the labels of `D` are rays with Busemann functions, a label `ρ ∉ D` whose two rays have Busemann values
`B_g(x, y) < B_h(x, y)` at a separated confined pair is recovered by `σ_{x,y,q}` for a rational `q`.
-/

@[expose] public section

open MeasureTheory Filter

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- Busemann monotonicity at separated confined pairs, at a fixed configuration. -/
def MonoAt (J : Chart μ D₀) (ω : Config) : Prop :=
  ∀ (x y : ℤ × ℤ) (Hx Hy : ℝ), J.x1 x < J.x1 y → Confined J ω x Hx → Confined J ω y Hy →
    Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x) →
    ∀ (u v : ℤ × ℤ), ∀ p ∈ rays ω u, ∀ p' ∈ rays ω v, ∀ ρ ∈ J.arc, ∀ σ ∈ J.arc,
      BusemannLinearTo ω p ρ → BusemannLinearTo ω p' σ → J.r ρ < J.r σ →
      ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω p B → IsBusemann ω p' B' → B x y ≤ B' x y

theorem ae_monoAt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, MonoAt J ω :=
  ae_busemann_le_of_r_lt P hP μ hμ D₀ J

theorem exists_rat_tval_eq (J : Chart μ D₀) {D : Set (Plane →L[ℝ] ℝ)} (hDarc : D ⊆ J.arc)
    (hρl : J.ρl ∈ D) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) {ω : Config}
    (hmono : MonoAt J ω)
    (hDcan : ∀ γ ∈ D, G γ ω 0 ∈ rays ω 0 ∧ BusemannLinearTo ω (G γ ω 0) γ)
    {x y : ℤ × ℤ} {k l : ℕ} (hs : SepCond J x y k l) (hx : Confined J ω x ((k : ℝ) + 1))
    (hy : Confined J ω y ((l : ℝ) + 1)) {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) (hρD : ρ ∉ D)
    {u v : ℤ × ℤ} {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω u) (hh : h ∈ rays ω v)
    (hgl : BusemannLinearTo ω g ρ) (hhl : BusemannLinearTo ω h ρ)
    {Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ} (hBg : IsBusemann ω g Bg) (hBh : IsBusemann ω h Bh)
    (hlt : Bg x y < Bh x y)
    (happrox : ∀ ε > 0, ∃ γ ∈ D, J.r ρ - ε < J.r γ ∧ J.r γ < J.r ρ) :
    ∃ q : ℚ, tval J D G x y q ω = J.r ρ := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  refine ⟨q, tval_eq J hρl G x y q ω hρ ?_ ?_ ?_ happrox⟩
  · intro γ hγ hlo
    obtain ⟨B, hB, -⟩ := (hDcan γ hγ).2
    rw [canonBusemann_eq hB]
    exact (hmono x y _ _ hs.1 hx hy hs.2 0 u (G γ ω 0) (hDcan γ hγ).1 g hg γ (hDarc hγ) ρ hρ
      (hDcan γ hγ).2 hgl hlo B Bg hB hBg).trans hq1.le
  · intro γ hγ hhi
    obtain ⟨B, hB, -⟩ := (hDcan γ hγ).2
    rw [canonBusemann_eq hB]
    exact hq2.trans_le (hmono x y _ _ hs.1 hx hy hs.2 v 0 h hh (G γ ω 0) (hDcan γ hγ).1 ρ hρ γ
      (hDarc hγ) hhl (hDcan γ hγ).2 hhi Bh B hBh hB)
  · intro γ hγ h
    have := injOn_r_upperDual μ J.F (hDarc hγ).1 hρ.1 h
    exact hρD (this ▸ hγ)

theorem norm_toPlane_site_le (J : Chart μ D₀) (n : ℕ) :
    ‖toPlane (J.site n)‖ ≤ n * ‖toPlane (J.site 1)‖ := by
  induction n with
  | zero =>
    have h0 : J.site ((0 : ℕ) : ℤ) = 0 := by simp [Chart.site]
    rw [h0, R418.toPlane_zero']; simp
  | succ n ih =>
    have h : J.site ((n + 1 : ℕ) : ℤ) = J.site n + J.site 1 := by
      rw [← J.site_add]; push_cast; rfl
    rw [h, R418.toPlane_add]
    calc ‖toPlane (J.site n) + toPlane (J.site 1)‖ ≤ ‖toPlane (J.site n)‖ + ‖toPlane (J.site 1)‖ :=
          norm_add_le _ _
      _ ≤ (n + 1 : ℕ) * ‖toPlane (J.site 1)‖ := by push_cast; linarith

/-- Separated confined partner on the horizontal axis. -/
theorem exists_site (J : Chart μ D₀) {ω : Config}
    (hsub : ∀ L : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
      Confined J ω z (ε * n)) (a b : ℤ × ℤ) (ka kb : ℕ) :
    ∃ (n : ℕ) (l : ℕ), Confined J ω (J.site n) ((l : ℝ) + 1) ∧ SepCond J a (J.site n) ka l ∧
      SepCond J b (J.site n) kb l := by
  have hs := J.s_pos
  have h1 := hsub (‖toPlane (J.site 1)‖) (J.s / 4) (by positivity)
  have hlin : Tendsto (fun n : ℕ => (3 / 4 * J.s) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := (h1.and ((hlin.eventually_gt_atTop
    ((ka : ℝ) + 3 + |((J.x2 a : ℤ) : ℝ)| + J.s * (J.x1 a : ℤ))).and
    ((hlin.eventually_gt_atTop ((kb : ℝ) + 3 + |((J.x2 b : ℤ) : ℝ)| + J.s * (J.x1 b : ℤ))).and
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop ((J.x1 a : ℤ) : ℝ)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop ((J.x1 b : ℤ) : ℝ)))))).exists
  have hz : ‖toPlane (J.site n)‖ ≤ ‖toPlane (J.site 1)‖ * n := by
    rw [mul_comm]; exact norm_toPlane_site_le J n
  have hc := hn1 _ hz
  set l := ⌈J.s / 4 * n⌉₊ with hl
  have hl1 : J.s / 4 * n ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) < J.s / 4 * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have e1 : ((J.x1 (J.site n) : ℤ) : ℝ) = n := by rw [J.x1_site]; simp
  have e2 : ((J.x2 (J.site n) : ℤ) : ℝ) = 0 := by rw [J.x2_site]; simp
  have hsep : ∀ (w : ℤ × ℤ) (kw : ℕ), (kw : ℝ) + 3 + |((J.x2 w : ℤ) : ℝ)| + J.s * (J.x1 w : ℤ) <
      3 / 4 * J.s * n → ((J.x1 w : ℤ) : ℝ) < n → SepCond J w (J.site n) kw l := by
    intro w kw h h'
    refine ⟨?_, ?_⟩
    · rw [J.x1_site]; exact_mod_cast h'
    · rw [e1, e2, sub_zero]
      have : J.s * ((n : ℝ) - (J.x1 w : ℤ)) = J.s * n - J.s * (J.x1 w : ℤ) := by ring
      rw [this]
      linarith
  exact ⟨n, l, hc.mono (by linarith), hsep a ka hn2 hn4, hsep b kb hn3 hn5⟩

end AhlbergHoffman.Bigeo.Part1
