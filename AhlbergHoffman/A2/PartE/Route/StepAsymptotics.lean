/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.DriftLinear
public import AhlbergHoffman.A2.PartE.Route.DriftSmall
public import AhlbergHoffman.A2.PartE.Route.EndsOrder
public import AhlbergHoffman.A2.PartE.Route.HitLineUnique
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.PocketExitTight
public import AhlbergHoffman.A2.PartE.Route.RecordY0
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure

/-!
# The asymptotics along the return times

Facts for the last step of the gap-emptiness theorem. The two-sided return times of the cross-section `U` (`returnIndex_crossSection`) enter each theorem as
the explicit hypothesis `h172`; the theorems are named `<name>_route_of_returnIndex`.

* `tendsto_wPos_returnIndex_route_of_returnIndex`: `w_{n_m}/n_m → c u_J` as `m → ±∞`. The vertex `w_{n_m}` is
  within `R_0 + 2` of the higher endpoint `x̃_{n_m}^-` of the crossed edge (`S^{n_m} χ ∈ U` gives `‖y_0‖₁ ≤ R_0`, and
  `x̃_n^- - z_n` is a corner offset); `x̃_n^- / n → ±c u_J` is built into `Σ_good^+`, and `|n_m| ≥ |m| → ∞`.
* `tendsto_busemann_wPos_returnIndex_route_of_returnIndex`: `n_m⁻¹ b_{u_σ}(w_0, w_{n_m}) → c μ(u_J)`. The segment
  bound for the nodes (moved to `P_σ` by `π_Ω # P_σ ≪ P`), the limit of the previous item and `a(u_J) = b(u_J) = μ(u_J)`
  squeeze it (`stepAsym_tendsto_busemann`).
* `tendsto_stepCocycle_route_of_returnIndex`: `K_U^{(m)} → ±∞` as `m → ±∞`. The vertices `w_0`, `w_{n_m}` of
  `Λ_*^σ(χ)` are on the injective line of the contour-bigeodesic lemma, `K_U^{(m)}` is the index difference, the Busemann
  function is `≥ 0` forward and `≤ 0` backward along the line, its sign is that of `n_m`, and `‖w_{n_m}‖ → ∞`
  makes the index difference unbounded (`stepAsym_tendsto_abs_index`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- `toPlane` is additive. -/
theorem stepAsym_toPlane_sub (x y : Vertex) : toPlane (x - y) = toPlane x - toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The first coordinate is bounded by the Euclidean norm. -/
theorem stepAsym_abs_fst_le (x : Vertex) : |(x.1 : ℝ)| ≤ ‖toPlane x‖ := by
  have := PiLp.norm_apply_le (toPlane x) 0
  simpa [toPlane] using this

/-- The second coordinate is bounded by the Euclidean norm. -/
theorem stepAsym_abs_snd_le (x : Vertex) : |(x.2 : ℝ)| ≤ ‖toPlane x‖ := by
  have := PiLp.norm_apply_le (toPlane x) 1
  simpa [toPlane] using this

/-- The Euclidean norm is bounded by the sum of the absolute coordinates. -/
theorem stepAsym_norm_le (x : Vertex) : ‖toPlane x‖ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
  have h : ‖toPlane x‖ ^ 2 = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [toPlane]
  have h1 := abs_nonneg (x.1 : ℝ)
  have h2 := abs_nonneg (x.2 : ℝ)
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith only [h, sq_abs (x.1 : ℝ), sq_abs (x.2 : ℝ), mul_nonneg h1 h2]

/-- A sequence `Z : ℤ → Plane` with `n⁻¹ Z n → v` and `n⁻¹ Z (-n) → -v` along `ℕ` has `n⁻¹ Z n → v` as
`n → +∞` and as `n → -∞` along `ℤ`. -/
theorem stepAsym_tendsto_int_of_nat {Z : ℤ → Plane} {v : Plane}
    (hp : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • Z (n : ℤ)) atTop (𝓝 v))
    (hm : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • Z (-(n : ℤ))) atTop (𝓝 (-v))) :
    Tendsto (fun n : ℤ => ((n : ℝ)⁻¹) • Z n) atTop (𝓝 v) ∧
      Tendsto (fun n : ℤ => ((n : ℝ)⁻¹) • Z n) atBot (𝓝 v) := by
  constructor
  · rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
    simpa [Function.comp_def] using hp
  · have h1 : Tendsto (fun k : ℤ => (((-k : ℤ) : ℝ)⁻¹) • Z (-k)) atTop (𝓝 v) := by
      rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
      have h2 := hm.neg
      rw [neg_neg] at h2
      refine h2.congr fun n => ?_
      simp [inv_neg]
    have h3 := h1.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h3

/-- A bounded perturbation of a sequence does not change the limit of `(N m)⁻¹ • X m` when `|N m| → ∞`. -/
theorem stepAsym_tendsto_of_bounded {N : ℕ → ℤ}
    (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) {X Y : ℕ → Plane} {v : Plane}
    {C : ℝ} (hX : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • X m) atTop (𝓝 v))
    (hXY : ∀ m, ‖Y m - X m‖ ≤ C) :
    Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • Y m) atTop (𝓝 v) := by
  have h0 : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • (Y m - X m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => C * |((N m : ℤ) : ℝ)|⁻¹) (fun m => ?_) ?_
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hXY m) (inv_nonneg.2 (abs_nonneg _))
    · simpa using (tendsto_inv_atTop_zero.comp hN).const_mul C
  have := hX.add h0
  simpa only [add_zero, ← smul_add, add_sub_cancel] using this

/-- `|N m| → ∞` in `ℝ` is `(N m).natAbs → ∞` in `ℕ`. -/
theorem stepAsym_tendsto_natAbs {N : ℕ → ℤ}
    (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) :
    Tendsto (fun m : ℕ => (N m).natAbs) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine hN.congr fun m => ?_
  simp

/-- The linear growth of a cocycle along a sequence of vertices with `(N m)⁻¹ W m → c u`, from the segment bound
at the nodes: if `a u = b u = m₀`, then `(N m)⁻¹ B x₀ (W m) → c m₀`. -/
theorem stepAsym_tendsto_busemann {B : Vertex → Vertex → ℝ} {a b : Plane →L[ℝ] ℝ} {c m₀ : ℝ}
    {u : Plane} (hua : a u = m₀) (hub : b u = m₀) {N : ℕ → ℤ}
    (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) {W : ℕ → Vertex} (x₀ : Vertex)
    (hW : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m)) atTop (𝓝 (c • u)))
    (hseg : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
            B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n) :
    Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ * B x₀ (W m)) atTop (𝓝 (c * m₀)) := by
  have hinv : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => |((N m : ℤ) : ℝ)|⁻¹) (fun m => ?_)
      (tendsto_inv_atTop_zero.comp hN)
    rw [norm_inv, Real.norm_eq_abs]
  have hlin : ∀ f : Plane →L[ℝ] ℝ, Tendsto (fun m : ℕ =>
      ((N m : ℝ))⁻¹ * f (toPlane (W m - x₀))) atTop (𝓝 (c * f u)) := by
    intro f
    have h1 := (f.continuous.tendsto _).comp hW
    simp only [Function.comp_def, map_smul, smul_eq_mul] at h1
    have h2 := hinv.mul_const (f (toPlane x₀))
    have h3 := h1.sub h2
    simpa [stepAsym_toPlane_sub, map_sub, mul_sub] using h3
  have hA := hlin a
  have hB := hlin b
  rw [hua] at hA
  rw [hub] at hB
  have hnat := stepAsym_tendsto_natAbs hN
  have hnorm : ∀ᶠ m : ℕ in atTop, ‖((N m : ℝ))⁻¹ • toPlane (W m)‖ < ‖c • u‖ + 1 :=
    hW.norm.eventually (gt_mem_nhds (lt_add_one _))
  set C₀ : ℝ := ‖c • u‖ + 1 with hC₀
  set R : ℕ := ⌈C₀⌉₊ + ⌈|(x₀.1 : ℝ)|⌉₊ + ⌈|(x₀.2 : ℝ)|⌉₊ with hR
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  filter_upwards [hnat.eventually (hseg R (ε / 4) hε4), hN.eventually_ge_atTop 1, hnorm,
    hA.eventually (Metric.ball_mem_nhds _ hε4), hB.eventually (Metric.ball_mem_nhds _ hε4)]
    with m hs hN1 hnm hAm hBm
  set Nm : ℝ := ((N m : ℤ) : ℝ) with hNm
  have hn : (((N m).natAbs : ℕ) : ℝ) = |Nm| := by simp [hNm]
  have hn1 : (1 : ℝ) ≤ (((N m).natAbs : ℕ) : ℝ) := by rw [hn]; exact hN1
  have hnpos : 0 < |Nm| := lt_of_lt_of_le one_pos hN1
  have hnorm' : ‖toPlane (W m)‖ ≤ C₀ * |Nm| := by
    have h0 : ‖toPlane (W m)‖ = |Nm| * ‖Nm⁻¹ • toPlane (W m)‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul]
    rw [h0, mul_comm]
    exact mul_le_mul_of_nonneg_right hnm.le hnpos.le
  have hCR : C₀ ≤ (R : ℝ) := by
    have h1 : C₀ ≤ (⌈C₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈C₀⌉₊ : ℕ) : ℝ) ≤ R := by
      rw [hR]; push_cast
      have := Nat.cast_nonneg (α := ℝ) ⌈|(x₀.1 : ℝ)|⌉₊
      have := Nat.cast_nonneg (α := ℝ) ⌈|(x₀.2 : ℝ)|⌉₊
      linarith
    linarith
  have hx1 : |(x₀.1 : ℝ)| ≤ R * (((N m).natAbs : ℕ) : ℝ) := by
    have h1 : |(x₀.1 : ℝ)| ≤ (⌈|(x₀.1 : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈|(x₀.1 : ℝ)|⌉₊ : ℕ) : ℝ) ≤ R := by
      rw [hR]; push_cast
      have := Nat.cast_nonneg (α := ℝ) ⌈C₀⌉₊
      have := Nat.cast_nonneg (α := ℝ) ⌈|(x₀.2 : ℝ)|⌉₊
      linarith
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have := le_mul_of_one_le_right hR0 hn1
    linarith only [h1, h2, this]
  have hx2 : |(x₀.2 : ℝ)| ≤ R * (((N m).natAbs : ℕ) : ℝ) := by
    have h1 : |(x₀.2 : ℝ)| ≤ (⌈|(x₀.2 : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈|(x₀.2 : ℝ)|⌉₊ : ℕ) : ℝ) ≤ R := by
      rw [hR]; push_cast
      have := Nat.cast_nonneg (α := ℝ) ⌈C₀⌉₊
      have := Nat.cast_nonneg (α := ℝ) ⌈|(x₀.1 : ℝ)|⌉₊
      linarith
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have := le_mul_of_one_le_right hR0 hn1
    linarith only [h1, h2, this]
  have hy : ∀ r : ℝ, r ≤ ‖toPlane (W m)‖ → r ≤ R * (((N m).natAbs : ℕ) : ℝ) := by
    intro r hr
    rw [hn]
    have := mul_le_mul_of_nonneg_right hCR hnpos.le
    linarith only [hr, hnorm', this]
  obtain ⟨hlo, hhi⟩ := hs x₀ (W m) ⟨hx1, hx2⟩
    ⟨hy _ (stepAsym_abs_fst_le _), hy _ (stepAsym_abs_snd_le _)⟩
  rw [hn] at hlo hhi
  set α : ℝ := a (toPlane (W m - x₀)) with hα
  set β : ℝ := b (toPlane (W m - x₀)) with hβ
  set Bv : ℝ := B x₀ (W m) with hBv
  have hbd : |Bv - α| ≤ |α - β| + ε / 4 * |Nm| := by
    rw [abs_le]
    constructor
    · have : min α β ≤ α := min_le_left _ _
      have : α - β ≤ |α - β| := le_abs_self _
      have : β - α ≤ |α - β| := by rw [abs_sub_comm]; exact le_abs_self _
      rcases le_total α β with h | h
      · rw [min_eq_left h] at hlo; linarith
      · rw [min_eq_right h] at hlo; linarith
    · have : α - β ≤ |α - β| := le_abs_self _
      have : β - α ≤ |α - β| := by rw [abs_sub_comm]; exact le_abs_self _
      rcases le_total α β with h | h
      · rw [max_eq_right h] at hhi; linarith
      · rw [max_eq_left h] at hhi; linarith
  have hs0 : 0 < |Nm|⁻¹ := inv_pos.2 hnpos
  have hnorm1 : ∀ z : ℝ, |Nm⁻¹ * z| = |Nm|⁻¹ * |z| := fun z => by
    rw [abs_mul, abs_inv]
  have key : |Nm⁻¹ * Bv - Nm⁻¹ * α| ≤ |Nm⁻¹ * α - Nm⁻¹ * β| + ε / 4 := by
    rw [← mul_sub, ← mul_sub, hnorm1, hnorm1]
    calc |Nm|⁻¹ * |Bv - α| ≤ |Nm|⁻¹ * (|α - β| + ε / 4 * |Nm|) :=
          mul_le_mul_of_nonneg_left hbd hs0.le
      _ = |Nm|⁻¹ * |α - β| + ε / 4 := by
          field_simp
  rw [Real.dist_eq] at hAm hBm
  rw [Real.dist_eq]
  have e1 : |Nm⁻¹ * Bv - c * m₀| ≤ |Nm⁻¹ * Bv - Nm⁻¹ * α| + |Nm⁻¹ * α - c * m₀| :=
    abs_sub_le _ _ _
  have e2 : |Nm⁻¹ * α - Nm⁻¹ * β| ≤ |Nm⁻¹ * α - c * m₀| + |Nm⁻¹ * β - c * m₀| := by
    rw [abs_sub_comm (Nm⁻¹ * β)]
    exact (abs_sub_le _ (c * m₀) _).trans (by rw [abs_sub_comm (c * m₀)])
  linarith

/-- The corners of a cell are at distance at most `2` from its base vertex. -/
theorem stepAsym_corner_sub_le (q : Vertex) (i : Fin 4) : ‖toPlane (corner q i - q)‖ ≤ 2 := by
  have h : corner q i - q = ![(0, 0), (1, 0), (1, 1), (0, 1)] i := by simp [corner]
  rw [h]
  refine (stepAsym_norm_le _).trans ?_
  fin_cases i <;> norm_num

/-- `‖w_n - x̃_n^-‖ ≤ R₀ + 2` at a state whose `n`-th iterate has `‖y_0‖₁ ≤ R₀`. -/
theorem stepAsym_wPos_sub_xMinus_le {D : VarData} {G : ContourField} {σ : Bool} {ξ : CrossState D}
    (hq : ξ.q = 0) (n : ℤ) {R₀ : ℕ}
    (hy : (y0 D G σ (crossIter D n ξ)).1.natAbs + (y0 D G σ (crossIter D n ξ)).2.natAbs ≤ R₀) :
    ‖toPlane (wPos D G σ ξ n) - toPlane (xMinus D ξ n)‖ ≤ R₀ + 2 := by
  rw [← stepAsym_toPlane_sub]
  have h : wPos D G σ ξ n - xMinus D ξ n = y0 D G σ (crossIter D n ξ) -
      (corner (crossAt D ξ n).q (crossAt D ξ n).i - (crossAt D ξ n).q) := by
    simp only [wPos, zPos, xMinus, hq, sub_zero]
    abel
  rw [h, stepAsym_toPlane_sub]
  have h1 : ‖toPlane (y0 D G σ (crossIter D n ξ))‖ ≤ R₀ := by
    refine (stepAsym_norm_le _).trans ?_
    have : ((((y0 D G σ (crossIter D n ξ)).1.natAbs + (y0 D G σ (crossIter D n ξ)).2.natAbs : ℕ)) : ℝ) ≤ R₀ := by
      exact_mod_cast hy
    push_cast at this
    simpa using this
  have h2 := stepAsym_corner_sub_le (crossAt D ξ n).q (crossAt D ξ n).i
  calc ‖toPlane (y0 D G σ (crossIter D n ξ)) -
        toPlane (corner (crossAt D ξ n).q (crossAt D ξ n).i - (crossAt D ξ n).q)‖
      ≤ ‖toPlane (y0 D G σ (crossIter D n ξ))‖ +
        ‖toPlane (corner (crossAt D ξ n).q (crossAt D ξ n).i - (crossAt D ξ n).q)‖ := norm_sub_le _ _
    _ ≤ R₀ + 2 := add_le_add h1 h2

/-- Return times with `m ≤ n m` tend to `+∞`. -/
theorem stepAsym_tendsto_pos {n : ℤ → ℤ} (hn : ∀ m : ℕ, (m : ℤ) ≤ n (m : ℤ)) :
    Tendsto (fun m : ℕ => n (m : ℤ)) atTop atTop :=
  tendsto_atTop_mono hn tendsto_natCast_atTop_atTop

/-- Return times with `n (-m) ≤ -m` tend to `-∞`. -/
theorem stepAsym_tendsto_neg {n : ℤ → ℤ} (hn : ∀ m : ℕ, n (-(m : ℤ)) ≤ -(m : ℤ)) :
    Tendsto (fun m : ℕ => n (-(m : ℤ))) atTop atBot :=
  tendsto_atBot_mono hn (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- Return times with `m ≤ n m` have `|n m| → ∞`. -/
theorem stepAsym_abs_tendsto_pos {n : ℤ → ℤ} (hn : ∀ m : ℕ, (m : ℤ) ≤ n (m : ℤ)) :
    Tendsto (fun m : ℕ => |((n (m : ℤ) : ℤ) : ℝ)|) atTop atTop := by
  refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
  exact le_abs.2 (Or.inl (by exact_mod_cast hn m))

/-- Return times with `n (-m) ≤ -m` have `|n (-m)| → ∞`. -/
theorem stepAsym_abs_tendsto_neg {n : ℤ → ℤ} (hn : ∀ m : ℕ, n (-(m : ℤ)) ≤ -(m : ℤ)) :
    Tendsto (fun m : ℕ => |((n (-(m : ℤ)) : ℤ) : ℝ)|) atTop atTop := by
  refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
  refine le_abs.2 (Or.inr ?_)
  have h2 : ((n (-(m : ℤ)) : ℤ) : ℝ) ≤ -(m : ℝ) := by exact_mod_cast hn m
  linarith

/-- The deterministic core of the asymptotics of `w_{n_m}`: at a point `ξ` of the cross-section whose return times `n` satisfy `S^{n m} ξ ∈ U` and
`m ≤ n m`, `n (-m) ≤ -m`, one has `w_{n_m}/n_m → c u_J` as `m → ±∞`. -/
theorem stepAsym_wPos_core {D : VarData} {G : ContourField} {Gm Ga Gb : Config → Vertex → Ray}
    {Ω : Set Config} {u : Plane} {σ : Bool} {R₀ : ℕ} {ξ : CrossState D} (n : ℤ → ℤ)
    (hξ : ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀)
    (hU : ∀ m : ℤ, crossIter D (n m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀)
    (hn : ∀ m : ℕ, (m : ℤ) ≤ n (m : ℤ) ∧ n (-(m : ℤ)) ≤ -(m : ℤ)) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => (((n (m : ℤ) : ℤ) : ℝ))⁻¹ • toPlane (wPos D G σ ξ (n (m : ℤ))))
        atTop (𝓝 (c • u)) ∧
      Tendsto (fun m : ℕ => (((n (-(m : ℤ)) : ℤ) : ℝ))⁻¹ • toPlane (wPos D G σ ξ (n (-(m : ℤ)))))
        atTop (𝓝 (c • u)) := by
  have hσ : ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ := hξ.1.1
  obtain ⟨c, hc, hxp, hxm, -, -⟩ := hσ.1.2.2.1
  have hq : ξ.q = 0 := hσ.1.1.1.1
  obtain ⟨hZp, hZm⟩ := stepAsym_tendsto_int_of_nat
    (Z := fun k : ℤ => toPlane (xMinus D ξ k)) (v := c • u) hxp
    (by simpa using hxm)
  have hbd : ∀ k : ℤ, ‖toPlane (wPos D G σ ξ (n k)) - toPlane (xMinus D ξ (n k))‖ ≤ R₀ + 2 :=
    fun k => stepAsym_wPos_sub_xMinus_le hq (n k) (hU k).1.2
  refine ⟨c, hc, ?_, ?_⟩
  · exact stepAsym_tendsto_of_bounded (X := fun m : ℕ => toPlane (xMinus D ξ (n (m : ℤ))))
      (stepAsym_abs_tendsto_pos fun m => (hn m).1)
      (hZp.comp (stepAsym_tendsto_pos fun m => (hn m).1)) (fun m => hbd (m : ℤ))
  · exact stepAsym_tendsto_of_bounded (X := fun m : ℕ => toPlane (xMinus D ξ (n (-(m : ℤ)))))
      (stepAsym_abs_tendsto_neg fun m => (hn m).2)
      (hZm.comp (stepAsym_tendsto_neg fun m => (hn m).2)) (fun m => hbd (-(m : ℤ)))

/-- If `(N m)⁻¹ W m → v ≠ 0` and `|N m| → ∞` then `‖W m‖ → ∞`. -/
theorem stepAsym_norm_tendsto {N : ℕ → ℤ}
    (hN : Tendsto (fun m : ℕ => |((N m : ℤ) : ℝ)|) atTop atTop) {W : ℕ → Vertex} {v : Plane}
    (hv : v ≠ 0) (hW : Tendsto (fun m : ℕ => ((N m : ℝ))⁻¹ • toPlane (W m)) atTop (𝓝 v)) :
    Tendsto (fun m : ℕ => ‖toPlane (W m)‖) atTop atTop := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnorm : ∀ᶠ m : ℕ in atTop, ‖v‖ / 2 < ‖((N m : ℝ))⁻¹ • toPlane (W m)‖ :=
    hW.norm.eventually (lt_mem_nhds (half_lt_self hv0))
  refine tendsto_atTop_mono' atTop ?_ (hN.const_mul_atTop (half_pos hv0))
  filter_upwards [hnorm, hN.eventually_ge_atTop 1] with m hm h1
  have hnpos : 0 < |((N m : ℤ) : ℝ)| := lt_of_lt_of_le one_pos h1
  have h0 : ‖toPlane (W m)‖ = |((N m : ℤ) : ℝ)| * ‖((N m : ℝ))⁻¹ • toPlane (W m)‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul]
  rw [h0]
  exact mul_le_mul_of_nonneg_left hm.le hnpos.le |>.trans_eq' (by ring)

/-- If `ℓ (j m) = W m` and `‖W m‖ → ∞` then `|j m - j₀| → ∞` (a bounded window of indices gives finitely many
vertices). -/
theorem stepAsym_tendsto_abs_index {ℓ : ℤ → Vertex} {j : ℕ → ℤ} {W : ℕ → Vertex} (j₀ : ℤ)
    (hW : ∀ m, ℓ (j m) = W m) (hnorm : Tendsto (fun m : ℕ => ‖toPlane (W m)‖) atTop atTop) :
    Tendsto (fun m : ℕ => |j m - j₀|) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hfin : (ℓ '' Icc (j₀ - M) (j₀ + M)).Finite := (Set.finite_Icc _ _).image _
  obtain ⟨C, hC⟩ := ((hfin.image fun v : Vertex => ‖toPlane v‖)).bddAbove
  filter_upwards [hnorm.eventually_gt_atTop C] with m hm
  by_contra hlt
  have hmem : j m ∈ Icc (j₀ - M) (j₀ + M) := by
    rw [not_le, abs_lt] at hlt
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  have : ‖toPlane (W m)‖ ≤ C := hC ⟨ℓ (j m), ⟨j m, hmem, rfl⟩, by rw [hW m]⟩
  linarith

/-- `|j m - j₀| → ∞` and `j m > j₀` eventually give `j m - j₀ → +∞`. -/
theorem stepAsym_tendsto_sub_atTop {j : ℕ → ℤ} {j₀ : ℤ}
    (habs : Tendsto (fun m : ℕ => |j m - j₀|) atTop atTop) (hgt : ∀ᶠ m : ℕ in atTop, j₀ < j m) :
    Tendsto (fun m : ℕ => j m - j₀) atTop atTop :=
  habs.congr' (hgt.mono fun _ hm => abs_of_pos (sub_pos.2 hm))

/-- `|j m - j₀| → ∞` and `j m < j₀` eventually give `j m - j₀ → -∞`. -/
theorem stepAsym_tendsto_sub_atBot {j : ℕ → ℤ} {j₀ : ℤ}
    (habs : Tendsto (fun m : ℕ => |j m - j₀|) atTop atTop) (hlt : ∀ᶠ m : ℕ in atTop, j m < j₀) :
    Tendsto (fun m : ℕ => j m - j₀) atTop atBot :=
  (tendsto_neg_atTop_atBot.comp habs).congr'
    (hlt.mono fun _ hm => by simp [abs_of_neg (sub_neg.2 hm)])

/-- **Asymptotics of `w_{n_m}`** (`tendsto_wPos_returnIndex`), with the two-sided
return times of the cross-section (`returnIndex_crossSection`) as the hypothesis `h172`: for `P_σ`-almost every `χ ∈ U`,
`w_{n_m}(χ)/n_m(χ) → c u_J` as `m → ±∞`, with `c` the speed of `Σ_good^+`. Here `‖w_{n_m} - x̃_{n_m}^-‖` is bounded by
`R_0 + 2` (`S^{n_m} χ ∈ U` gives `‖y_0‖₁ ≤ R_0`, and `x̃_n^- - z_n` is a corner offset), `|n_m| ≥ |m|`, and
`n⁻¹ x̃_n^- → ±c u_J` is built into `Σ_good^+`. -/
theorem tendsto_wPos_returnIndex_route_of_returnIndex (P : Measure Config) [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField}
    {Ω : Set Config}
    {u : Plane} (σ : Bool)
    (R₀ : ℕ)
    (h172 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
        (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
        (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
        (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
        ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
          returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) : ℤ) : ℝ)⁻¹ • toPlane (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ))))
        atTop (𝓝 (c • u)) ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) : ℤ) : ℝ)⁻¹ • toPlane (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)))))
        atTop (𝓝 (c • u)) := by
  filter_upwards [h172] with ξ h hU
  exact stepAsym_wPos_core _ hU (h hU).1 (h hU).2.2.1

/-- **Linear growth of `b_u` along the return times** (`tendsto_busemann_wPos_returnIndex`), with the
two-sided return times of the cross-section (`returnIndex_crossSection`) as the hypothesis `h172`: for `P_σ`-almost every `χ ∈ U` there is
`c > 0` with `n_m⁻¹ b_{u_σ}(w_0, w_{n_m}) → c μ(u_J)` as `m → ±∞`. By the asymptotics of `w_{n_m}`, `w_{n_m} = n_m c u_J + o(n_m)`; the
segment bound for the nodes `K(ω) ∋ u_σ` (transferred to `P_σ` by `π_Ω # P_σ ≪ P`) puts `b_u(w_0, w_{n_m})`
within `o(n_m)` of the interval between `a(w_{n_m} - w_0)` and `b(w_{n_m} - w_0)`, and `a(u_J) = b(u_J) = μ(u_J)`. -/
theorem tendsto_busemann_wPos_returnIndex_route_of_returnIndex (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (h172 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
        (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
        (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
        (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
        ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
          returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ) : ℤ) : ℝ)⁻¹ *
          D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (m : ℤ))))
        atTop (𝓝 (c * μ.1 u)) ∧
      Tendsto (fun m : ℕ => ((returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) : ℤ) : ℝ)⁻¹ *
          D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)))))
        atTop (𝓝 (c * μ.1 u)) := by
  obtain ⟨-, -, -, -, -, hac⟩ := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  obtain ⟨ha, hb, -⟩ := gapDirection_apply_eq_route P hP hab hμ hu
  have h176 := tendsto_wPos_returnIndex_route_of_returnIndex P σ R₀ h172
  have hseg := ae_of_ae_map (crossMeas_measurable_ω D).aemeasurable
    (hac.ae_le (ae_nodes_segment_route P hP hab hGa hGb hD))
  filter_upwards [h172, h176, hseg] with ξ h hw hs hU
  obtain ⟨c, hc, hp, hm⟩ := hw hU
  have hω : ξ.ω ∈ Ω := hU.1.1.1.2.1
  have hnode : sideTime D ξ σ ∈ D.nodes ξ.ω := (pocketTight_sideTime_mem hΩ hω σ).1
  have hs' : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Vertex,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
        (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
          min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤
              D.b ξ.ω (sideTime D ξ σ) x y ∧
            D.b ξ.ω (sideTime D ξ σ) x y ≤
              max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n :=
    fun R ε hε => (hs R ε hε).mono fun n hn x y hx hy => hn _ hnode x y hx hy
  have hret := (h hU).2.2.1
  exact ⟨c, hc,
    stepAsym_tendsto_busemann ha hb (stepAsym_abs_tendsto_pos fun m => (hret m).1) _ hp hs',
    stepAsym_tendsto_busemann ha hb (stepAsym_abs_tendsto_neg fun m => (hret m).2) _ hm hs'⟩

/-- **Divergence of `K_U^{(m)}`** (`tendsto_stepCocycle`), with
the two-sided return times of the cross-section (`returnIndex_crossSection`) as the hypothesis `h172`: `K_U^{(m)}(χ) → +∞` as
`m → +∞` and `→ -∞` as `m → -∞`, for `P_σ`-almost every `χ ∈ U`. The vertices `w_0, w_{n_m}` of `Λ_*^σ(χ)` are
`ℓ(i_0), ℓ(j_m)` on the injective line `ℓ` (the line and the cocycle for `w_n`), `K_U^{(m)} = j_m - i_0` (signed step distance), and `b_u(ℓ i, ℓ j)` is
`T ≥ 0` for `i ≤ j` and `≤ 0` for `j ≤ i`; the sign of `n_m⁻¹ b_u(w_0, w_{n_m})` fixes the side of `j_m`, and
`‖w_{n_m}‖ → ∞` forces `|j_m - i_0| → ∞` (a bounded index window of `ℓ` is a finite set of vertices). -/
theorem tendsto_stepCocycle_route_of_returnIndex (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (h172 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
        (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
        (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
        (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
        ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
          returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j ) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (m : ℤ)) atTop atTop ∧
        Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (-(m : ℤ))) atTop atBot := by
  obtain ⟨-, -, hμpos⟩ := gapDirection_apply_eq_route P hP hab hμ hu
  have hu0 : u ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [endsOrder_gapDirection_norm hu]; exact one_ne_zero)
  have h176 := tendsto_wPos_returnIndex_route_of_returnIndex P σ R₀ h172
  have h177 := tendsto_busemann_wPos_returnIndex_route_of_returnIndex P hP hab hGm hGa hGb hD hG hΩ
    hμ hu σ hpos R₀ h172
  have hAC : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have h169 := (measurable_y0_wPos_route P hP hab hGa hGb hD hG hΩ hμ hu σ).2.2
  filter_upwards [h172, h176, h177, hAC.ae_le h169] with ξ h hw hb hy hU
  have hσ : ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ := hU.1.1
  have hω : ξ.ω ∈ Ω := hσ.1.2.1
  have hret := h hU
  obtain ⟨c, hc, hp, hm⟩ := hw hU
  obtain ⟨c', hc', hbp, hbm⟩ := hb hU
  obtain ⟨ℓ, hinj, hrange, hs, -, hcal, -⟩ :=
    lem_contour_bigeo_iii_route P hΩ hu σ hσ
  have hmem : ∀ k : ℤ, ∃ j : ℤ, ℓ j = wPos D G σ ξ k := fun k => by
    have := (hy hσ k 0).1
    rw [← hrange] at this
    exact this
  choose J hJ using hmem
  have hnu := pocketTight_sideTime_mem hΩ hω σ
  have hadd := (hΩ.path ξ.ω hω).additive _ (Ioo_subset_Icc_self hnu.2)
  have hzero : ∀ x : Vertex, D.b ξ.ω (sideTime D ξ σ) x x = 0 := fun x => by
    have := hadd x x x
    linarith
  have hnonneg : ∀ i j : ℤ, i ≤ j → 0 ≤ D.b ξ.ω (sideTime D ξ σ) (ℓ i) (ℓ j) := fun i j hij => by
    rw [← hcal i j hij]
    positivity
  have hnonpos : ∀ i j : ℤ, j ≤ i → D.b ξ.ω (sideTime D ξ σ) (ℓ i) (ℓ j) ≤ 0 := fun i j hji => by
    have h1 := hnonneg j i hji
    have h2 := hadd (ℓ i) (ℓ j) (ℓ i)
    rw [hzero] at h2
    linarith
  set nn : ℤ → ℤ := returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ
    with hnn
  have hK : ∀ k : ℤ, stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ k = J (nn k) - J 0 := fun k => by
    unfold stepCocycle
    rw [← hJ 0, ← hJ (nn k)]
    exact stepDist_lineField_eq_route D G σ ξ hinj hs _ _
  have hbJ : ∀ k : ℤ, D.b ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) (wPos D G σ ξ (nn k)) =
      D.b ξ.ω (sideTime D ξ σ) (ℓ (J 0)) (ℓ (J (nn k))) := fun k => by
    rw [hJ 0, hJ (nn k)]
  have hlim : 0 < c' * μ.1 u := mul_pos hc' hμpos
  have hv0 : c • u ≠ 0 := smul_ne_zero hc.ne' hu0
  refine ⟨?_, ?_⟩
  · have habs := stepAsym_tendsto_abs_index (ℓ := ℓ) (j := fun m : ℕ => J (nn (m : ℤ))) (J 0)
      (fun m => hJ (nn (m : ℤ)))
      (stepAsym_norm_tendsto (stepAsym_abs_tendsto_pos fun m => (hret.2.2.1 m).1) hv0 hp)
    have hgt : ∀ᶠ m : ℕ in atTop, J 0 < J (nn (m : ℤ)) := by
      have h1 := hbp.eventually (lt_mem_nhds hlim)
      filter_upwards [h1, eventually_ge_atTop 1] with m h1 hm1
      have hnm : (0 : ℝ) < ((nn (m : ℤ) : ℤ) : ℝ) := by
        have := (hret.2.2.1 m).1
        exact_mod_cast (by omega : (0 : ℤ) < nn (m : ℤ))
      by_contra hle
      rw [not_lt] at hle
      have h2 := hnonpos _ _ hle
      rw [← hbJ] at h2
      have h3 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnm.le) h2
      linarith
    exact (stepAsym_tendsto_sub_atTop habs hgt).congr fun m => (hK _).symm
  · have habs := stepAsym_tendsto_abs_index (ℓ := ℓ) (j := fun m : ℕ => J (nn (-(m : ℤ)))) (J 0)
      (fun m => hJ (nn (-(m : ℤ))))
      (stepAsym_norm_tendsto (stepAsym_abs_tendsto_neg fun m => (hret.2.2.1 m).2) hv0 hm)
    have hlt : ∀ᶠ m : ℕ in atTop, J (nn (-(m : ℤ))) < J 0 := by
      have h1 := hbm.eventually (lt_mem_nhds hlim)
      filter_upwards [h1, eventually_ge_atTop 1] with m h1 hm1
      have hnm : ((nn (-(m : ℤ)) : ℤ) : ℝ) < 0 := by
        have := (hret.2.2.1 m).2
        exact_mod_cast (by omega : nn (-(m : ℤ)) < 0)
      by_contra hle
      rw [not_lt] at hle
      have h2 := hnonneg _ _ hle
      rw [← hbJ] at h2
      have h3 := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hnm.le) h2
      linarith
    exact (stepAsym_tendsto_sub_atBot habs hlt).congr fun m => (hK _).symm

end AhlbergHoffman.A2.PartE
