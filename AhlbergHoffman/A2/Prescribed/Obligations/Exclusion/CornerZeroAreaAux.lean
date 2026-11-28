/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Plane
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# Helpers for the zero face area at a corner

Deterministic helpers of `ae_faceSup_eq_zero_of_corner` (Part III, Section 4.3).

* `cornerZeroAreaAux_exists_axis`: a unit vector is a positive multiple of `a + β Rot a` for a signed
  coordinate unit vector `a` and some `|β| ≤ 1`;
* `cornerZeroAreaAux_apply_support`: every supporting form at the corner `u / μ u` takes the value `μ (c u)`
  on `c u`, `c > 0`;
* `cornerZeroAreaAux_tendsto_of_support_bounds`: normalized values squeezed between the values of supporting
  forms, which agree, converge (first kind of member);
* `cornerZeroAreaAux_tendsto_of_split`: a sequence converges when it converges along every subsequence on which
  a given dichotomy is constant;
* `cornerZeroAreaAux_tendsto_zero_of_little_o`, `cornerZeroAreaAux_tendsto_diff`: along scales `R n → ∞` and
  starts `x n = O (R n)`, an asymptotically linear field has normalized differences converging to the value of
  the form (second kind of member, for one fixed member).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A unit vector of the plane is a positive multiple of `a + β Rot a`, `a` a signed coordinate unit vector,
`|β| ≤ 1`. -/
theorem cornerZeroAreaAux_exists_axis (u : Plane) (hu : ‖u‖ = 1) :
    ∃ a : ℤ × ℤ, (a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) ∧ ∃ β : ℝ, |β| ≤ 1 ∧
      ∃ c : ℝ, 0 < c ∧ toPlane a + β • toPlane (rotZ a) = c • u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := hu
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
    simpa using h
  set s0 : ℝ := u 0 with hs0
  set s1 : ℝ := u 1 with hs1
  have hcoord : ∀ (a b : ℝ), (c : ℝ) → c * s0 = a → c * s1 = b →
      (!₂[a, b] : Plane) = c • u := by
    intro a b c h0 h1
    ext i
    fin_cases i
    · simpa [hs0] using h0.symm
    · simpa [hs1] using h1.symm
  -- the first coordinate is the larger one
  have key : ∀ (s t : ℝ), s ^ 2 + t ^ 2 = 1 → |t| ≤ |s| → s ≠ 0 := by
    intro s t h hle h0
    rw [h0, abs_zero] at hle
    have : t = 0 := abs_nonpos_iff.1 hle
    rw [h0, this] at h
    norm_num at h
  rcases le_total |s1| |s0| with h | h
  · have h0 : s0 ≠ 0 := key s0 s1 hsq h
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · refine ⟨(-1, 0), Or.inr (Or.inl rfl), s1 / s0, ?_, -1 / s0, ?_, ?_⟩
      · rw [abs_div, div_le_one (abs_pos.2 h0)]
        exact h
      · exact div_pos_of_neg_of_neg (by norm_num) hneg
      · have : (toPlane ((-1 : ℤ), (0 : ℤ)) + (s1 / s0) • toPlane (rotZ ((-1 : ℤ), (0 : ℤ)))) =
            !₂[-1, -(s1 / s0)] := by
          ext i
          fin_cases i <;> simp [toPlane, rotZ]
        rw [this]
        refine hcoord _ _ _ ?_ ?_
        · field_simp
        · field_simp
    · refine ⟨(1, 0), Or.inl rfl, s1 / s0, ?_, 1 / s0, ?_, ?_⟩
      · rw [abs_div, div_le_one (abs_pos.2 h0)]
        exact h
      · exact one_div_pos.2 hpos
      · have : (toPlane ((1 : ℤ), (0 : ℤ)) + (s1 / s0) • toPlane (rotZ ((1 : ℤ), (0 : ℤ)))) =
            !₂[1, s1 / s0] := by
          ext i
          fin_cases i <;> simp [toPlane, rotZ]
        rw [this]
        refine hcoord _ _ _ ?_ ?_
        · field_simp
        · field_simp
  · have h1 : s1 ≠ 0 := key s1 s0 (by linarith) h
    rcases lt_or_gt_of_ne h1 with hneg | hpos
    · refine ⟨(0, -1), Or.inr (Or.inr (Or.inr rfl)), -s0 / s1, ?_, -1 / s1, ?_, ?_⟩
      · rw [abs_div, abs_neg, div_le_one (abs_pos.2 h1)]
        exact h
      · exact div_pos_of_neg_of_neg (by norm_num) hneg
      · have : (toPlane ((0 : ℤ), (-1 : ℤ)) + (-s0 / s1) • toPlane (rotZ ((0 : ℤ), (-1 : ℤ)))) =
            !₂[-s0 / s1, -1] := by
          ext i
          fin_cases i <;> simp [toPlane, rotZ]
        rw [this]
        refine hcoord _ _ _ ?_ ?_
        · field_simp
        · field_simp
    · refine ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), -s0 / s1, ?_, 1 / s1, ?_, ?_⟩
      · rw [abs_div, abs_neg, div_le_one (abs_pos.2 h1)]
        exact h
      · exact one_div_pos.2 hpos
      · have : (toPlane ((0 : ℤ), (1 : ℤ)) + (-s0 / s1) • toPlane (rotZ ((0 : ℤ), (1 : ℤ)))) =
            !₂[-(-s0 / s1), 1] := by
          ext i
          fin_cases i <;> simp [toPlane, rotZ]
        rw [this]
        refine hcoord _ _ _ ?_ ?_
        · field_simp
        · field_simp

/-- Every supporting form at the corner `u / μ u` takes the value `μ (c u)` on `c u`, `c > 0`. -/
theorem cornerZeroAreaAux_apply_support {μ : PlaneNorm} {u : Plane} (hu : IsCornerDirection μ u)
    {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ supportSet μ ((μ.1 u)⁻¹ • u)) {c : ℝ} (hc : 0 < c) :
    ρ (c • u) = μ.1 (c • u) := by
  have hμ0 : μ.1 u ≠ 0 := by
    intro h0
    have h1 := hu.2.1
    rw [h0, inv_zero, zero_smul, map_zero] at h1
    exact zero_ne_one h1
  have h1 : ρ ((μ.1 u)⁻¹ • u) = 1 := hρ.2
  rw [map_smul, smul_eq_mul] at h1
  have h2 : ρ u = μ.1 u := by
    field_simp at h1
    exact h1
  rw [map_smul, smul_eq_mul, h2, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc]

/-- Normalized values squeezed, up to every `ε`, between the values at `w` of supporting forms which all take
the value `L` at `w`, converge to `L`. -/
theorem cornerZeroAreaAux_tendsto_of_support_bounds {S : Set (Plane →L[ℝ] ℝ)} {w : Plane} {L : ℝ}
    (hS : ∀ r ∈ S, r w = L) {g : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∃ r ∈ S, r w - ε ≤ g n) ∧ ∃ r ∈ S, g n ≤ r w + ε) :
    Tendsto g atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with n hn
  obtain ⟨⟨r₁, hr₁, h₁⟩, r₂, hr₂, h₂⟩ := hn
  rw [hS r₁ hr₁] at h₁
  rw [hS r₂ hr₂] at h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A sequence converges if it converges along every subsequence on which a given dichotomy is constant. -/
theorem cornerZeroAreaAux_tendsto_of_split {f : ℕ → ℝ} {L : ℝ} (P : ℕ → Prop)
    (hP : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, P (φ k)) → Tendsto (fun k => f (φ k)) atTop (𝓝 L))
    (hQ : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, ¬ P (φ k)) → Tendsto (fun k => f (φ k)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  by_contra hcon
  rw [Metric.tendsto_nhds] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  obtain ⟨φ, hφ, hφn⟩ := Filter.extraction_of_frequently_atTop hfreq
  by_cases hinf : ∃ᶠ k in atTop, P (φ k)
  · obtain ⟨ψ, hψ, hψP⟩ := Filter.extraction_of_frequently_atTop hinf
    have h := hP (φ ∘ ψ) (hφ.comp hψ) hψP
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h) ε hε).exists
    exact absurd hk (not_lt.2 (hφn (ψ k)))
  · rw [Filter.not_frequently] at hinf
    obtain ⟨N, hN⟩ := eventually_atTop.1 hinf
    have h := hQ (fun k => φ (k + N)) (fun a b hab => hφ (by omega)) (fun k => hN (k + N) (by omega))
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h) ε hε).exists
    exact absurd hk (not_lt.2 (hφn (k + N)))

/-- If `|g y| / |y| → 0` along cofinite sets, then along scales `R n → ∞` and sites `z n = O (R n)` the
normalized values `g (z n) / R n` tend to `0`. -/
theorem cornerZeroAreaAux_tendsto_zero_of_little_o {g : ℤ × ℤ → ℝ}
    (hg : Tendsto (fun y : ℤ × ℤ => |g y| / ‖toPlane y‖) cofinite (𝓝 0)) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {z : ℕ → ℤ × ℤ} {C : ℝ}
    (hz : ∀ᶠ n in atTop, ‖toPlane (z n)‖ ≤ C * R n) :
    Tendsto (fun n => g (z n) / R n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C' : ℝ := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ : ℝ := ε / (2 * C') with hδ
  have hδpos : 0 < δ := by positivity
  have hev : ∀ᶠ y in cofinite, dist (|g y| / ‖toPlane y‖) 0 < δ ∧ 0 < ‖toPlane y‖ :=
    (Metric.tendsto_nhds.1 hg δ hδpos).and (Shape.tendsto_norm_toPlane_cofinite.eventually_gt_atTop 0)
  have hfin := Filter.eventually_cofinite.1 hev
  obtain ⟨M₀, hM₀⟩ := (hfin.image (fun y => |g y|)).bddAbove
  set M : ℝ := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hbound : ∀ y, |g y| ≤ δ * ‖toPlane y‖ + M := by
    intro y
    by_cases hy : y ∈ {y | ¬ (dist (|g y| / ‖toPlane y‖) 0 < δ ∧ 0 < ‖toPlane y‖)}
    · have h1 : |g y| ≤ M₀ := hM₀ ⟨y, hy, rfl⟩
      have h2 : M₀ ≤ M := le_max_left _ _
      have h0 : 0 ≤ δ * ‖toPlane y‖ := by positivity
      linarith
    · have hy' : dist (|g y| / ‖toPlane y‖) 0 < δ ∧ 0 < ‖toPlane y‖ := by
        simpa using hy
      obtain ⟨h1, h2⟩ := hy'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ h2] at h1
      linarith
  have hRev : ∀ᶠ n in atTop, 0 < R n ∧ 2 * M / ε < R n :=
    (hR.eventually_gt_atTop 0).and (hR.eventually_gt_atTop (2 * M / ε))
  filter_upwards [hz, hRev] with n hzn hRn
  obtain ⟨hR0, hRM⟩ := hRn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR0, div_lt_iff₀ hR0]
  have h1 : ‖toPlane (z n)‖ ≤ C' * R n :=
    hzn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le)
  have h2 : δ * ‖toPlane (z n)‖ ≤ δ * (C' * R n) := mul_le_mul_of_nonneg_left h1 hδpos.le
  have h3 : δ * (C' * R n) = ε / 2 * R n := by
    rw [hδ]
    field_simp
  have h4 : M < ε / 2 * R n := by
    rw [div_lt_iff₀ hε] at hRM
    linarith
  have h5 := hbound (z n)
  linarith

/-- A sequence converges if it converges along every subsequence on which a finite-valued label is constant. -/
theorem cornerZeroAreaAux_tendsto_of_finite_labels {α : Type*} {f : ℕ → ℝ} {L : ℝ} (lab : ℕ → α)
    (hfin : (Set.range lab).Finite)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, lab (φ k) = lab (φ 0)) →
      Tendsto (fun k => f (φ k)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  by_contra hcon
  rw [Metric.tendsto_nhds] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  obtain ⟨φ, hφ, hφn⟩ := Filter.extraction_of_frequently_atTop hfreq
  have : Finite (Set.range lab) := hfin.to_subtype
  let g : ℕ → Set.range lab := fun k => ⟨lab (φ k), φ k, rfl⟩
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber g
  have hinf : ∃ᶠ k in atTop, g k = a := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 ha
  obtain ⟨ψ, hψ, hψa⟩ := Filter.extraction_of_frequently_atTop hinf
  have hconst : ∀ k, lab (φ (ψ k)) = lab (φ (ψ 0)) := fun k => by
    have h1 := congrArg Subtype.val (hψa k)
    have h2 := congrArg Subtype.val (hψa 0)
    exact h1.trans h2.symm
  have hlim := h (φ ∘ ψ) (hφ.comp hψ) hconst
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 hlim) ε hε).exists
  exact absurd hk (not_lt.2 (hφn (ψ k)))

/-- **Normalized differences of an asymptotically linear field.** If `f` is asymptotically linear to `ρ`
(`|f y - ρ y| / |y| → 0` along cofinite sets), `R n → ∞`, `x n = O (R n)` and
`(y n - x n) / R n → v`, then `(f (y n) - f (x n)) / R n → ρ v`. -/
theorem cornerZeroAreaAux_tendsto_diff {f : ℤ × ℤ → ℝ} {ρ : Plane →L[ℝ] ℝ}
    (hf : Tendsto (fun y : ℤ × ℤ => |f y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {x y : ℕ → ℤ × ℤ}
    (hC : ∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) {v : Plane}
    (hv : Tendsto (fun n => (R n)⁻¹ • (toPlane (y n) - toPlane (x n))) atTop (𝓝 v)) :
    Tendsto (fun n => (f (y n) - f (x n)) / R n) atTop (𝓝 (ρ v)) := by
  obtain ⟨C, hC⟩ := hC
  have hRpos : ∀ᶠ n in atTop, 0 < R n := hR.eventually_gt_atTop 0
  -- the sites `y n` are also `O (R n)`
  have hy : ∀ᶠ n in atTop, ‖toPlane (y n)‖ ≤ (C + (‖v‖ + 1)) * R n := by
    have hnorm : Tendsto (fun n => ‖(R n)⁻¹ • (toPlane (y n) - toPlane (x n))‖) atTop (𝓝 ‖v‖) :=
      hv.norm
    filter_upwards [hRpos, hnorm.eventually (gt_mem_nhds (lt_add_one ‖v‖))] with n hn hn'
    have h1 : ‖toPlane (y n) - toPlane (x n)‖ ≤ (‖v‖ + 1) * R n := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn] at hn'
      have := mul_lt_mul_of_pos_left hn' hn
      rw [mul_inv_cancel_left₀ hn.ne'] at this
      linarith
    have h2 : ‖toPlane (y n)‖ ≤ ‖toPlane (x n)‖ + ‖toPlane (y n) - toPlane (x n)‖ := by
      have := norm_add_le (toPlane (x n)) (toPlane (y n) - toPlane (x n))
      rwa [add_sub_cancel] at this
    have h3 := hC n
    linarith
  have hgx := cornerZeroAreaAux_tendsto_zero_of_little_o (g := fun y => f y - ρ (toPlane y)) hf hR
    (z := x) (C := C) (Eventually.of_forall hC)
  have hgy := cornerZeroAreaAux_tendsto_zero_of_little_o (g := fun y => f y - ρ (toPlane y)) hf hR
    (z := y) (C := C + (‖v‖ + 1)) hy
  have hρ : Tendsto (fun n => ρ ((R n)⁻¹ • (toPlane (y n) - toPlane (x n)))) atTop (𝓝 (ρ v)) :=
    (ρ.continuous.tendsto v).comp hv
  have hsum := (hgy.sub hgx).add hρ
  rw [zero_sub_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hRpos] with n hn
  simp only [map_smul, smul_eq_mul, map_sub]
  field_simp
  ring

end AhlbergHoffman.A2.Prescribed
