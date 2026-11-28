/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Auxiliary definitions for `measure_isOccupied_eq_zero`

The countable family of angular cells `U n a b` of the row argument (Part IV, Section 6): for a lattice vector `n ≠ 0` and `a < b`, the unit directions `u` with
`⟨n, u⟩ > 0` and slope `σ u = ⟨Rot n, u⟩ / ⟨n, u⟩ ∈ (a, b)`, with the dyadic cell indices
`κ m u = ⌊2^m (σ u - a) / (b - a)⌋₊`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- The quarter-turn `n ↦ (-n₂, n₁)` of a lattice vector (the row direction `τ = Rot n`). -/
def noOccSite_rot (n : ℤ × ℤ) : ℤ × ℤ := (-n.2, n.1)

/-- The slope `σ u = ⟨Rot n, u⟩ / ⟨n, u⟩` of a direction. -/
noncomputable def noOccSite_slope (n : ℤ × ℤ) (u : Plane) : ℝ :=
  inner ℝ (toPlane (noOccSite_rot n)) u / inner ℝ (toPlane n) u

/-- The angular cell: unit directions in the open half circle `⟨n, u⟩ > 0` with slope in `(a, b)`. -/
def noOccSite_U (n : ℤ × ℤ) (a b : ℝ) : Set Plane :=
  {u | ‖u‖ = 1 ∧ 0 < inner ℝ (toPlane n) u ∧ a < noOccSite_slope n u ∧ noOccSite_slope n u < b}

/-- The dyadic cell index of depth `m`. -/
noncomputable def noOccSite_kappa (n : ℤ × ℤ) (a b : ℝ) (m : ℕ) (u : Plane) : ℕ :=
  ⌊(2 : ℝ) ^ m * (noOccSite_slope n u - a) / (b - a)⌋₊

theorem noOccSite_inner_toPlane (n : ℤ × ℤ) (u : Plane) :
    inner ℝ (toPlane n) u = u 0 * n.1 + u 1 * n.2 := by
  simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two]

theorem noOccSite_norm_sq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem noOccSite_measurable_slope (n : ℤ × ℤ) : Measurable (noOccSite_slope n) := by
  unfold noOccSite_slope
  exact (Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop))

theorem noOccSite_measurableSet_U (n : ℤ × ℤ) (a b : ℝ) : MeasurableSet (noOccSite_U n a b) := by
  have h1 : MeasurableSet {u : Plane | ‖u‖ = 1} :=
    measurableSet_eq_fun (Continuous.measurable (by fun_prop)) measurable_const
  have h2 : MeasurableSet {u : Plane | 0 < inner ℝ (toPlane n) u} :=
    measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  have h3 : MeasurableSet {u : Plane | a < noOccSite_slope n u} :=
    measurableSet_lt measurable_const (noOccSite_measurable_slope n)
  have h4 : MeasurableSet {u : Plane | noOccSite_slope n u < b} :=
    measurableSet_lt (noOccSite_measurable_slope n) measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem noOccSite_measurable_kappa (n : ℤ × ℤ) (a b : ℝ) (m : ℕ) :
    Measurable (noOccSite_kappa n a b m) := by
  unfold noOccSite_kappa
  exact Measurable.nat_floor (((noOccSite_measurable_slope n).sub_const a).const_mul _ |>.div_const _)


theorem noOccSite_alg {c x y x' y' : ℝ} (hc : 0 < c) (hx : 0 < x) (hx' : 0 < x')
    (h1 : x ^ 2 + y ^ 2 = c) (h2 : x' ^ 2 + y' ^ 2 = c) (h : y * x' = y' * x) :
    x = x' ∧ y = y' := by
  have hyy : x ^ 2 * y' ^ 2 = x' ^ 2 * y ^ 2 := by
    calc x ^ 2 * y' ^ 2 = (y' * x) ^ 2 := by ring
      _ = (y * x') ^ 2 := by rw [h]
      _ = x' ^ 2 * y ^ 2 := by ring
  have hxx : x ^ 2 = x' ^ 2 := by
    have h3 : x ^ 2 * c = x' ^ 2 * c := by
      calc x ^ 2 * c = x ^ 2 * (x' ^ 2 + y' ^ 2) := by rw [h2]
        _ = x' ^ 2 * (x ^ 2 + y ^ 2) := by nlinarith [hyy]
        _ = x' ^ 2 * c := by rw [h1]
    exact mul_right_cancel₀ hc.ne' h3
  have hxe : x = x' := (sq_eq_sq₀ hx.le hx'.le).1 hxx
  refine ⟨hxe, ?_⟩
  subst hxe
  have : (y' - y) * x = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · exact absurd h0 hx.ne'

theorem noOccSite_eq_of_slope_eq {n : ℤ × ℤ} (hn : n ≠ 0) {a b : ℝ} {u v : Plane}
    (hu : u ∈ noOccSite_U n a b) (hv : v ∈ noOccSite_U n a b)
    (h : noOccSite_slope n u = noOccSite_slope n v) : u = v := by
  obtain ⟨hu1, hux, -, -⟩ := hu
  obtain ⟨hv1, hvx, -, -⟩ := hv
  have hnu := noOccSite_norm_sq u
  have hnv := noOccSite_norm_sq v
  rw [hu1] at hnu
  rw [hv1] at hnv
  simp only [noOccSite_slope, noOccSite_rot, noOccSite_inner_toPlane] at h hux hvx
  push_cast at h hux hvx
  have hc : 0 < ((n.1 : ℝ)) ^ 2 + (n.2 : ℝ) ^ 2 := by
    rcases n with ⟨n1, n2⟩
    have : n1 ≠ 0 ∨ n2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hn (by simp [hcon.1, hcon.2])
    rcases this with h1 | h1
    · have : (0 : ℝ) < (n1 : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (n2 : ℝ) ^ 2 := by positivity
      positivity
  rw [div_eq_div_iff hux.ne' hvx.ne'] at h
  obtain ⟨hx, hy⟩ := noOccSite_alg hc hux hvx
    (by nlinarith [hnu]) (by nlinarith [hnv]) h
  have h0 : u 0 = v 0 := by
    have : u 0 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) = v 0 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
      have e1 : u 0 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) =
          (n.1 : ℝ) * (u 0 * n.1 + u 1 * n.2) - (n.2 : ℝ) * (u 0 * -(n.2 : ℝ) + u 1 * n.1) := by ring
      have e2 : v 0 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) =
          (n.1 : ℝ) * (v 0 * n.1 + v 1 * n.2) - (n.2 : ℝ) * (v 0 * -(n.2 : ℝ) + v 1 * n.1) := by ring
      rw [e1, e2, hx, hy]
    exact mul_right_cancel₀ hc.ne' this
  have h1 : u 1 = v 1 := by
    have : u 1 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) = v 1 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
      have e1 : u 1 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) =
          (n.2 : ℝ) * (u 0 * n.1 + u 1 * n.2) + (n.1 : ℝ) * (u 0 * -(n.2 : ℝ) + u 1 * n.1) := by ring
      have e2 : v 1 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) =
          (n.2 : ℝ) * (v 0 * n.1 + v 1 * n.2) + (n.1 : ℝ) * (v 0 * -(n.2 : ℝ) + v 1 * n.1) := by ring
      rw [e1, e2, hx, hy]
    exact mul_right_cancel₀ hc.ne' this
  ext i
  fin_cases i
  · exact h0
  · exact h1


theorem noOccSite_kappa_sep {n : ℤ × ℤ} (hn : n ≠ 0) {a b : ℝ} (hab : a < b) {u v : Plane}
    (hu : u ∈ noOccSite_U n a b) (hv : v ∈ noOccSite_U n a b) (huv : u ≠ v) :
    ∃ D : ℕ, ∀ m ≥ D, noOccSite_kappa n a b m u ≠ noOccSite_kappa n a b m v := by
  have hs : noOccSite_slope n u ≠ noOccSite_slope n v := fun h =>
    huv (noOccSite_eq_of_slope_eq hn hu hv h)
  suffices key : ∀ {u v : Plane}, u ∈ noOccSite_U n a b → v ∈ noOccSite_U n a b →
      noOccSite_slope n u < noOccSite_slope n v →
      ∃ D : ℕ, ∀ m ≥ D, noOccSite_kappa n a b m u ≠ noOccSite_kappa n a b m v by
    rcases lt_or_gt_of_ne hs with h | h
    · exact key hu hv h
    · obtain ⟨D, hD⟩ := key hv hu h
      exact ⟨D, fun m hm => (hD m hm).symm⟩
  intro u v hu hv h
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt
    ((b - a) / (noOccSite_slope n v - noOccSite_slope n u)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨D, fun m hm => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have h2m : (b - a) / (noOccSite_slope n v - noOccSite_slope n u) < 2 ^ m :=
    lt_of_lt_of_le hD (pow_le_pow_right₀ (by norm_num) hm)
  have h3 : b - a < 2 ^ m * (noOccSite_slope n v - noOccSite_slope n u) :=
    (div_lt_iff₀ (sub_pos.2 h)).1 h2m
  have hxa : 0 ≤ (2 : ℝ) ^ m * (noOccSite_slope n u - a) / (b - a) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hu.2.2.1.le)) hba.le
  have hy : (2 : ℝ) ^ m * (noOccSite_slope n u - a) / (b - a) + 1 <
      (2 : ℝ) ^ m * (noOccSite_slope n v - a) / (b - a) := by
    have : (2 : ℝ) ^ m * (noOccSite_slope n u - a) / (b - a) + 1 =
        ((2 : ℝ) ^ m * (noOccSite_slope n u - a) + (b - a)) / (b - a) := by
      field_simp
    rw [this, div_lt_div_iff_of_pos_right hba]
    nlinarith
  unfold noOccSite_kappa
  have h4 : ⌊(2 : ℝ) ^ m * (noOccSite_slope n u - a) / (b - a)⌋₊ + 1 ≤
      ⌊(2 : ℝ) ^ m * (noOccSite_slope n v - a) / (b - a)⌋₊ := by
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le hxa
    linarith
  omega

theorem noOccSite_kappa_cell {n : ℤ × ℤ} {a b : ℝ} (hab : a < b) (m : ℕ) {u w u' : Plane}
    (h1 : noOccSite_slope n u ≤ noOccSite_slope n w)
    (h2 : noOccSite_slope n w ≤ noOccSite_slope n u')
    (h : noOccSite_kappa n a b m u = noOccSite_kappa n a b m u') :
    noOccSite_kappa n a b m w = noOccSite_kappa n a b m u := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hm : ∀ {s t : ℝ}, s ≤ t → ⌊(2 : ℝ) ^ m * (s - a) / (b - a)⌋₊ ≤
      ⌊(2 : ℝ) ^ m * (t - a) / (b - a)⌋₊ := fun {s t} hst =>
    Nat.floor_mono (by gcongr)
  have e1 := hm h1
  have e2 := hm h2
  unfold noOccSite_kappa at h ⊢
  omega

theorem noOccSite_exists_mem_U {u : Plane} (hu : ‖u‖ = 1) :
    ∃ (n : ℤ × ℤ) (a b : ℚ), n ≠ 0 ∧ (a : ℝ) < b ∧ u ∈ noOccSite_U n a b := by
  have hsq := noOccSite_norm_sq u
  rw [hu] at hsq
  have hex : ∃ n : ℤ × ℤ, n ≠ 0 ∧ 0 < inner ℝ (toPlane n) u := by
    rcases lt_trichotomy (u 0) 0 with h | h | h
    · exact ⟨(-1, 0), by simp, by rw [noOccSite_inner_toPlane]; simp; linarith⟩
    · have h1 : u 1 ≠ 0 := by
        intro h1
        rw [h, h1] at hsq
        norm_num at hsq
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · exact ⟨(0, -1), by simp, by rw [noOccSite_inner_toPlane]; simp; linarith⟩
      · exact ⟨(0, 1), by simp, by rw [noOccSite_inner_toPlane]; simp; linarith⟩
    · exact ⟨(1, 0), by simp, by rw [noOccSite_inner_toPlane]; simp; linarith⟩
  obtain ⟨n, hn, hpos⟩ := hex
  obtain ⟨a, ha⟩ := exists_rat_lt (noOccSite_slope n u)
  obtain ⟨b, hb⟩ := exists_rat_gt (noOccSite_slope n u)
  exact ⟨n, a, b, hn, ha.trans hb, hu, hpos, ha, hb⟩

theorem noOccSite_not_parallel {n : ℤ × ℤ} (hn : n ≠ 0) {a b : ℝ} {u : Plane}
    (hu : u ∈ noOccSite_U n a b) : ¬ ∃ c : ℝ, toPlane (noOccSite_rot n) = c • u := by
  rintro ⟨c, hc⟩
  have h1 : inner ℝ (toPlane n) (toPlane (noOccSite_rot n)) = 0 := by
    rw [noOccSite_inner_toPlane]
    simp [toPlane, noOccSite_rot]
    ring
  rw [hc, inner_smul_right] at h1
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hu.2.1.ne'
  rw [hc0, zero_smul] at hc
  apply hn
  have e0 := congrArg (fun w : Plane => w 0) hc
  have e1 := congrArg (fun w : Plane => w 1) hc
  simp [toPlane, noOccSite_rot] at e0 e1
  exact Prod.ext e1 e0

end AhlbergHoffman.A2.EndBoundary
