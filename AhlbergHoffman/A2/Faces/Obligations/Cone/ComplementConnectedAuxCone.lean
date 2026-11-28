/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Cone.ComplementConnectedAux
public import AhlbergHoffman.Statements.ToPlane
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp

/-!
# The complement of a translated cone is connected: the cone argument

A functional `f` and a point `p` give the lattice half-plane `{w | f (toPlane w - p) < r}`
(`coneComplConn_halfplane_cone`). Two such half-planes with a common direction of recession meet
(`coneComplConn_exists_inter`). For a closed convex cone `C` containing a nonzero vector, a site
outside `p + C` lies in a half-plane missing `p + C` and meeting the half-plane
`{ρ₀ (toPlane w - p) < 0}` (`coneComplConn_exists_halfplane`); these combine to the connectivity
of the complement (`coneComplConn_main`). A cone reduced to the origin removes at most one site.
-/

public section

namespace AhlbergHoffman.A2.Faces

/-- The value of a linear form on the plane in coordinates. -/
theorem coneComplConn_apply (f : Plane →L[ℝ] ℝ) (x : Plane) :
    f x = f (EuclideanSpace.single 0 1) * x 0 + f (EuclideanSpace.single 1 1) * x 1 := by
  have hx : x = x 0 • (EuclideanSpace.single 0 1 : Plane) +
      x 1 • (EuclideanSpace.single 1 1 : Plane) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The value of a linear form at a lattice point in coordinates. -/
theorem coneComplConn_apply_toPlane (f : Plane →L[ℝ] ℝ) (w : ℤ × ℤ) :
    f (toPlane w) =
      f (EuclideanSpace.single 0 1) * w.1 + f (EuclideanSpace.single 1 1) * w.2 := by
  rw [coneComplConn_apply f (toPlane w)]
  simp [toPlane]

theorem coneComplConn_mem_iff (f : Plane →L[ℝ] ℝ) (p : Plane) (r : ℝ) (w : ℤ × ℤ) :
    f (toPlane w - p) < r ↔
      f (EuclideanSpace.single 0 1) * w.1 + f (EuclideanSpace.single 1 1) * w.2 < r + f p := by
  rw [map_sub, coneComplConn_apply_toPlane]
  constructor <;> intro h <;> linarith

/-- Lattice half-planes `{w | f (toPlane w - p) < r}` are connected. -/
theorem coneComplConn_halfplane_cone (f : Plane →L[ℝ] ℝ) (p : Plane) (r : ℝ) {u u' : ℤ × ℤ}
    (hu : f (toPlane u - p) < r) (hu' : f (toPlane u' - p) < r) :
    coneComplConn_Conn {w : ℤ × ℤ | f (toPlane w - p) < r} u u' := by
  have hset : {w : ℤ × ℤ | f (toPlane w - p) < r} =
      {w : ℤ × ℤ | f (EuclideanSpace.single 0 1) * w.1 +
        f (EuclideanSpace.single 1 1) * w.2 < r + f p} := by
    ext w
    exact coneComplConn_mem_iff f p r w
  rw [hset]
  exact coneComplConn_halfplane _ _ _ ((coneComplConn_mem_iff f p r u).1 hu)
    ((coneComplConn_mem_iff f p r u').1 hu')

theorem coneComplConn_err (F x y : ℝ) (h : |x - y| ≤ 1 / 2) : F * y ≤ F * x + |F| / 2 := by
  have h1 : F * (y - x) ≤ |F| * (1 / 2) :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg F))
  linarith

/-- Two lattice half-planes with a common direction of recession `v` meet. -/
theorem coneComplConn_exists_inter (f g : Plane →L[ℝ] ℝ) (p : Plane) (r s : ℝ) (v : Plane)
    (hf : f v < 0) (hg : g v < 0) :
    ∃ w : ℤ × ℤ, f (toPlane w - p) < r ∧ g (toPlane w - p) < s := by
  set F0 := f (EuclideanSpace.single 0 1) with hF0
  set F1 := f (EuclideanSpace.single 1 1) with hF1
  set G0 := g (EuclideanSpace.single 0 1) with hG0
  set G1 := g (EuclideanSpace.single 1 1) with hG1
  have hfv : F0 * v 0 + F1 * v 1 < 0 := by rw [← coneComplConn_apply f v]; exact hf
  have hgv : G0 * v 0 + G1 * v 1 < 0 := by rw [← coneComplConn_apply g v]; exact hg
  set m : ℝ := min (-(F0 * v 0 + F1 * v 1)) (-(G0 * v 0 + G1 * v 1)) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hmf : m ≤ -(F0 * v 0 + F1 * v 1) := min_le_left _ _
  have hmg : m ≤ -(G0 * v 0 + G1 * v 1) := min_le_right _ _
  set T : ℝ := |r + f p| + |s + g p| + |F0| + |F1| + |G0| + |G1| + 1 with hT
  have hT0 : 0 ≤ T := by positivity
  set t : ℝ := T / m with ht
  have htm : t * m = T := div_mul_cancel₀ T hm0.ne'
  have ht0 : 0 ≤ t := div_nonneg hT0 hm0.le
  have hr0 := abs_nonneg (r + f p)
  have hs0 := abs_nonneg (s + g p)
  have hr1 := neg_abs_le (r + f p)
  have hs1 := neg_abs_le (s + g p)
  have e0 := abs_nonneg F0
  have e1 := abs_nonneg F1
  have e2 := abs_nonneg G0
  have e3 := abs_nonneg G1
  refine ⟨(round (t * v 0), round (t * v 1)), ?_, ?_⟩
  · rw [coneComplConn_mem_iff]
    have h0 := coneComplConn_err F0 (t * v 0) _ (abs_sub_round (t * v 0))
    have h1 := coneComplConn_err F1 (t * v 1) _ (abs_sub_round (t * v 1))
    have h2 : t * m ≤ t * (-(F0 * v 0 + F1 * v 1)) := mul_le_mul_of_nonneg_left hmf ht0
    simp only
    nlinarith
  · rw [coneComplConn_mem_iff]
    have h0 := coneComplConn_err G0 (t * v 0) _ (abs_sub_round (t * v 0))
    have h1 := coneComplConn_err G1 (t * v 1) _ (abs_sub_round (t * v 1))
    have h2 : t * m ≤ t * (-(G0 * v 0 + G1 * v 1)) := mul_le_mul_of_nonneg_left hmg ht0
    simp only
    nlinarith

/-- A site outside `p + C`, for a closed convex cone `C` containing a nonzero vector, lies in a
half-plane missing `p + C` that meets the half-plane `{ρ₀ (toPlane w - p) < 0}`. -/
theorem coneComplConn_exists_halfplane (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (ρ₀ : Plane →L[ℝ] ℝ)
    (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x) (p : Plane) {c₀ : Plane} (hc₀ : c₀ ∈ C) (hc₀0 : c₀ ≠ 0)
    (z : ℤ × ℤ) (hz : toPlane z - p ∉ C) :
    ∃ (f : Plane →L[ℝ] ℝ) (r : ℝ), f (toPlane z - p) < r ∧
      (∀ w : ℤ × ℤ, f (toPlane w - p) < r → toPlane w - p ∉ C) ∧
      ∃ s : ℤ × ℤ, f (toPlane s - p) < r ∧ ρ₀ (toPlane s - p) < 0 := by
  obtain ⟨ℓ, u, hℓ, hu⟩ := geometric_hahn_banach_closed_point hCv hCc hz
  have h0C : (0 : Plane) ∈ C := by simpa using hCk c₀ hc₀ 0 le_rfl
  have hu0 : 0 < u := by simpa using hℓ 0 h0C
  have hρc : 0 < ρ₀ c₀ := hρ₀ c₀ hc₀ hc₀0
  have hℓc : ℓ c₀ ≤ 0 := by
    by_contra h
    push Not at h
    have h1 := hℓ ((|u| / ℓ c₀ + 1) • c₀) (hCk c₀ hc₀ _ (by positivity))
    rw [map_smul, smul_eq_mul] at h1
    have e : (|u| / ℓ c₀ + 1) * ℓ c₀ = |u| + ℓ c₀ := by field_simp
    rw [e] at h1
    linarith [le_abs_self u]
  refine ⟨-ℓ, -u, ?_, ?_, ?_⟩
  · simp only [neg_apply]
    linarith
  · intro w hw hwC
    have := hℓ _ hwC
    simp only [neg_apply] at hw
    linarith
  · set x : Plane := toPlane z - p with hx
    set t : ℝ := |ρ₀ x| / ρ₀ c₀ + 1 with ht
    have ht0 : 0 ≤ t := by positivity
    have hfv : (-ℓ) (x - t • c₀) < 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, neg_apply]
      nlinarith [mul_nonneg ht0 (neg_nonneg.2 hℓc)]
    have hgv : ρ₀ (x - t • c₀) < 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      have e : t * ρ₀ c₀ = |ρ₀ x| + ρ₀ c₀ := by
        rw [ht]; field_simp
      rw [e]
      linarith [le_abs_self (ρ₀ x)]
    obtain ⟨s, hs1, hs2⟩ := coneComplConn_exists_inter (-ℓ) ρ₀ p (-u) 0 (x - t • c₀) hfv hgv
    exact ⟨s, hs1, hs2⟩

theorem coneComplConn_toPlane_injective {a b : ℤ × ℤ} (h : toPlane a = toPlane b) : a = b := by
  have h0 := congrArg (fun x : Plane => x 0) h
  have h1 := congrArg (fun x : Plane => x 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

/-- **The complement of a translated pointed cone is connected in the lattice.** -/
theorem coneComplConn_main (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C)
    (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (ρ₀ : Plane →L[ℝ] ℝ)
    (hρ₀ : ∀ x ∈ C, x ≠ 0 → 0 < ρ₀ x) (p : Plane) (z z' : ℤ × ℤ) (hz : toPlane z - p ∉ C)
    (hz' : toPlane z' - p ∉ C) :
    coneComplConn_Conn {w : ℤ × ℤ | toPlane w - p ∉ C} z z' := by
  by_cases hC : ∃ c₀ ∈ C, c₀ ≠ 0
  · obtain ⟨c₀, hc₀, hc₀0⟩ := hC
    obtain ⟨f, r, hfz, hfd, s, hfs, hρs⟩ :=
      coneComplConn_exists_halfplane C hCc hCv hCk ρ₀ hρ₀ p hc₀ hc₀0 z hz
    obtain ⟨f', r', hfz', hfd', s', hfs', hρs'⟩ :=
      coneComplConn_exists_halfplane C hCc hCv hCk ρ₀ hρ₀ p hc₀ hc₀0 z' hz'
    have hS : ∀ w : ℤ × ℤ, ρ₀ (toPlane w - p) < 0 → toPlane w - p ∉ C := by
      intro w hw hwC
      by_cases h0 : toPlane w - p = 0
      · rw [h0] at hw
        simp at hw
      · exact absurd (hρ₀ _ hwC h0) (not_lt.2 hw.le)
    have h1 := coneComplConn_halfplane_cone f p r hfz hfs
    have h2 := coneComplConn_halfplane_cone ρ₀ p 0 hρs hρs'
    have h3 := coneComplConn_halfplane_cone f' p r' hfs' hfz'
    exact coneComplConn_trans (coneComplConn_mono h1 fun w hw => hfd w hw)
      (coneComplConn_trans (coneComplConn_mono h2 fun w hw => hS w hw)
        (coneComplConn_mono h3 fun w hw => hfd' w hw))
  · push Not at hC
    have hsub : {w : ℤ × ℤ | toPlane w - p ∈ C}.Subsingleton := by
      intro a ha b hb
      have ha' := hC _ ha
      have hb' := hC _ hb
      exact coneComplConn_toPlane_injective (by
        rw [sub_eq_zero] at ha' hb'
        rw [ha', hb'])
    exact coneComplConn_subsingleton hsub hz hz'

end AhlbergHoffman.A2.Faces
