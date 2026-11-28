/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.PlaneNorm
import AhlbergHoffman.Infra.Convex.Symmetry

/-!
# A coordinate cone bound for quarter-turn symmetric contact arcs
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA.ContactWidthAux

open AhlbergHoffman

theorem positive_sum_of_positive_coefficients {a b u₀ u₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < a * u₀ + b * u₁)
    (hy : |(-b * u₀ + a * u₁)| ≤ a * u₀ + b * u₁) :
    0 < u₀ + u₁ := by
  let x := a * u₀ + b * u₁
  let y := -b * u₀ + a * u₁
  let p := x + y
  let q := x - y
  have hy' : -x ≤ y ∧ y ≤ x := abs_le.mp hy
  have hp : 0 ≤ p := by dsimp [p]; linarith [hy'.1]
  have hq : 0 ≤ q := by dsimp [q]; linarith [hy'.2]
  have hpq : 0 < p + q := by dsimp [p, q]; linarith [hx]
  have hp_or_q : 0 < p ∨ 0 < q := by
    by_contra h
    push Not at h
    linarith
  have hcomb : 0 < a * p + b * q := by
    rcases hp_or_q with hp' | hq'
    · have h₁ := mul_pos ha hp'
      have h₂ := mul_nonneg (le_of_lt hb) hq
      linarith
    · have h₁ := mul_nonneg (le_of_lt ha) hp
      have h₂ := mul_pos hb hq'
      linarith
  have hidentity : (a ^ 2 + b ^ 2) * (u₀ + u₁) = a * p + b * q := by
    dsimp [p, q, x, y]
    ring
  have hD : 0 < a ^ 2 + b ^ 2 := by positivity
  by_contra hnot
  have hsum : u₀ + u₁ ≤ 0 := le_of_not_gt hnot
  have hprod := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD) hsum
  rw [hidentity] at hprod
  linarith

theorem exists_integerNormal_of_contactWidth {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ n : ℤ × ℤ,
      n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} : Set (ℤ × ℤ)) ∧
        ∀ u₀ u₁, 0 < a * u₀ + b * u₁ →
          |(-b * u₀ + a * u₁)| ≤ a * u₀ + b * u₁ →
            0 < (n.1 : ℝ) * u₀ + (n.2 : ℝ) * u₁ := by
  rcases lt_trichotomy a 0 with haNeg | haZero | haPos
  · rcases lt_trichotomy b 0 with hbNeg | hbZero | hbPos
    · refine ⟨(-1, -1), by simp, ?_⟩
      intro u₀ u₁ hx hy
      have hx' : 0 < (-a) * (-u₀) + (-b) * (-u₁) := by
        have heq : (-a) * (-u₀) + (-b) * (-u₁) = a * u₀ + b * u₁ := by ring
        rw [heq]
        exact hx
      have hy' : |(-(-b) * (-u₀) + (-a) * (-u₁))| ≤ (-a) * (-u₀) + (-b) * (-u₁) := by
        have heqL : -(-b) * (-u₀) + (-a) * (-u₁) = -b * u₀ + a * u₁ := by ring
        have heqR : (-a) * (-u₀) + (-b) * (-u₁) = a * u₀ + b * u₁ := by ring
        rw [heqL, heqR]
        exact hy
      have h := positive_sum_of_positive_coefficients (neg_pos.mpr haNeg)
        (neg_pos.mpr hbNeg) hx' hy'
      simpa using h
    · refine ⟨(-1, 0), by simp, ?_⟩
      intro u₀ u₁ hx _
      have hprod : 0 < a * u₀ := by simpa [hbZero] using hx
      have hu : u₀ < 0 := by
        by_contra h
        have hu0 : 0 ≤ u₀ := le_of_not_gt h
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_lt haNeg) hu0
        linarith
      simpa using (neg_pos.mpr hu)
    · refine ⟨(-1, 1), by simp, ?_⟩
      intro u₀ u₁ hx hy
      have hx' : 0 < (-a) * (-u₀) + b * u₁ := by
        have heq : (-a) * (-u₀) + b * u₁ = a * u₀ + b * u₁ := by ring
        rw [heq]
        exact hx
      have hy' : |(-b * (-u₀) + (-a) * u₁)| ≤ (-a) * (-u₀) + b * u₁ := by
        have heqL : -b * (-u₀) + (-a) * u₁ = -(-b * u₀ + a * u₁) := by ring
        have heqR : (-a) * (-u₀) + b * u₁ = a * u₀ + b * u₁ := by ring
        rw [heqL, abs_neg, heqR]
        exact hy
      have h := positive_sum_of_positive_coefficients (neg_pos.mpr haNeg) hbPos hx' hy'
      simpa using h
  · rcases lt_trichotomy b 0 with hbNeg | hbZero | hbPos
    · refine ⟨(0, -1), by simp, ?_⟩
      intro u₀ u₁ hx _
      have hprod : 0 < b * u₁ := by simpa [haZero] using hx
      have hu : u₁ < 0 := by
        by_contra h
        have hu1 : 0 ≤ u₁ := le_of_not_gt h
        have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hbNeg) hu1
        linarith
      simpa using (neg_pos.mpr hu)
    · exact False.elim (hab.elim (fun h => h haZero) (fun h => h hbZero))
    · refine ⟨(0, 1), by simp, ?_⟩
      intro u₀ u₁ hx _
      have hprod : 0 < b * u₁ := by simpa [haZero] using hx
      have hu : 0 < u₁ := by
        by_contra h
        have hu1 : u₁ ≤ 0 := le_of_not_gt h
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hbPos) hu1
        linarith
      simpa using hu
  · rcases lt_trichotomy b 0 with hbNeg | hbZero | hbPos
    · refine ⟨(1, -1), by simp, ?_⟩
      intro u₀ u₁ hx hy
      have hx' : 0 < a * u₀ + (-b) * (-u₁) := by
        have heq : a * u₀ + (-b) * (-u₁) = a * u₀ + b * u₁ := by ring
        rw [heq]
        exact hx
      have hy' : |(-(-b) * u₀ + a * (-u₁))| ≤ a * u₀ + (-b) * (-u₁) := by
        have heqL : -(-b) * u₀ + a * (-u₁) = -(-b * u₀ + a * u₁) := by ring
        have heqR : a * u₀ + (-b) * (-u₁) = a * u₀ + b * u₁ := by ring
        rw [heqL, abs_neg, heqR]
        exact hy
      have h := positive_sum_of_positive_coefficients haPos (neg_pos.mpr hbNeg) hx' hy'
      simpa using h
    · refine ⟨(1, 0), by simp, ?_⟩
      intro u₀ u₁ hx _
      have hprod : 0 < a * u₀ := by simpa [hbZero] using hx
      have hu : 0 < u₀ := by
        by_contra h
        have hu0 : u₀ ≤ 0 := le_of_not_gt h
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt haPos) hu0
        linarith
      simpa using hu
    · refine ⟨(1, 1), by simp, ?_⟩
      intro u₀ u₁ hx hy
      simpa using positive_sum_of_positive_coefficients haPos hbPos hx hy

theorem exists_axialDiagonal_pos_on_contactArc (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) :
    ∃ n : ℤ × ℤ,
      n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} : Set (ℤ × ℤ)) ∧
        ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1 := by
  have hr' : AhlbergHoffman.Convex.IsSupporting μ.1 r := hr
  have hbound : ∀ u ∈ AhlbergHoffman.Convex.contactArc μ.1 r,
      |r (AhlbergHoffman.Convex.rot u)| ≤ r u := by
    intro u hu
    exact AhlbergHoffman.Convex.abs_apply_rot_le μ.2
      (fun x => by simpa [planeRot] using hrot x) hr' hu
  let a := r (AhlbergHoffman.Convex.e0)
  let b := r (AhlbergHoffman.Convex.e1)
  have hrcoord (x : Plane) : r x = a * x 0 + b * x 1 := by
    calc
      r x = r (x 0 • AhlbergHoffman.Convex.e0 + x 1 • AhlbergHoffman.Convex.e1) := by
        exact congrArg r (AhlbergHoffman.Convex.decomp x)
      _ = x 0 * r AhlbergHoffman.Convex.e0 + x 1 * r AhlbergHoffman.Convex.e1 := by
        simp [map_add, map_smul, smul_eq_mul]
      _ = a * x 0 + b * x 1 := by simp [a, b, mul_comm]
  have hrotcoord (x : Plane) :
      r (AhlbergHoffman.Convex.rot x) = -a * x 1 + b * x 0 := by
    rw [hrcoord, AhlbergHoffman.Convex.rot_apply_zero, AhlbergHoffman.Convex.rot_apply_one]
    ring
  have hcoeff : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    have ha : a = 0 := by
      by_contra ha
      exact h (Or.inl ha)
    have hb : b = 0 := by
      by_contra hb
      exact h (Or.inr hb)
    apply hr'.ne_zero
    ext x
    rw [hrcoord x, ha, hb]
    simp
  obtain ⟨n, hn, hcone⟩ := exists_integerNormal_of_contactWidth hcoeff
  refine ⟨n, hn, ?_⟩
  intro u hu
  have hu' : u ∈ AhlbergHoffman.Convex.contactArc μ.1 r := hu
  rcases hu with ⟨huNorm, huContact⟩
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at huNorm
    norm_num at huNorm
  have hμu0 : μ.1 u ≠ 0 := by
    intro h
    exact hu0 (μ.2 u h)
  have hμu : 0 < μ.1 u := lt_of_le_of_ne (apply_nonneg μ.1 u) (Ne.symm hμu0)
  have hx : 0 < a * u 0 + b * u 1 := by
    rw [← hrcoord u, ← huContact]
    exact hμu
  have hy : |(-b * u 0 + a * u 1)| ≤ a * u 0 + b * u 1 := by
    calc
      |(-b * u 0 + a * u 1)| = |r (AhlbergHoffman.Convex.rot u)| := by
        rw [hrotcoord]
        have heq : -b * u 0 + a * u 1 = -(-a * u 1 + b * u 0) := by ring
        rw [heq, abs_neg]
      _ ≤ r u := hbound u hu'
      _ = a * u 0 + b * u 1 := hrcoord u
  exact hcone (u 0) (u 1) hx hy

end AhlbergHoffman.A2.PartA.ContactWidthAux
