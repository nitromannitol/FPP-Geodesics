/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Auxiliary steps for the calibration merger

* `merger_isBusemann_all`: a cocycle calibrating every member of a coalescing family of rays is the
  Busemann function of each member.
* `merger_exists_pos_defect`: if the first steps of the family are the only tight steps of a dominated
  cocycle, every ray other than the family member has a positive defect on a finite prefix.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-- An additive cocycle calibrating every member of a coalescing family of rays is the Busemann
function of each member. -/
theorem merger_isBusemann_all {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsRepresentedEnd ω H)
    {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hb : IsCocycle b) (hcal : ∀ x : ℤ × ℤ, Calibrates ω b (H x)) :
    ∀ x : ℤ × ℤ, IsBusemann ω (H x) b := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω (hH.isRay 0)
  have hBall (x : ℤ × ℤ) : IsBusemann ω (H x) B :=
    R418.IsBusemann.of_coalesce hB (hH.coalesce 0 x)
  have heq : b = B := by
    funext x y
    obtain ⟨i, j, hij⟩ := hH.coalesce x y
    have hmeet : H x i = H y j := by simpa only [add_zero] using hij 0
    have hbx : b x (H x i) = (passageTime ω x (H x i) : ℝ) := by
      simpa only [hH.apply_zero] using (hcal x).apply (Nat.zero_le i)
    have hby : b y (H x i) = (passageTime ω y (H x i) : ℝ) := by
      simpa only [hH.apply_zero, hmeet] using (hcal y).apply (Nat.zero_le j)
    have hBx : B x (H x i) = (passageTime ω x (H x i) : ℝ) := by
      simpa only [hH.apply_zero] using
        R418.isBusemann_calibration (hBall x) (hH.isRay x) (Nat.zero_le i)
    have hBy : B y (H x i) = (passageTime ω y (H x i) : ℝ) := by
      simpa only [hH.apply_zero, hmeet] using
        R418.isBusemann_calibration (hBall y) (hH.isRay y) (Nat.zero_le j)
    have hbadd := hb x y (H x i)
    have hBadd := R418.isBusemann_add hB x y (H x i)
    linarith only [hbadd, hBadd, hbx, hby, hBx, hBy]
  simpa only [heq] using hBall

/-- Positive defect of every other ray: a ray from `x` on which a dominated cocycle `b` has zero defect
at every prefix has only `b`-tight steps, hence follows the first steps of a compatible family whose
first steps are the only tight steps of `b`. -/
theorem merger_exists_pos_defect {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsRepresentedEnd ω H)
    {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hb : IsCocycle b) (hdom : IsDominated ω b)
    (htight : ∀ x y : ℤ × ℤ, IsTightSuccessor ω b x y → y = H x 1)
    (hcompat : ∀ x k j, H (H x k) j = H x (k + j)) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ)
    (hg : g ∈ rays ω x) (hne : g ≠ H x) :
    ∃ k : ℕ, b x (g k) < (passageTime ω x (g k) : ℝ) := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  obtain ⟨hg0, hgray⟩ := hg
  subst hg0
  have heq : ∀ k, b (g 0) (g k) = (passageTime ω (g 0) (g k) : ℝ) := fun k =>
    le_antisymm ((le_abs_self _).trans (hdom _ _)) (hcon k)
  obtain ⟨hadj, hsum⟩ := (R418.Exist.isRay_iff ω g).1 hgray
  have hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1)) := by
    intro k
    refine ⟨hadj k, ?_⟩
    have h1 := hsum 0 (k + 1)
    have h2 := hsum 0 k
    simp only [zero_add] at h1 h2
    rw [Finset.sum_range_succ, ← h2] at h1
    have hwt : R418.Exist.wt ω (g k) (g (k + 1)) = (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) := by
      simp [R418.Exist.wt, hadj k]
    have hadd := hb (g 0) (g k) (g (k + 1))
    rw [hwt] at h1
    linarith only [heq k, heq (k + 1), h1, hadd]
  have hgH : ∀ k, g k = H (g 0) k := by
    intro k
    induction k with
    | zero => exact (hH.apply_zero (g 0)).symm
    | succ k ih => rw [htight _ _ (hstep k), ih, hcompat (g 0) k 1]
  exact hne (funext hgH)

end AhlbergHoffman.A2.Faces
