/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.MetricAux
public import AhlbergHoffman.A2.PartA.FixedSlope.DriftAux
public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxMetric

/-!
# Fixed-slope uniqueness: boundary drift and Cesàro means of restricted cocycles

Deterministic facts: boundary sums dominate restricted passage times, restricted limit functions
are cocycles, and two cocycles with the same boundary drift have vanishing symmetric Cesàro means.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixedBoundarySum_succ (W : ℤ → ℝ) (j : ℤ) :
    fixedBoundarySum W (j + 1) = fixedBoundarySum W j + W j := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have h1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
    simp only [fixedBoundarySum, ite_eq_left hj, ite_eq_left h1]
    have : ((k : ℤ) + 1).toNat = k + 1 := by omega
    rw [this, Finset.sum_range_succ]
    simp
  · simp only [fixedBoundarySum, ite_eq_right (not_le.mpr hj)]
    by_cases hj1 : j + 1 = 0
    · have hj' : j = -1 := by omega
      subst hj'
      simp
    · have h1 : ¬ (0 ≤ j + 1) := by omega
      simp only [ite_eq_right h1]
      have hn : (-j).toNat = (-(j + 1)).toNat + 1 := by omega
      rw [hn, Finset.sum_range_succ]
      have : -(((-(j + 1)).toNat : ℕ) : ℤ) - 1 = j := by omega
      rw [this]
      ring

theorem fixed_boundary_sum_bound {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) (p : ℤ → fixedHalfPlane n a) :
    ∀ i j : ℤ, i ≤ j →
      (fixedRestrictedTime ω (fixedHalfPlane n a) (p i) (p j)).toReal ≤
        fixedBoundarySum (fun k =>
          (fixedRestrictedTime ω (fixedHalfPlane n a) (p k) (p (k + 1))).toReal) j -
        fixedBoundarySum (fun k =>
          (fixedRestrictedTime ω (fixedHalfPlane n a) (p k) (p (k + 1))).toReal) i := by
  intro i j hij
  have hfin := (fixed_restricted_metric hω hties n hn a).1
  induction j, hij using Int.leInduction with
  | base =>
    rw [fixedRestrictedTime_self]
    simp
  | succ j hij ih =>
    rw [fixedBoundarySum_succ]
    have htri := fixedRestrictedTime_triangle (ω := ω) (H := fixedHalfPlane n a) (p i) (p j)
      (p (j + 1))
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _ _, hfin _ _⟩) htri
    rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at h1
    linarith

theorem fixedRestrictedLimits_cocycle {ω : Config} {H : Set Z2} {g : ℕ → H} {B : H → H → ℝ}
    (hB : fixedRestrictedLimits ω H g B) (x y z : H) : B x z = B x y + B y z := by
  have h := (hB x y).add (hB y z)
  refine tendsto_nhds_unique (hB x z) (h.congr (fun k => ?_))
  ring

theorem fixedRestrictedLimits_self {ω : Config} {H : Set Z2} {g : ℕ → H} {B : H → H → ℝ}
    (hB : fixedRestrictedLimits ω H g B) (x : H) : B x x = 0 := by
  have h := hB x x
  simp only [sub_self] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem fixedRestrictedLimits_unique {ω : Config} {H : Set Z2} {g : ℕ → H}
    {B B' : H → H → ℝ} (hB : fixedRestrictedLimits ω H g B)
    (hB' : fixedRestrictedLimits ω H g B') : B = B' := by
  funext x y
  exact tendsto_nhds_unique (hB x y) (hB' x y)

/-- The boundary drift of a linear full ray in the half-plane. -/
theorem fixed_drift_of_linear
    {ω : Config} (hω : IsMetricConfig ω) (μ : PlaneNorm)
    (hshape : R418.UniformShape μ ω) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ s : ℝ, κ * |s| ≤ μ.1 (s • toPlane (fixedTau n)) - r (s • toPlane (fixedTau n)))
    (a : Z2) (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (S : ℤ → ℝ)
    (hbound : ∀ i j : ℤ, i ≤ j →
      (fixedRestrictedTime ω (fixedHalfPlane n a) (p i) (p j)).toReal ≤ S j - S i)
    (hS : ∃ m : ℝ, Tendsto (fun j : ℤ => (S j - m * j) / |(j : ℝ)|) cofinite (𝓝 0))
    (g : ℕ → fixedHalfPlane n a) (hg : IsRay ω (fixedUnderlying g))
    (hlinear : BusemannLinearTo ω (fixedUnderlying g) r)
    (B : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (hB : fixedRestrictedLimits ω (fixedHalfPlane n a) g B) :
    fixedBoundaryDrift r n p B := by
  obtain ⟨B', hB', hd⟩ := fixed_restricted_drift hω μ hshape r hr n hn hpos κ hκ hgap a p hp S
    hbound hS g hg hlinear
  rw [fixedRestrictedLimits_unique hB hB']
  exact hd

/-- Telescoping of the boundary increments of a cocycle. -/
theorem fixed_boundary_telescope {H : Set Z2} (p : ℤ → H) (D : H → H → ℝ)
    (hc : ∀ x y z, D x z = D x y + D y z) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, D (p k) (p (k + 1)) = D (p (-(N : ℤ))) (p ((N : ℤ) + 1)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert (((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih]
    · have e1 : -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := by push_cast; ring
      have e2 : ((N + 1 : ℕ) : ℤ) + 1 = (N : ℤ) + 1 + 1 := by push_cast; ring
      have e3 : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
      rw [e1, e2, e3]
      have k1 := hc (p (-((N : ℤ) + 1))) (p (-(N : ℤ))) (p ((N : ℤ) + 1 + 1))
      have k2 := hc (p (-(N : ℤ))) (p ((N : ℤ) + 1)) (p ((N : ℤ) + 1 + 1))
      linarith
    · simp only [Finset.mem_Icc]
      push_cast
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      push_cast
      omega

theorem fixed_cesaro_of_drift {n : Z2} {a : Z2} (r : Plane →L[ℝ] ℝ)
    (p : ℤ → fixedHalfPlane n a) (B₁ B₂ : fixedHalfPlane n a → fixedHalfPlane n a → ℝ)
    (h₁ : ∀ x y z, B₁ x z = B₁ x y + B₁ y z) (h₂ : ∀ x y z, B₂ x z = B₂ x y + B₂ y z)
    (z₁ : ∀ x, B₁ x x = 0) (z₂ : ∀ x, B₂ x x = 0)
    (d₁ : fixedBoundaryDrift r n p B₁) (d₂ : fixedBoundaryDrift r n p B₂) (σ : ℝ) :
    Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        σ * (B₁ (p k) (p (k + 1)) - B₂ (p k) (p (k + 1)))) / (2 * N + 1))
      atTop (𝓝 0) := by
  set D : fixedHalfPlane n a → fixedHalfPlane n a → ℝ := fun x y => B₁ x y - B₂ x y with hD
  have hDc : ∀ x y z, D x z = D x y + D y z := by
    intro x y z; simp only [hD]; rw [h₁ x y z, h₂ x y z]; ring
  have hDs : ∀ x y, D x y = - D y x := by
    intro x y
    have := hDc x y x
    have h0 : D x x = 0 := by simp [hD, z₁, z₂]
    linarith
  -- sublinear growth of D
  set u : ℤ → ℝ := fun j => |D (p 0) (p j)| / |(j : ℝ)| with hu
  have hu0 : Tendsto u cofinite (𝓝 0) := by
    have hs := d₁.add d₂
    rw [add_zero] at hs
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) hs
    simp only [hu, hD]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    have : B₁ (p 0) (p j) - B₂ (p 0) (p j) =
        (B₁ (p 0) (p j) - r (toPlane (j • fixedTau n))) -
          (B₂ (p 0) (p j) - r (toPlane (j • fixedTau n))) := by ring
    rw [this]
    exact abs_sub (B₁ (p 0) (p j) - r (toPlane (j • fixedTau n)))
      (B₂ (p 0) (p j) - r (toPlane (j • fixedTau n)))
  have hN1 : Tendsto (fun N : ℕ => (N : ℤ) + 1) atTop cofinite := by
    refine Tendsto.mono_right ?_ atTop_le_cofinite
    exact tendsto_atTop_atTop.2 fun b => ⟨b.toNat, fun N hN => by omega⟩
  have hN2 : Tendsto (fun N : ℕ => -(N : ℤ)) atTop cofinite := by
    refine Tendsto.mono_right ?_ atBot_le_cofinite
    exact tendsto_atTop_atBot.2 fun b => ⟨(-b).toNat, fun N hN => by omega⟩
  have hpos : Tendsto (fun N : ℕ => u ((N : ℤ) + 1)) atTop (𝓝 0) := hu0.comp hN1
  have hneg : Tendsto (fun N : ℕ => u (-(N : ℤ))) atTop (𝓝 0) := hu0.comp hN2
  have hsum : Tendsto (fun N : ℕ => |σ| * (u ((N : ℤ) + 1) + u (-(N : ℤ)))) atTop (𝓝 0) := by
    simpa using (hpos.add hneg).const_mul |σ|
  refine squeeze_zero_norm (fun N => ?_) hsum
  rw [← Finset.mul_sum]
  have hsub : ∀ k, B₁ (p k) (p (k + 1)) - B₂ (p k) (p (k + 1)) = D (p k) (p (k + 1)) := fun k => rfl
  simp_rw [hsub]
  rw [fixed_boundary_telescope p D hDc N]
  have hd1 : D (p (-(N : ℤ))) (p ((N : ℤ) + 1)) =
      -D (p 0) (p (-(N : ℤ))) + D (p 0) (p ((N : ℤ) + 1)) := by
    rw [hDc (p (-(N : ℤ))) (p 0) (p ((N : ℤ) + 1)), hDs (p (-(N : ℤ))) (p 0)]
  rw [hd1]
  have hden : (0 : ℝ) < 2 * N + 1 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : |D (p 0) (p ((N : ℤ) + 1))| ≤ u ((N : ℤ) + 1) * (2 * N + 1) := by
    simp only [hu]
    have hj : |(((N : ℤ) + 1 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
    rw [hj]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := abs_nonneg (D (p 0) (p ((N : ℤ) + 1)))
    nlinarith
  have e2 : |D (p 0) (p (-(N : ℤ)))| ≤ u (-(N : ℤ)) * (2 * N + 1) := by
    simp only [hu]
    have hj : |((-(N : ℤ) : ℤ) : ℝ)| = (N : ℝ) := by
      push_cast
      rw [abs_neg, abs_of_nonneg hN]
    rw [hj]
    by_cases hN0 : (N : ℝ) = 0
    · have hN0' : N = 0 := by exact_mod_cast hN0
      subst hN0'
      simp [z₁, z₂, hD]
    · have hNp : 0 < (N : ℝ) := lt_of_le_of_ne hN (Ne.symm hN0)
      rw [div_mul_eq_mul_div, le_div_iff₀ hNp]
      have := abs_nonneg (D (p 0) (p (-(N : ℤ))))
      nlinarith
  have hab : |-D (p 0) (p (-(N : ℤ))) + D (p 0) (p ((N : ℤ) + 1))| ≤
      |D (p 0) (p (-(N : ℤ)))| + |D (p 0) (p ((N : ℤ) + 1))| := by
    calc _ ≤ |-D (p 0) (p (-(N : ℤ)))| + |D (p 0) (p ((N : ℤ) + 1))| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left (hab.trans (add_le_add e2 e1)) (abs_nonneg σ)
  nlinarith

end AhlbergHoffman.A2.PartA
