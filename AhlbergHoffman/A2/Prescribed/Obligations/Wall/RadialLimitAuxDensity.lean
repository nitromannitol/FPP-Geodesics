/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialLimitAuxGeometry
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.HalfwallDensity

/-!
# Choosing nearby halfwall centers
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A nonempty set of lattice points has a nearest point in the integer sup norm. -/
theorem radial_nearest_site (G : Set (ℤ × ℤ)) (hG : G.Nonempty) (x : ℤ × ℤ) :
    ∃ c ∈ G, ∀ d ∈ G, Shape.supNorm (c - x) ≤ Shape.supNorm (d - x) := by
  classical
  have hex : ∃ k : ℕ, ∃ c ∈ G, Shape.supNorm (c - x) = k := by
    obtain ⟨c, hc⟩ := hG
    exact ⟨_, c, hc, rfl⟩
  obtain ⟨c, hc, hck⟩ := Nat.find_spec hex
  refine ⟨c, hc, fun d hd => ?_⟩
  rw [hck]
  exact Nat.find_min' hex ⟨d, hd, rfl⟩

/-- The real sup norm of a lattice difference. -/
theorem radial_supNorm_sub (c x : ℤ × ℤ) :
    (Shape.supNorm (c - x) : ℝ) = max |(c.1 : ℝ) - x.1| |(c.2 : ℝ) - x.2| := by
  simp only [Shape.supNorm, Prod.fst_sub, Prod.snd_sub, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs,
    Int.cast_sub]

/-- A set with the density property has a choice of sites at distance `o(R)` from
any sequence of starting points in a linear box. -/
theorem radial_centers_of_density (G : Set (ℤ × ℤ))
    (hG : ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x : ℤ × ℤ, max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤ K * N →
        ∃ c ∈ G, max |(c.1 : ℝ) - x.1| |(c.2 : ℝ) - x.2| ≤ ε * N)
    (R : ℕ → ℝ) (x : ℕ → ℤ × ℤ) (hR : Tendsto R atTop atTop)
    (hx : ∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) :
    ∃ c : ℕ → ℤ × ℤ, (∀ n, c n ∈ G) ∧
      Tendsto (fun n => (R n)⁻¹ • (toPlane (c n) - toPlane (x n))) atTop (𝓝 0) := by
  classical
  have hne : G.Nonempty := by
    obtain ⟨N, hN⟩ := (hG 0 1 (by norm_num)).exists
    obtain ⟨c, hc, _⟩ := hN 0 (by simp)
    exact ⟨c, hc⟩
  choose c hc hmin using fun n => radial_nearest_site G hne (x n)
  refine ⟨c, hc, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hx
  let K : ℕ := ⌈max C 0⌉₊
  have hCK : C ≤ (K : ℝ) := (le_max_left C 0).trans (Nat.le_ceil (max C 0))
  have hceil : Tendsto (fun n => ⌈R n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp hR
  filter_upwards [(hG K (ε / 8) (by positivity)).filter_mono hceil,
    hR.eventually (eventually_ge_atTop 1)] with n hn hRn
  have hRpos : 0 < R n := lt_of_lt_of_le zero_lt_one hRn
  have hxbox : max |((x n).1 : ℝ)| |((x n).2 : ℝ)| ≤ K * (⌈R n⌉₊ : ℝ) := by
    calc
      _ = (Shape.supNorm (x n) : ℝ) := by
        simp only [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
      _ ≤ ‖toPlane (x n)‖ := Shape.supNorm_le_norm_toPlane _
      _ ≤ C * R n := hC n
      _ ≤ (K : ℝ) * R n := mul_le_mul_of_nonneg_right hCK hRpos.le
      _ ≤ (K : ℝ) * (⌈R n⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg K)
  obtain ⟨d, hd, hdist⟩ := hn (x n) hxbox
  have hnear : (Shape.supNorm (c n - x n) : ℝ) ≤ (ε / 8) * (⌈R n⌉₊ : ℝ) := by
    calc
      _ ≤ (Shape.supNorm (d - x n) : ℝ) := by exact_mod_cast hmin n d hd
      _ ≤ _ := by rwa [radial_supNorm_sub]
  have hceilbound : (⌈R n⌉₊ : ℝ) ≤ 2 * R n := by
    have := Nat.ceil_lt_add_one hRpos.le
    linarith only [this, hRn]
  rw [dist_zero_right, ← R418.toPlane_sub, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hRpos, inv_mul_eq_div, div_lt_iff₀ hRpos]
  have hnorm := R418.norm_toPlane_le_two_mul_supNorm (c n - x n)
  have hnear' := hnear.trans (mul_le_mul_of_nonneg_left hceilbound (by positivity : 0 ≤ ε / 8))
  nlinarith only [hnorm, hnear', mul_pos hε hRpos]

/-- Halfwall density supplies a common center sequence within `o(R)` of the start,
with one fixed bound for both words at every index. -/
theorem ae_radial_halfwall_centers (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (w₁ w₂ : List (ℤ × ℤ)), IsPeriodWord w₁ → IsPeriodWord w₂ →
      ∀ η : ℚ, 0 < η → η < 1 → ∃ M : ℕ,
      ∀ (R : ℕ → ℝ) (x : ℕ → ℤ × ℤ), Tendsto R atTop atTop →
        (∃ C : ℝ, ∀ n, ‖toPlane (x n)‖ ≤ C * R n) →
        ∃ c : ℕ → ℤ × ℤ,
          Tendsto (fun n => (R n)⁻¹ • (toPlane (c n) - toPlane (x n))) atTop (𝓝 0) ∧
          (∀ k i n : ℕ,
            (1 - (η : ℝ)) * (passageTime ω (staircaseLine (c k) w₁ (-(i : ℤ))) (c k) : ℝ) - M ≤
              (passageTime ω (staircaseLine (c k) w₁ (-(i : ℤ))) (staircaseLine (c k) w₁ n) : ℝ) -
                passageTime ω (c k) (staircaseLine (c k) w₁ n)) ∧
          (∀ k i n : ℕ,
            (1 - (η : ℝ)) * (passageTime ω (staircaseLine (c k) w₂ (-(i : ℤ))) (c k) : ℝ) - M ≤
              (passageTime ω (staircaseLine (c k) w₂ (-(i : ℤ))) (staircaseLine (c k) w₂ n) : ℝ) -
                passageTime ω (c k) (staircaseLine (c k) w₂ n)) := by
  filter_upwards [ae_halfwall_density P hP μ hμ] with ω hdensity
  intro w₁ w₂ hw₁ hw₂ η hη hη1
  obtain ⟨M, hM⟩ := hdensity w₁ w₂ hw₁ hw₂ η hη hη1
  refine ⟨M, fun R x hR hx => ?_⟩
  let G : Set (ℤ × ℤ) := {c |
    (∀ i n : ℕ, (1 - (η : ℝ)) * (passageTime ω (staircaseLine c w₁ (-(i : ℤ))) c : ℝ) - M ≤
      (passageTime ω (staircaseLine c w₁ (-(i : ℤ))) (staircaseLine c w₁ n) : ℝ) -
        passageTime ω c (staircaseLine c w₁ n)) ∧
    (∀ i n : ℕ, (1 - (η : ℝ)) * (passageTime ω (staircaseLine c w₂ (-(i : ℤ))) c : ℝ) - M ≤
      (passageTime ω (staircaseLine c w₂ (-(i : ℤ))) (staircaseLine c w₂ n) : ℝ) -
        passageTime ω c (staircaseLine c w₂ n))}
  have hG : ∀ (K : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x : ℤ × ℤ, max |(x.1 : ℝ)| |(x.2 : ℝ)| ≤ K * N →
        ∃ c ∈ G, max |(c.1 : ℝ) - x.1| |(c.2 : ℝ) - x.2| ≤ ε * N := by
    intro K ε hε
    filter_upwards [hM K ε hε] with N hN
    intro y hy
    obtain ⟨c, hdist, hc₁, hc₂⟩ := hN y hy
    exact ⟨c, ⟨hc₁, hc₂⟩, hdist⟩
  obtain ⟨c, hc, hlim⟩ := radial_centers_of_density G hG R x hR hx
  exact ⟨c, hlim, fun k => (hc k).1, fun k => (hc k).2⟩

end AhlbergHoffman.A2.Prescribed
