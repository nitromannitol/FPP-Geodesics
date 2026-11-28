/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.R418.Basic.Plane

/-!
# The cocycle-shape lemma: the finite net (deterministic part)

Let `f : ℤ² → ℝ` and a linear `R` satisfy `f(n q) / n → R(q)` for
every lattice `q`, and the Lipschitz-type bound
`|f y - f x| ≤ C |y - x| + ε (|x| + |y|) + K_ε`. Then `f(z) = R(z) + o(|z|)` uniformly
(`asympLinearTo_of_radial`): approximate a large `z` by `n q` with `q` in the finite box of
rounded directions (`Shape.exists_round`, `Shape.norm_sub_nsmul_le`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418

/-- A sequence with `u n / n → L` satisfies `|u n - n L| ≤ ε n + K`. -/
theorem exists_bound_of_tendsto_div {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, |u n - n * L| ≤ ε * n + K := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.sub_const L).abs.eventually
    (gt_mem_nhds (by simpa using hε)))
  refine ⟨∑ n ∈ Finset.range (N + 1), |u n - n * L|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), |u n - n * L| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hn : n ≤ N
  · have := Finset.single_le_sum (f := fun n => |u n - n * L|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
    have h1 := hN n hn.le
    have h2 : u n / n - L = (u n - n * L) / n := by field_simp
    rw [h2, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0] at h1
    linarith

/-- **Finite-net uniformity.** -/
theorem asympLinearTo_of_radial {f : ℤ × ℤ → ℝ} {R : Plane →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ v, |R v| ≤ C * ‖v‖)
    (hrad : ∀ q : ℤ × ℤ, Tendsto (fun n : ℕ => f (n • q) / n) atTop (𝓝 (R (toPlane q))))
    (hlip : ∀ ε > 0, ∃ K, ∀ x y : ℤ × ℤ,
      |f y - f x| ≤ C * ‖toPlane y - toPlane x‖ + ε * (‖toPlane x‖ + ‖toPlane y‖) + K) :
    AsympLinearTo f R := by
  classical
  -- reduce to an eventual bound `|f z - R z| ≤ ε |z|`
  suffices H : ∀ ε > 0, ∀ᶠ z in cofinite, |f z - R (toPlane z)| ≤ ε * ‖toPlane z‖ by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun z =>
      ha.trans_le (div_nonneg (abs_nonneg _) (norm_nonneg _)), fun a ha => ?_⟩
    filter_upwards [H (a / 2) (half_pos ha),
      Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0)] with z hz hpos
    rw [div_lt_iff₀ hpos]
    nlinarith [mul_pos ha hpos]
  intro ε hε
  -- parameters
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * C / ε + 1)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < M := by linarith [div_nonneg (by positivity : 0 ≤ 8 * C) hε.le]
    exact_mod_cast this.le
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hCM : C / M ≤ ε / 8 := by
    rw [div_le_iff₀ hMpos]
    have : 8 * C / ε ≤ M := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  set δ : ℝ := min (1 / 2) (ε / (16 * C + 16)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hCδ : 2 * C * δ ≤ ε / 8 := by
    have h1 : δ ≤ ε / (16 * C + 16) := min_le_right _ _
    have h2 : 2 * C * δ ≤ 2 * C * (ε / (16 * C + 16)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * C * (ε / (16 * C + 16)) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set ε₁ : ℝ := ε / 40 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨K₁, hK₁⟩ := hlip ε₁ hε₁0
  -- radial bounds on the finite box of directions
  choose K₂ hK₂0 hK₂ using fun q : ℤ × ℤ => exists_bound_of_tendsto_div (hrad q) hε₁0
  set B := Shape.box (M + 1) with hB
  set K₃ : ℝ := ∑ q ∈ B, K₂ q with hK₃
  have hK₃0 : 0 ≤ K₃ := Finset.sum_nonneg fun q _ => hK₂0 q
  have hev := Shape.tendsto_norm_toPlane_cofinite.eventually
    (eventually_ge_atTop (max (max 1 ((M : ℝ) / δ)) (8 * (|K₁| + K₃) / ε)))
  filter_upwards [hev] with z hz
  have hz1 : 1 ≤ ‖toPlane z‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
  have hz2 : (M : ℝ) / δ ≤ ‖toPlane z‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hz)
  have hz3 : 8 * (|K₁| + K₃) / ε ≤ ‖toPlane z‖ := (le_max_right _ _).trans hz
  have hzpos : 0 < ‖toPlane z‖ := by linarith
  set r := ‖toPlane z‖ with hr
  obtain ⟨q, hqB, hq⟩ := Shape.exists_round M hzpos
  set n : ℕ := ⌊r / M⌋₊ with hn
  have hn2 : (n : ℝ) ≤ r / M := Nat.floor_le (by positivity)
  have hn1 : (1 - δ) * (r / M) ≤ n := by
    have h1 : r / M - 1 < n := by
      have := Nat.lt_floor_add_one (r / M)
      linarith
    have h2 : 1 ≤ δ * (r / M) := by
      rw [div_le_iff₀ hδ0] at hz2
      rw [mul_div_assoc', le_div_iff₀ hMpos]
      linarith
    nlinarith
  have hd := Shape.norm_sub_nsmul_le hM1 hzpos hq hδ0.le hn1 hn2
  set d := ‖toPlane z - toPlane (n • q)‖ with hddef
  have hdr : d ≤ r / M + 2 * δ * r := hd
  have hrM : r / M ≤ r := div_le_self hzpos.le (by exact_mod_cast hM1)
  have hd2 : d ≤ 2 * r := by nlinarith
  have hnq : ‖toPlane (n • q)‖ ≤ 3 * r := by
    have := norm_le_insert' (toPlane (n • q)) (toPlane z)
    rw [norm_sub_rev] at this
    linarith
  have hnr : (n : ℝ) ≤ r := hn2.trans hrM
  -- the three error terms
  have e1 : |f z - f (n • q)| ≤ C * d + ε₁ * (3 * r + r) + K₁ := by
    have := hK₁ (n • q) z
    have h3 : ε₁ * (‖toPlane (n • q)‖ + ‖toPlane z‖) ≤ ε₁ * (3 * r + r) :=
      mul_le_mul_of_nonneg_left (by linarith) hε₁0.le
    linarith
  have e2 : |R (toPlane z) - R (toPlane (n • q))| ≤ C * d := by
    rw [← map_sub]; exact hR _
  have hqmem : q ∈ B := Shape.mem_box hqB
  have e3 : |f (n • q) - R (toPlane (n • q))| ≤ ε₁ * n + K₃ := by
    have := hK₂ q n
    rw [Shape.toPlane_nsmul, map_smul, smul_eq_mul]
    have hK : K₂ q ≤ K₃ := Finset.single_le_sum (fun q _ => hK₂0 q) hqmem
    linarith
  have hsplit : f z - R (toPlane z) = (f z - f (n • q)) - (R (toPlane z) - R (toPlane (n • q))) +
      (f (n • q) - R (toPlane (n • q))) := by ring
  have htri : |f z - R (toPlane z)| ≤ |f z - f (n • q)| + |R (toPlane z) - R (toPlane (n • q))| +
      |f (n • q) - R (toPlane (n • q))| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  have hCd : 2 * C * d ≤ ε / 2 * r := by
    have h1 : 2 * C * d ≤ 2 * C * (r / M + 2 * δ * r) := mul_le_mul_of_nonneg_left hdr (by positivity)
    have h2 : 2 * C * (r / M + 2 * δ * r) = 2 * (C / M) * r + 2 * (2 * C * δ) * r := by ring
    have h3 : 2 * (C / M) * r ≤ ε / 4 * r := mul_le_mul_of_nonneg_right (by linarith) hzpos.le
    have h4 : 2 * (2 * C * δ) * r ≤ ε / 4 * r := mul_le_mul_of_nonneg_right (by linarith) hzpos.le
    linarith
  have hK : |K₁| + K₃ ≤ ε / 8 * r := by
    rw [div_le_iff₀ hε] at hz3
    linarith
  have hε₁r : ε₁ * (3 * r + r) + ε₁ * n ≤ ε / 8 * r := by
    have := mul_le_mul_of_nonneg_left hnr hε₁0.le
    have h' : ε₁ * r = ε / 40 * r := by rw [hε₁]
    linarith
  nlinarith [le_abs_self K₁, mul_pos hε hzpos]

end AhlbergHoffman.R418
