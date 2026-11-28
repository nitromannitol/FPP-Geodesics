/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.Shape.Bypass
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.R418.Basic.Plane

/-!
# Helper lemmas: directions of periodic walls and of far points

Source: Part I, Section 7 ("their tails have different asymptotic directions";
the outward radial extensions of `p`, `z`).

* `tendsto_normalize_of_approx`: if `x i = a i • q + O(1)` with `a i → ∞` and `q ≠ 0`, the normalized vectors
  `x i / |x i|` tend to `q / |q|` and `|x i| → ∞`;
* `tendsto_unitDir_wall`: the lattice points of a periodic wall have the limiting direction of its period `Q`.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.OriginExcessWallsAux

open AhlbergHoffman

/-- Adjacent lattice points are at Euclidean distance at most `1`. -/
theorem norm_toPlane_sub_le_one_of_adj {x y : ℤ × ℤ} (h : grid.Adj x y) : ‖toPlane x - toPlane y‖ ≤ 1 := by
  rw [← R418.toPlane_sub]
  refine (R418.norm_toPlane_le_abs_add_abs _).trans ?_
  rcases Shape.grid_adj_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a : (x - y).1 = -1 := by simp only [Prod.fst_sub]; omega
    have b : (x - y).2 = 0 := by simp only [Prod.snd_sub]; omega
    rw [a, b]; norm_num
  · have a : (x - y).1 = 1 := by simp only [Prod.fst_sub]; omega
    have b : (x - y).2 = 0 := by simp only [Prod.snd_sub]; omega
    rw [a, b]; norm_num
  · have a : (x - y).1 = 0 := by simp only [Prod.fst_sub]; omega
    have b : (x - y).2 = -1 := by simp only [Prod.snd_sub]; omega
    rw [a, b]; norm_num
  · have a : (x - y).1 = 0 := by simp only [Prod.fst_sub]; omega
    have b : (x - y).2 = 1 := by simp only [Prod.snd_sub]; omega
    rw [a, b]; norm_num

/-- Along a nearest-neighbour walk indexed by `ℤ`, `m` steps move at most distance `m`. -/
theorem norm_toPlane_wall_sub_le {w : ℤ → ℤ × ℤ} (hadj : ∀ n, grid.Adj (w n) (w (n + 1))) (a : ℤ) (m : ℕ) :
    ‖toPlane (w (a + m)) - toPlane (w a)‖ ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := norm_toPlane_sub_le_one_of_adj (hadj (a + m))
    have e : w (a + ((m + 1 : ℕ) : ℤ)) = w (a + m + 1) := by congr 1; push_cast; ring
    rw [e]
    calc ‖toPlane (w (a + m + 1)) - toPlane (w a)‖
        = ‖(toPlane (w (a + m + 1)) - toPlane (w (a + m))) + (toPlane (w (a + m)) - toPlane (w a))‖ := by
          congr 1; abel
      _ ≤ ‖toPlane (w (a + m + 1)) - toPlane (w (a + m))‖ + ‖toPlane (w (a + m)) - toPlane (w a)‖ :=
          norm_add_le _ _
      _ ≤ 1 + m := by
          rw [norm_sub_rev]
          exact add_le_add h ih
      _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring

/-- If `x i = a i • q + O(1)` with `a i → ∞` and `q ≠ 0`, then `x i / |x i| → q / |q|`. -/
theorem tendsto_normalize_of_approx {ι : Type*} {l : Filter ι} (a : ι → ℝ) (ha : Tendsto a l atTop)
    (x : ι → Plane) (q : Plane) (hq : q ≠ 0) (C : ℝ) (hB : ∀ᶠ i in l, ‖x i - a i • q‖ ≤ C) :
    Tendsto (fun i => ‖x i‖⁻¹ • x i) l (𝓝 (‖q‖⁻¹ • q)) := by
  have h1 : Tendsto (fun i => (a i)⁻¹ • x i) l (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun i => (a i)⁻¹ * C) l (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp ha).mul_const C
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hlim
    filter_upwards [hB, ha.eventually_gt_atTop 0] with i hi hpos
    have e : (a i)⁻¹ • x i - q = (a i)⁻¹ • (x i - a i • q) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hpos.le)
  have h2 : ContinuousAt (fun y : Plane => ‖y‖⁻¹ • y) q :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hq)).smul continuousAt_id
  refine (h2.tendsto.comp h1).congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with i hpos
  simp only [Function.comp_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, smul_smul]
  congr 1
  have : ‖x i‖ ≠ 0 ∨ ‖x i‖ = 0 := ne_or_eq _ _
  rcases this with h | h
  · field_simp
  · simp [norm_eq_zero.1 h]

/-- If `x i = a i • q + O(1)` with `a i → ∞` and `q ≠ 0`, then `|x i| → ∞`. -/
theorem tendsto_norm_atTop_of_approx {ι : Type*} {l : Filter ι} (a : ι → ℝ) (ha : Tendsto a l atTop)
    (x : ι → Plane) (q : Plane) (hq : q ≠ 0) (C : ℝ) (hB : ∀ᶠ i in l, ‖x i - a i • q‖ ≤ C) :
    Tendsto (fun i => ‖x i‖) l atTop := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  have h1 : Tendsto (fun i => a i * ‖q‖ - C) l atTop :=
    tendsto_atTop_add_const_right _ _ (ha.atTop_mul_const hq')
  refine tendsto_atTop_mono' l ?_ h1
  filter_upwards [hB, ha.eventually_gt_atTop 0] with i hi hpos
  have h2 : ‖a i • q‖ ≤ ‖x i‖ + ‖x i - a i • q‖ := by
    calc ‖a i • q‖ = ‖x i - (x i - a i • q)‖ := by congr 1; abel
      _ ≤ ‖x i‖ + ‖x i - a i • q‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at h2
  linarith

/-- A periodic wall through `0` which is injective has a nonzero period. -/
theorem wall_period_ne_zero {w : ℤ → ℤ × ℤ} {N : ℕ+} {Q : ℤ × ℤ} (hinj : Function.Injective w) (h0 : w 0 = 0)
    (hper : ∀ j : ℤ, w (j * (N : ℕ)) = j • Q) : Q ≠ 0 := by
  intro hQ
  have h1 := hper 1
  rw [hQ, smul_zero, ← h0] at h1
  have h2 := hinj h1
  have hN : (0 : ℤ) < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
  omega

/-- **The tail of a periodic wall has the direction of its period.** The lattice points `w k`, `k → ∞`, of a
nearest-neighbour walk with `w (j N) = j Q` satisfy `unitDir (w k) → Q / |Q|`. -/
theorem tendsto_unitDir_wall {w : ℤ → ℤ × ℤ} {N : ℕ+} {Q : ℤ × ℤ} (hadj : ∀ n, grid.Adj (w n) (w (n + 1)))
    (hper : ∀ j : ℤ, w (j * (N : ℕ)) = j • Q) (hQ : Q ≠ 0) :
    Tendsto (fun k : ℕ => unitDir (w (k : ℤ))) atTop (𝓝 (‖toPlane Q‖⁻¹ • toPlane Q)) := by
  have hNpos : 0 < (N : ℕ) := N.pos
  have ha : Tendsto (fun k : ℕ => (((k / (N : ℕ) : ℕ)) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * (N : ℕ), fun k hk => ?_⟩
    exact (Nat.le_div_iff_mul_le hNpos).2 hk
  refine tendsto_normalize_of_approx (fun k : ℕ => (((k / (N : ℕ) : ℕ)) : ℝ)) ha
    (fun k : ℕ => toPlane (w (k : ℤ))) (toPlane Q) (Shape.toPlane_ne_zero hQ) (N : ℕ)
    (Eventually.of_forall fun k => ?_)
  have hk : (k : ℤ) = ((k / (N : ℕ) : ℕ) : ℤ) * ((N : ℕ) : ℤ) + ((k % (N : ℕ) : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod k (N : ℕ))
    rw [Nat.cast_add, Nat.cast_mul] at h
    linarith
  have h1 := norm_toPlane_wall_sub_le hadj (((k / (N : ℕ) : ℕ) : ℤ) * ((N : ℕ) : ℤ)) (k % (N : ℕ))
  have e1 : w (((k / (N : ℕ) : ℕ) : ℤ) * ((N : ℕ) : ℤ) + ((k % (N : ℕ) : ℕ) : ℤ)) = w (k : ℤ) := by
    rw [← hk]
  have e2 : toPlane (w (((k / (N : ℕ) : ℕ) : ℤ) * ((N : ℕ) : ℤ))) =
      (((k / (N : ℕ) : ℕ)) : ℝ) • toPlane Q := by
    rw [hper, R418.toPlane_zsmul, Int.cast_natCast]
  rw [e1, e2] at h1
  refine h1.trans ?_
  exact_mod_cast (Nat.mod_lt k hNpos).le

/-- **Far points near a ray.** If `toPlane (p n) + R n • u = O(1)` for a unit vector `u` and `R n → ∞`, then
`unitDir (p n) → -u` and `|p n| → ∞`. -/
theorem tendsto_unitDir_of_approx {p : ℕ → ℤ × ℤ} {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {u : Plane}
    (hu : ‖u‖ = 1) (hp : ∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C) :
    Tendsto (fun n => unitDir (p n)) atTop (𝓝 (-u)) ∧ Tendsto (fun n => ‖toPlane (p n)‖) atTop atTop := by
  obtain ⟨C, hC⟩ := hp
  have hq : -u ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_neg, hu, norm_zero] at this
    exact one_ne_zero this
  have ha : Tendsto (fun n => (R n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have hB : ∀ n, ‖toPlane (p n) - (R n : ℝ) • (-u)‖ ≤ C := fun n => by
    rw [smul_neg, sub_neg_eq_add]
    exact hC n
  refine ⟨?_, tendsto_norm_atTop_of_approx _ ha (fun n => toPlane (p n)) (-u) hq C
    (Eventually.of_forall hB)⟩
  have := tendsto_normalize_of_approx _ ha (fun n => toPlane (p n)) (-u) hq C (Eventually.of_forall hB)
  rwa [norm_neg, hu, inv_one, one_smul] at this

end AhlbergHoffman.Ordinary.OriginExcessWallsAux
