/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessWalls
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairSides
public import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessAuxSymm
public import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessAuxGeometry
public import AhlbergHoffman.R418.Basic.Plane

/-!
# Helper lemmas: the excess of passage through the origin is `o(R)` once the walls satisfy (W)

Source: Part I, Section 7 ((7.3): choose two rational directions bracketing
`u` strictly, within a short arc, and let the arc shrink and `λ ↑ 1`).

* `exists_wall_data`: for a unit vector `u` and `δ > 0`, two lattice symmetries and staircase parameters whose
  directions `v₀`, `v₁` are within `δ` of `u`, at an acute angle, with `u` strictly between them;
* `tendsto_passExcess_div_of_walls`: for a configuration with rooted shape, the box estimate (M) and the wall estimate
  (W) in every lattice frame, the excess of passage through `0` is `o(R)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.OriginExcessAux

/-- **Wall data for a unit vector** (Part I, Section 7). For a unit vector `u` and `δ > 0` there are lattice symmetries
`σ i`, staircase parameters `0 ≤ b i ≤ a i` and unit vectors `v i`, the directions of `σ i (4 a i, 4 b i)`, within
`δ` of `u`, distinct, at an acute angle, with `u` a positive combination of them. -/
theorem exists_wall_data (u : Plane) (hu : ‖u‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (σ : Fin 2 → ℤ × ℤ ≃+ ℤ × ℤ) (a : Fin 2 → ℕ+) (b : Fin 2 → ℕ) (v : Fin 2 → Plane),
      (∀ i x y, grid.Adj (σ i x) (σ i y) ↔ grid.Adj x y) ∧ (∀ i, b i ≤ (a i : ℕ)) ∧
      (∀ i, v i = ‖toPlane (σ i (4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ)))‖⁻¹ •
        toPlane (σ i (4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ)))) ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, ‖v i - u‖ ≤ δ) ∧ v 0 ≠ v 1 ∧ 0 < inner ℝ (v 0) (v 1) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ u = c₁ • v 0 + c₂ • v 1 := by
  obtain ⟨q, hq0, hqδ, hne, hin, c₁, c₂, hc₁, hc₂, hu'⟩ := exists_bracketing_directions u hu δ hδ
  choose σ a b hσ hba hσq using fun i => exists_symm_stair (q i) (hq0 i)
  refine ⟨σ, a, b, fun i => unitDir (q i), hσ, hba, ?_, ?_, hqδ, hne, hin, c₁, c₂, hc₁, hc₂, hu'⟩
  · intro i
    have h4 : σ i (4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ)) = (4 : ℤ) • q i := by
      rw [← hσq i]
      have : ((4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ)) : ℤ × ℤ) = (4 : ℤ) • (((a i : ℕ) : ℤ), ((b i : ℕ) : ℤ)) := by
        ext <;> simp
      rw [this, map_zsmul]
    have hX : toPlane (q i) ≠ 0 := Shape.toPlane_ne_zero (hq0 i)
    dsimp only
    rw [h4, R418.toPlane_zsmul, norm_smul, smul_smul]
    have h44 : ((4 : ℤ) : ℝ) = 4 := by norm_num
    rw [h44, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    unfold unitDir
    congr 1
    have : ‖toPlane (q i)‖ ≠ 0 := norm_ne_zero_iff.2 hX
    field_simp
  · intro i
    have hX : toPlane (q i) ≠ 0 := Shape.toPlane_ne_zero (hq0 i)
    simp only [unitDir, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hX)

/-- **The excess of passage through the origin is `o(R)`** (Part I, Section 7). For a configuration with rooted
shape, the box estimate (M) and the wall estimate (W) in every lattice frame, for every unit vector `u`, every
`R n → ∞`, `p n = -R n u + O(1)` and terminals `z n` with `|z n| / R n → ∞`, `ẑ n → u`, the excess of passage from
`p n` to `z n` through `0` is `o(R n)`. -/
theorem tendsto_passExcess_div_of_walls (ω : Config) (μ : PlaneNorm)
    (hroot : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hM : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ x y : ℤ × ℤ, Shape.supNorm x ≤ A * R →
      Shape.supNorm y ≤ A * R → |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * R)
    (hwall : ∀ σ : ℤ × ℤ ≃+ ℤ × ℤ, (∀ x y, grid.Adj (σ x) (σ y) ↔ grid.Adj x y) →
      ∀ (a : ℕ+) (b : ℕ), b ≤ a → ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
        (passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b t)) : ℝ) -
            passageTime ω (σ (stairVertex a b 0)) (σ (stairVertex a b t)) ≤
          passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b 0)) ∧
        lam * passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b 0)) - C ≤
          (passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b t)) : ℝ) -
            passageTime ω (σ (stairVertex a b 0)) (σ (stairVertex a b t)))
    (u : Plane) (hu : ‖u‖ = 1) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) (p z : ℕ → ℤ × ℤ)
    (hp : ∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) :
    Tendsto (fun n => passExcess ω 0 (p n) (z n) / R n) atTop (𝓝 0) := by
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, passExcess ω 0 (p n) (z n) / R n ≤ ε := by
    intro ε hε
    obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (8 * (C + 1)) := ⟨_, rfl⟩
    have hηpos : 0 < η := by rw [hη]; positivity
    have hη' : η * (C + 1) = ε / 8 := by rw [hη]; field_simp
    obtain ⟨σ, a, b, v, hσ, hba, hv, hv1, hvu, hne, hin, hbr⟩ := exists_wall_data u hu η hηpos
    have hlam : 1 - η < 1 := by linarith
    have hN : ∀ i, 0 < 4 * (a i : ℕ) + 4 * b i := fun i => by have := (a i).pos; omega
    have hper : ∀ (i : Fin 2) (j : ℤ), σ i (stairVertex (a i) (b i) (j * (((⟨4 * (a i : ℕ) + 4 * b i, hN i⟩ : ℕ+) : ℕ) : ℤ))) =
        j • σ i (4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ)) := by
      intro i j
      have h1 : (((⟨4 * (a i : ℕ) + 4 * b i, hN i⟩ : ℕ+) : ℕ) : ℤ) = 4 * ((a i : ℕ) : ℤ) + 4 * ((b i : ℕ) : ℤ) := by
        push_cast; rfl
      rw [h1, stairVertex_period]
      have : ((j * (4 * ((a i : ℕ) : ℤ)), j * (4 * ((b i : ℕ) : ℤ))) : ℤ × ℤ) =
          j • (4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ)) := by ext <;> simp
      rw [this, map_zsmul]
    have h0 : ∀ i, σ i (stairVertex (a i) (b i) 0) = 0 := fun i => by
      have h := stairVertex_period (a i) (b i) 0
      simp only [zero_mul] at h
      rw [show stairVertex (a i) (b i) 0 = 0 from h]
      exact map_zero _
    have key := eventually_passExcess_le_of_two_walls ω μ hroot hM
      (fun i n => σ i (stairVertex (a i) (b i) n)) (fun i => ⟨4 * (a i : ℕ) + 4 * b i, hN i⟩)
      (fun i => σ i (4 * ((a i : ℕ) : ℤ), 4 * ((b i : ℕ) : ℤ))) v
      (fun i n => (hσ i _ _).2 (stairVertex_adj (a i) (b i) n))
      (fun i => (σ i).injective.comp (stairVertex_isLine_and_sides (a i) (b i) (hba i)).1.injective)
      h0 hper hv
      (fun i lam hlam => by
        obtain ⟨C, hC⟩ := hwall (σ i) (hσ i) (a i) (b i) (hba i) lam hlam
        exact ⟨C, fun s t hs ht => (hC s t hs ht).2⟩)
      hne hin u hu hbr R hR p z hp hz hzu (1 - η) (ε / 2) hlam (by positivity)
    have hi : ∀ i, μ.1 u - (1 - η) * μ.1 (v i) + μ.1 (u - v i) ≤ ε / 2 := by
      intro i
      have h1 : μ.1 u ≤ μ.1 (v i) + μ.1 (u - v i) := by
        have := map_add_le_add μ.1 (v i) (u - v i)
        rwa [add_sub_cancel] at this
      have h2 : μ.1 (v i) ≤ C := by
        have := hC (v i)
        rwa [hv1 i, mul_one] at this
      have h3 : μ.1 (u - v i) ≤ C * η :=
        (hC _).trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hvu i) hC0)
      have h5 : η * μ.1 (v i) ≤ η * C := mul_le_mul_of_nonneg_left h2 hηpos.le
      have h6 : 0 ≤ C * η := mul_nonneg hC0 hηpos.le
      nlinarith
    have hmax : max (μ.1 u - (1 - η) * μ.1 (v 0) + μ.1 (u - v 0))
        (μ.1 u - (1 - η) * μ.1 (v 1) + μ.1 (u - v 1)) ≤ ε / 2 := max_le (hi 0) (hi 1)
    filter_upwards [key, hR.eventually_gt_atTop 0] with n hn hRn
    have hRn' : (0 : ℝ) < R n := by exact_mod_cast hRn
    rw [div_le_iff₀ hRn']
    calc passExcess ω 0 (p n) (z n)
        ≤ (max (μ.1 u - (1 - η) * μ.1 (v 0) + μ.1 (u - v 0))
            (μ.1 u - (1 - η) * μ.1 (v 1) + μ.1 (u - v 1)) + ε / 2) * R n := hn
      _ ≤ (ε / 2 + ε / 2) * R n := mul_le_mul_of_nonneg_right (by linarith) hRn'.le
      _ = ε * R n := by ring
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
  · exact ha.trans_le (div_nonneg (passExcess_nonneg ω 0 (p n) (z n)) (Nat.cast_nonneg _))
  · filter_upwards [hbound (a / 2) (by positivity)] with n hn
    linarith

end AhlbergHoffman.Ordinary.OriginExcessAux
