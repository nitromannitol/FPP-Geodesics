/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.CutSkeleton
import AhlbergHoffman.Infra.Shape.Cylinder

/-! # Bad pieces, their penalty, and the cut columns

For an off-`𝒞₁` displacement in the fixed annulus, compactness gives a positive lower
bound for `μ(z) - h(z)`. For a unit backward `h`-excursion, split before, during, and
after the excursion; `μ ≥ |h|` gives raw cost at least `2n - 3e_n`.

* `rawCost_ge`, `rawCost_split`: the sharper lower bound `μ(Δ) - h(Δ) - e` and the
  additivity of raw costs at an intermediate visit.
* `IsBadPiece`: the scaled displacement is outside the open set `U` (a neighbourhood
  of the contact directions, so outside the cone `𝒞₁`), or the piece contains a
  backward `h`-excursion of `n` lattice units between two visits.
* `bad_raw_penalty`: a bad piece costs at least `c n`, `c = min (c₁/2) 1`, once
  `e ≤ c₁ n / 2` and `3e ≤ n`, where `c₁` is the deficit gap on the annulus.
* `cutColumn`, `targetColumn` and the jump bounds `|Δv| ≤ |Δξ₁| + 1`.
-/

@[expose] public noncomputable section

open Finset Set
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The sharp lower bound for a raw cost: `τ ≥ T ≥ μ(Δ) - e`. -/
theorem rawCost_ge {μ : PlaneNorm} (ω : Config) (h : Plane →L[ℝ] ℝ) {u v : ℤ × ℤ}
    (γ : grid.Walk u v) {i j : ℕ} (hij : i ≤ j) {e : ℝ}
    (hmetric : μ.1 (toPlane (γ.getVert j) - toPlane (γ.getVert i)) - e ≤
      passageTime ω (γ.getVert i) (γ.getVert j)) :
    μ.1 (toPlane (γ.getVert j) - toPlane (γ.getVert i)) - e -
      h (toPlane (γ.getVert j) - toPlane (γ.getVert i)) ≤ rawCost ω h γ i j := by
  have hp := Shape.passageTime_le_walkCost ω (Geometry.walkPiece γ hij)
  have hc := Geometry.walkPiece_cost ω γ hij
  have hp' : (passageTime ω (γ.getVert i) (γ.getVert j) : ℝ) ≤
      walkCost ω (Geometry.walkPiece γ hij) := NNReal.coe_le_coe.2 hp
  unfold rawCost
  linarith

/-- Raw costs are additive at an intermediate visit. -/
theorem rawCost_split (ω : Config) (h : Plane →L[ℝ] ℝ) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    (i k j : ℕ) : rawCost ω h γ i j = rawCost ω h γ i k + rawCost ω h γ k j := by
  unfold rawCost
  simp only [map_sub]
  ring

/-- A bad piece between visits `a ≤ b`. -/
def IsBadPiece (U : Set Plane) (h : Plane →L[ℝ] ℝ) (n : ℝ) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    (a b : ℕ) : Prop :=
  (1 / n) • (toPlane (γ.getVert b) - toPlane (γ.getVert a)) ∉ U ∨
    ∃ k k', a ≤ k ∧ k ≤ k' ∧ k' ≤ b ∧ h (toPlane (γ.getVert k') - toPlane (γ.getVert k)) ≤ -n

/-- **The penalty of a bad piece.** -/
theorem bad_raw_penalty {μ : PlaneNorm} (ω : Config) (h : Plane →L[ℝ] ℝ)
    (hh : ∀ x, h x ≤ μ.1 x) {U : Set Plane} {r R c₁ : ℝ}
    (hgap : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → x ∉ U → c₁ ≤ μ.1 x - h x)
    {u v : ℤ × ℤ} (γ : grid.Walk u v) {a b : ℕ} (hab : a ≤ b) {n e : ℝ} (hn : 0 < n)
    (hann : r ≤ ‖(1 / n) • (toPlane (γ.getVert b) - toPlane (γ.getVert a))‖ ∧
      ‖(1 / n) • (toPlane (γ.getVert b) - toPlane (γ.getVert a))‖ ≤ R)
    (hmetric : ∀ k k', a ≤ k → k ≤ k' → k' ≤ b →
      μ.1 (toPlane (γ.getVert k') - toPlane (γ.getVert k)) - e ≤
        passageTime ω (γ.getVert k) (γ.getVert k'))
    (he₁ : e ≤ c₁ * n / 2) (he₂ : 3 * e ≤ n) (hbad : IsBadPiece U h n γ a b) :
    min (c₁ / 2) 1 * n ≤ rawCost ω h γ a b := by
  have hsym : ∀ x, -h x ≤ μ.1 x := fun x => by
    have := hh (-x); rwa [map_neg, map_neg_eq_map] at this
  rcases hbad with hoff | ⟨k, k', hak, hkk', hk'b, hback⟩
  · -- off-cone displacement in the annulus
    set Δ := toPlane (γ.getVert b) - toPlane (γ.getVert a)
    have hg := hgap _ hann.1 hann.2 hoff
    have hscale : μ.1 ((1 / n) • Δ) - h ((1 / n) • Δ) = (μ.1 Δ - h Δ) / n := by
      rw [map_smul_eq_mul, map_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
      field_simp
    rw [hscale, le_div_iff₀ hn] at hg
    have hraw := rawCost_ge ω h γ hab (hmetric a b le_rfl hab le_rfl)
    have : c₁ * n / 2 ≤ rawCost ω h γ a b := by linarith
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le).trans (by linarith)
  · -- backward excursion: split before, during and after
    rw [rawCost_split ω h γ a k b, rawCost_split ω h γ k k' b]
    have h1 := rawCost_ge ω h γ hak (hmetric a k le_rfl hak (hkk'.trans hk'b))
    have h2 := rawCost_ge ω h γ hkk' (hmetric k k' hak hkk' hk'b)
    have h3 := rawCost_ge ω h γ hk'b (hmetric k' b (hak.trans hkk') hk'b le_rfl)
    have h1' := hh (toPlane (γ.getVert k) - toPlane (γ.getVert a))
    have h3' := hh (toPlane (γ.getVert b) - toPlane (γ.getVert k'))
    have h2' := hsym (toPlane (γ.getVert k') - toPlane (γ.getVert k))
    have : n ≤ rawCost ω h γ a k + (rawCost ω h γ k k' + rawCost ω h γ k' b) := by linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans (by linarith)

section Columns

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {K H : ℝ} {N : ℕ}

/-- The column of a cut: the nearest integer to its first frame coordinate. -/
def cutColumn (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (h : ℕ) : ℤ :=
  ⌊Geometry.walkCoordinates φ n γ (cutVisit p h) 0 + 1 / 2⌋

/-- The target column `j_n`. -/
def targetColumn (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) : ℤ :=
  ⌊Geometry.walkCoordinates φ n γ γ.length 0 + 1 / 2⌋

theorem abs_floor_half_sub_le (a b : ℝ) :
    ((|⌊a + 1 / 2⌋ - ⌊b + 1 / 2⌋| : ℤ) : ℝ) ≤ |a - b| + 1 := by
  have ha := Int.floor_le (a + 1 / 2)
  have ha' := Int.lt_floor_add_one (a + 1 / 2)
  have hb := Int.floor_le (b + 1 / 2)
  have hb' := Int.lt_floor_add_one (b + 1 / 2)
  push_cast
  rw [abs_le]
  rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> constructor <;> linarith

theorem abs_column_sub_le {x y : Fin 2 → ℝ} {D : ℝ} (hxy : dist x y ≤ D) :
    ((|⌊x 0 + 1 / 2⌋ - ⌊y 0 + 1 / 2⌋| : ℤ) : ℝ) ≤ D + 1 := by
  refine (abs_floor_half_sub_le _ _).trans ?_
  have : |x 0 - y 0| ≤ dist x y := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y 0
  linarith

/-- An integer of absolute value at most `D + 1` is at most `⌈D⌉₊ + 1`. -/
theorem int_abs_le_ceil {a : ℤ} {D : ℝ} (h : ((|a| : ℤ) : ℝ) ≤ D + 1) : |a| ≤ ⌈D⌉₊ + 1 := by
  have hc := Nat.le_ceil D
  have : ((|a| : ℤ) : ℝ) < (⌈D⌉₊ : ℝ) + 2 := by linarith
  have h2 : (|a| : ℤ) < (⌈D⌉₊ : ℤ) + 2 := by exact_mod_cast this
  omega

end Columns

end AhlbergHoffman.Strict.R415.Recipes.Extraction
