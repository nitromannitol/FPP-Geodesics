/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.CutLowerAux

/-!
# Deterministic comparison above a horizontal cut

Walks that touch the cut row `-n` are charged a margin, and walks that stay above it have the
same cost in `V_n` and in `U`.
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace AhlbergHoffman.Bigeo.Part1

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀)

/-- Last-cut comparison with a margin, for walks that touch the row. -/
theorem last_cut_touch (U W : Config) (f : ℤ × ℤ → ℤ) (r : ℤ)
    (hstep : ∀ u v, grid.Adj u v → f u ≤ f v + 1)
    (heq : ∀ u v (h : grid.Adj u v), f v < r →
      W ⟨s(u, v), h⟩ = U ⟨s(u, v), h⟩)
    (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hadd : ∀ a b c, B a c = B a b + B b c)
    (hdom : ∀ a b, B a b ≤ (passageTime U a b : ℝ)) (m : ℝ)
    {a b : ℤ × ℤ} (p : grid.Walk a b) (hfa : f a < r)
    (hrow : ∀ z, f z = r → B a z + m ≤ (passageTime W a z : ℝ))
    (hb : f b ≤ r) (ht : ∃ z ∈ p.support, f z = r) :
    B a b + m ≤ (walkCost W p : ℝ) := by
  induction p using SimpleGraph.Walk.concatRec with
  | @Hnil u =>
    obtain ⟨z, hz, hfz⟩ := ht
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    omega
  | @Hconcat u v w p h ih =>
    by_cases hw : f w = r
    · exact (hrow w hw).trans (NNReal.coe_le_coe.mpr (Glue.passageTime_le W _))
    · have hw' : f w < r := lt_of_le_of_ne hb hw
      have hv : f v ≤ r := by have := hstep v w h; omega
      have ht' : ∃ z ∈ p.support, f z = r := by
        obtain ⟨z, hz, hfz⟩ := ht
        simp only [SimpleGraph.Walk.support_concat, List.mem_append,
          List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ⟨z, hz, hfz⟩
        · exact absurd hfz hw
      have hp := ih hfa hrow hv ht'
      have hedge := (hdom v w).trans
        (NNReal.coe_le_coe.mpr (Glue.passageTime_le U h.toWalk))
      have hc : (walkCost W (p.concat h) : ℝ) =
          (walkCost W p : ℝ) + (walkCost U h.toWalk : ℝ) := by
        rw [SimpleGraph.Walk.concat_eq_append, Glue.walkCost_append, NNReal.coe_add]
        congr 1
        simp [SimpleGraph.Adj.toWalk, walkCost, heq v w h hw']
      rw [hc, hadd u v w]
      linarith only [hp, hedge]

/-- An edge whose far endpoint is strictly above the row is unchanged by the cut. -/
theorem cutUpper_edge_eq (n : ℕ) (U : Config) (Ξ : AuxConfig)
    (u v : ℤ × ℤ) (h : grid.Adj u v) (hv : -(n : ℤ) < J.x2 v) :
    cutV J n U Ξ ⟨s(u, v), h⟩ = U ⟨s(u, v), h⟩ := by
  apply cutV_of_mem
  intro w hw
  have hu := cutLower_height_step J v u h.symm
  rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega

/-- Walks staying in the closed upper half have the same cost in `V_n` and `U`. -/
theorem cutV_walkCost_eq (n : ℕ) (U : Config) (Ξ : AuxConfig) {a b : ℤ × ℤ}
    (p : grid.Walk a b) (hp : ∀ z ∈ p.support, -(n : ℤ) ≤ J.x2 z) :
    walkCost (cutV J n U Ξ) p = walkCost U p := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    rw [Glue.walkCost_cons, Glue.walkCost_cons,
      ih (fun z hz => hp z (by simp [hz]))]
    congr 1
    apply cutV_of_mem
    intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hp _ (by simp)
    · exact hp _ (by simp)

/-- A walk starting in the closed upper half and reaching the closed lower half meets the row. -/
theorem exists_row_of_walk (n : ℕ) {a b : ℤ × ℤ} (p : grid.Walk a b)
    (ha : -(n : ℤ) ≤ J.x2 a) (h : ∃ z ∈ p.support, J.x2 z ≤ -(n : ℤ)) :
    ∃ z ∈ p.support, J.x2 z = -(n : ℤ) := by
  induction p with
  | nil =>
    obtain ⟨z, hz, hle⟩ := h
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, by simp, by omega⟩
  | @cons u v w hadj p ih =>
    by_cases hu : J.x2 u = -(n : ℤ)
    · exact ⟨u, by simp, hu⟩
    · obtain ⟨z, hz, hle⟩ := h
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · omega
      · have hstep := cutLower_height_step J u v hadj
        obtain ⟨z', hz', hz'e⟩ := ih (by omega) ⟨z, hz, hle⟩
        exact ⟨z', by simp [hz'], hz'e⟩

/-- Domination of the Busemann function on the cut row, with margin `γ n / 8`. -/
theorem cutUpper_row_margin (n : ℕ) {ρ : Plane →L[ℝ] ℝ} {γ K0 Kb : ℝ} (hγ : 0 < γ)
    (hgap : ∀ v : Plane, 0 ≤ ⟪J.F.e₂, v⟫ → γ * ‖v‖ ≤ μ.1 v + ρ v)
    {q : ℕ → ℤ × ℤ} {U : Config} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann U q B)
    (hb : ∀ a, |B 0 a - ρ (toPlane a)| ≤ (γ / 12) * ‖toPlane a‖ + Kb)
    (W : Config) {y : ℤ × ℤ} (hy : ‖toPlane y‖ ≤ (n : ℝ) / 4)
    (hn : 8 * (K0 + 2 * Kb) ≤ γ * n)
    (hW : ∀ z, J.x2 z = -(n : ℤ) →
      μ.1 (toPlane z - toPlane y) - γ / 12 * (‖toPlane y‖ + ‖toPlane z‖ + n) - K0 ≤
        (passageTime W y z : ℝ)) :
    ∀ z, J.x2 z = -(n : ℤ) → B y z + γ * n / 8 ≤ (passageTime W y z : ℝ) := by
  intro z hz
  have hz' : ⟪J.F.e₂, toPlane z⟫ = -(n : ℝ) := by
    rw [← J.F.snd_eq]
    change (J.x2 z : ℝ) = _
    rw [hz]; simp
  have hyi : |⟪J.F.e₂, toPlane y⟫| ≤ ‖toPlane y‖ := by
    simpa [J.F.norm_e₂] using abs_real_inner_le_norm J.F.e₂ (toPlane y)
  have hyi' := (abs_le.1 hyi).1
  have hv0 : ⟪J.F.e₂, toPlane y - toPlane z⟫ = ⟪J.F.e₂, toPlane y⟫ + n := by
    rw [inner_sub_right, hz']; ring
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd1 : ⟪J.F.e₂, toPlane y - toPlane z⟫ ≤ ‖toPlane y - toPlane z‖ := by
    simpa [J.F.norm_e₂] using real_inner_le_norm J.F.e₂ (toPlane y - toPlane z)
  have hgp := hgap (toPlane y - toPlane z) (by rw [hv0]; linarith)
  have hmu : μ.1 (toPlane y - toPlane z) = μ.1 (toPlane z - toPlane y) := by
    rw [← neg_sub, map_neg_eq_map]
  have hzn : ‖toPlane z‖ ≤ ‖toPlane y‖ + ‖toPlane y - toPlane z‖ := by
    have := norm_sub_le (toPlane y) (toPlane y - toPlane z)
    rwa [sub_sub_cancel] at this
  have hbz := (abs_le.1 (hb z)).2
  have hby := (abs_le.1 (hb y)).1
  have ha := R418.isBusemann_add hB 0 y z
  have hWz := hW z hz
  rw [map_sub ρ] at hgp
  set d := ‖toPlane y - toPlane z‖
  have hd : 3 * (n : ℝ) / 4 ≤ d := by linarith
  have h1 : γ * (‖toPlane y‖ + ‖toPlane z‖ + n) ≤ γ * (3 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.le
  have h2 : γ * (‖toPlane y‖ + ‖toPlane z‖) ≤ γ * (2 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.le
  have h3 : γ * (3 * (n : ℝ) / 4) ≤ γ * d := mul_le_mul_of_nonneg_left hd hγ.le
  rw [hmu] at hgp
  clear_value d
  have h4 : 0 ≤ γ * n := mul_nonneg hγ.le hnn
  linarith only [h1, h2, h3, h4, hgp, hbz, hby, ha, hWz, hn]

/-- A ray above the cut whose Busemann function is dominated on the row is a `V_n`-ray. -/
theorem cutUpper_ray_of_row_bound (n : ℕ) (U : Config) (Ξ : AuxConfig)
    {q : ℕ → ℤ × ℤ} (hq : IsRay U q) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann U q B)
    (habove : ∀ k, -(n : ℤ) < J.x2 (q k))
    (hrow : ∀ z, J.x2 z = -(n : ℤ) →
      B (q 0) z ≤ (passageTime (cutV J n U Ξ) (q 0) z : ℝ)) :
    IsRay (cutV J n U Ξ) q := by
  obtain ⟨hadj, hgeo⟩ := hq
  apply R418.Trap.isRay_of_sums hadj
  intro m
  suffices H : (passageTime (cutV J n U Ξ) (q 0) (q (0 + m)) : ℝ) =
      ∑ k ∈ Finset.range m, R418.Exist.wt (cutV J n U Ξ) (q (0 + k)) (q (0 + (k + 1))) by
    simpa only [Nat.zero_add] using H
  have hadj' : ∀ k, grid.Adj (q (0 + k)) (q (0 + (k + 1))) :=
    fun k => by simpa using hadj k
  have hcost : (walkCost (cutV J n U Ξ) (raySegment q hadj 0 m) : ℝ) =
      (walkCost U (raySegment q hadj 0 m) : ℝ) := by
    rw [R418.Exist.walkCost_raySegment, R418.Exist.walkCost_raySegment]
    apply Finset.sum_congr rfl
    intro k hk
    rw [cutUpper_edge_eq J n U Ξ _ _ _ (habove _)]
  have hcal := R418.isBusemann_calibration hB ⟨hadj, hgeo⟩ (show 0 ≤ 0 + m by omega)
  have hc : (walkCost (cutV J n U Ξ) (raySegment q hadj 0 m) : ℝ) = B (q 0) (q (0 + m)) := by
    rw [hcost, hgeo 0 m, hcal]
  have hlb : B (q 0) (q (0 + m)) ≤ (passageTime (cutV J n U Ξ) (q 0) (q (0 + m)) : ℝ) := by
    have : Nonempty (grid.Walk (q 0) (q (0 + m))) := ⟨raySegment q hadj 0 m⟩
    rw [hcal]
    apply NNReal.coe_le_coe.mpr
    apply le_ciInf
    intro p
    apply NNReal.coe_le_coe.mp
    rw [← hcal]
    exact last_cut_walk_lower U (cutV J n U Ξ) (fun z => -J.x2 z) (n : ℤ)
      (fun u v h => by have := cutLower_height_step J v u h.symm; omega)
      (fun u v h hv => cutUpper_edge_eq J n U Ξ u v h (by omega)) B
      (R418.isBusemann_add hB)
      (fun a b => (le_abs_self _).trans (R418.isBusemann_abs_le hB a b)) p
      (fun z hz => hrow z (by omega)) (by have := habove (0 + m); omega)
  have heq : (passageTime (cutV J n U Ξ) (q 0) (q (0 + m)) : ℝ) =
      (walkCost (cutV J n U Ξ) (raySegment q hadj 0 m) : ℝ) :=
    le_antisymm (NNReal.coe_le_coe.mpr (Glue.passageTime_le _ _)) (hc.symm ▸ hlb)
  rw [heq, R418.Exist.walkCost_raySegment]
  apply Finset.sum_congr rfl
  intro k hk
  simp [R418.Exist.wt, hadj k]

end AhlbergHoffman.Bigeo.Part1
