/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Bad
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Extract

/-! # The piece skeleton of the long geodesic

`geodesicSkeleton` is the `PieceSkeleton` of the `N - 1` pieces between the
selected cuts of the geodesic `γ`: raw costs `Q_i`, the bad set of
`IsBadPiece`, the cut columns `⌊ξ₁ + 1/2⌋`, and a marked set and rows supplied by
the fine/row analysis.

`geodesicSkeleton_bounds` proves the cost, bad, jump and terminal clauses of
`PieceSkeleton.Bounds` from the metric event (the single-pair, length and all-pairs
bounds), the cut geometry of `Geometry.OccurrenceCuts` and the deficit gap on the cut
annulus. The remaining clauses (forward progress of unmarked pieces, constant rows across
unmarked neighbours, the marked count, the row variation and size) are the
explicit hypotheses `hstep`, `hadj`, `hmarked`, `hvar`, `hrowb`: they are the output
of the fine-direction and hysteresis analysis.
-/

@[expose] public noncomputable section

open Finset Set
open scoped NNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The piece skeleton of the cut pieces of a geodesic. -/
def geodesicSkeleton (ω : Config) {μ : PlaneNorm} (f : FlatFace μ) (U : Set Plane)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℕ) {K H : ℝ} {N : ℕ}
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (M : Finset ℕ) (k : ℕ → ℤ) : PieceSkeleton where
  m := N - 1
  raw i := rawCost ω f.h γ (cutVisit p i) (cutVisit p (i + 1))
  bad := (range (N - 1)).filter fun i => IsBadPiece U f.h n γ (cutVisit p i) (cutVisit p (i + 1))
  marked := M ∩ range (N - 1)
  col := cutColumn p
  row := k

/-- **The geometric clauses of the piece skeleton in the metric event.** -/
theorem geodesicSkeleton_bounds {ω : Config} {μ : PlaneNorm} (f : FlatFace μ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (hgeo : walkCost ω γ = passageTime ω 0 z)
    (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℕ} (hn : 0 < n) {K H : ℝ} {N : ℕ} (hN : 0 < N)
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hH10 : H < K / 10)
    (hres : ∀ s ∈ Icc (p.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates φ n γ s)
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) < K)
    {α b C₀ B : ℝ} (hbox : (γ.length : ℝ) ≤ (n : ℝ) ^ b)
    (hC₀ : 4 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * K ≤ C₀)
    (hall : ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) → (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) →
      planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
      μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime ω u v)
    (hsingle : |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| ≤ latticeL1 z ^ α)
    (hB : |μ.1 (toPlane z) - f.h (toPlane z)| ≤ B)
    {U : Set Plane} {c₁ : ℝ}
    (hgap : ∀ x, K / 2 / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖ →
      ‖x‖ ≤ ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * K) → x ∉ U → c₁ ≤ μ.1 x - f.h x)
    (he₁ : (n : ℝ) ^ α + 2 * muMax μ ≤ c₁ * n / 2) (he₂ : 3 * ((n : ℝ) ^ α + 2 * muMax μ) ≤ n)
    (M : Finset ℕ) (k : ℕ → ℤ) {q : ℕ} {A V Rmax : ℝ}
    (hstep : ∀ i ∈ range (N - 1), i ∉ M → cutColumn p i < cutColumn p (i + 1))
    (hq : ⌈2 * K⌉₊ + 1 ≤ q)
    (hadj : ∀ i, i + 1 < N - 1 → i ∉ M → i + 1 ∉ M → k i = k (i + 1))
    (hmarked : (M.card : ℝ) ≤ A)
    (hvar : ((∑ i ∈ range (N - 1 - 1), |k (i + 1) - k i| : ℤ) : ℝ) ≤ V)
    (hrowb : ∀ i, ((k i).natAbs : ℝ) ≤ Rmax)
    (htarget : 0 ≤ targetColumn φ n γ) :
    (geodesicSkeleton ω f U γ φ n p M k).Bounds (targetColumn φ n γ).toNat q (⌈2 * K⌉₊ + 1) n
      (((n : ℝ) ^ α + 2 * muMax μ) / n) (min (c₁ / 2) 1)
      (latticeL1 z ^ α + B + 2 * ((n : ℝ) ^ α + 2 * muMax μ)) A V Rmax := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hHK : H ≤ K := by
    have h0 := dist_nonneg.trans (dist_cutVisit_zero_le p hN); linarith
  have hK0 : 0 ≤ K := dist_nonneg.trans (dist_cutVisit_zero_le p hN)
  have hφ := norm_nonneg (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
  obtain ⟨hlow, htot⟩ := cut_skeleton_raw_bounds f γ hgeo φ hn hN p hHK hres hbox hC₀ hall
    hsingle hB
  have he : ((n : ℝ) ^ α + 2 * muMax μ) / n * n = (n : ℝ) ^ α + 2 * muMax μ := by
    field_simp
  have hboxv : ∀ j i, |toPlane (γ.getVert j) i| ≤ (n : ℝ) ^ b := fun j i =>
    (abs_coord_le_length γ j i).trans hbox
  have hdist : ∀ j j' : ℕ, dist (Geometry.walkCoordinates φ n γ j')
      (Geometry.walkCoordinates φ n γ j) ≤ 2 * K →
      planeL1 (toPlane (γ.getVert j') - toPlane (γ.getVert j)) ≤ C₀ * n := by
    intro j j' hj
    have h := planeL1_visits_le φ hnR γ j j'
    rw [← dist_eq_norm] at h
    calc _ ≤ 2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * n * (2 * K) := h.trans
          (mul_le_mul_of_nonneg_left hj (by positivity))
      _ = 4 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * K * n := by ring
      _ ≤ C₀ * n := mul_le_mul_of_nonneg_right hC₀ hnR.le
  have hcolJ : ((targetColumn φ n γ).toNat : ℤ) = targetColumn φ n γ := Int.toNat_of_nonneg htarget
  refine ⟨filter_subset _ _, inter_subset_right, ?_, ?_, htot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [neg_mul, he]
    exact hlow i hi
  · -- bad pieces pay `c n`
    intro i hi
    obtain ⟨hi', hbad⟩ := mem_filter.1 hi
    have hi'' := mem_range.1 hi'
    have hlt := cutVisit_lt p (h := i) (by omega)
    have hcast_i := cutVisit_cast p (show i < N by omega)
    have hcast_j := cutVisit_cast p (show i + 1 < N by omega)
    change min (c₁ / 2) 1 * n ≤ rawCost ω f.h γ (cutVisit p i) (cutVisit p (i + 1))
    apply bad_raw_penalty ω f.h f.dominated hgap γ hlt.le hnR _ _ he₁ he₂ hbad
    · -- the scaled displacement lies in the annulus
      have hdisp := p.displacement hH10 ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
      rw [← hcast_i, ← hcast_j] at hdisp
      have hwc : Geometry.walkCoordinates φ n γ (cutVisit p (i + 1)) -
          Geometry.walkCoordinates φ n γ (cutVisit p i) =
          φ ((1 / (n : ℝ)) • (toPlane (γ.getVert (cutVisit p (i + 1))) -
            toPlane (γ.getVert (cutVisit p i)))) := by
        rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast, ← map_sub,
          ← smul_sub]
      set w := (1 / (n : ℝ)) • (toPlane (γ.getVert (cutVisit p (i + 1))) -
        toPlane (γ.getVert (cutVisit p i)))
      rw [dist_comm, dist_eq_norm, hwc] at hdisp
      have hup := (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm (φ w)
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hup
      have hlo := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm w
      simp only [ContinuousLinearEquiv.coe_coe] at hlo
      have hφpos : 0 < ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ := by
        apply norm_pos_iff.2
        intro h0
        have h2 : φ (EuclideanSpace.single 0 1) = 0 := by
          have := congrArg (fun L : Plane →L[ℝ] (Fin 2 → ℝ) => L (EuclideanSpace.single 0 1)) h0
          simp at this
        have h3 := congrArg φ.symm h2
        simp only [ContinuousLinearEquiv.symm_apply_apply, map_zero] at h3
        have h4 := congrArg (fun x : Plane => x 0) h3
        simp at h4
      constructor
      · rw [div_le_iff₀ hφpos]; linarith [hdisp.1]
      · exact hup.trans (mul_le_mul_of_nonneg_left hdisp.2 hφ)
    · -- all pairs of visits inside the piece
      intro j j' hj hjj' hj'
      suffices hdj : dist (Geometry.walkCoordinates φ n γ j') (Geometry.walkCoordinates φ n γ j) ≤
          2 * K by
        have := hall _ _ (hboxv j) (hboxv j') (hdist j j' hdj)
        linarith
      have hin : ∀ t : ℕ, cutVisit p i ≤ t → t ≤ cutVisit p (i + 1) →
          dist (Geometry.walkCoordinates φ n γ t)
            (Geometry.walkCoordinates φ n γ (p.marks.time (⟨i, by omega⟩ : Fin N).succ)) ≤ K := by
        intro t ht ht'
        apply p.interval_ball hHK ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
        rw [← hcast_i, ← hcast_j]
        exact ⟨by exact_mod_cast ht, by exact_mod_cast ht'⟩
      have h1 := hin j hj (hjj'.trans hj')
      have h2 := hin j' (hj.trans hjj') hj'
      calc _ ≤ _ := dist_triangle_right _ _ _
        _ ≤ K + K := add_le_add h2 h1
        _ = 2 * K := by ring
  · -- unmarked pieces move forward
    intro i hi hm
    exact hstep i hi (fun h => hm (mem_inter.2 ⟨h, hi⟩))
  · -- unmarked pieces cross at most `q` walls
    intro i hi hm
    have hi' := mem_range.1 hi
    change i < N - 1 at hi'
    have hd := dist_cutVisit_succ_le p hHK (h := i) (by omega)
    have h := int_abs_le_ceil (abs_column_sub_le hd)
    change cutColumn p (i + 1) - cutColumn p i ≤ q
    have h' : |cutColumn p (i + 1) - cutColumn p i| ≤ (⌈2 * K⌉₊ : ℤ) + 1 := h
    have hq' : ((⌈2 * K⌉₊ : ℕ) : ℤ) + 1 ≤ q := by exact_mod_cast hq
    rw [abs_le] at h'
    omega
  · -- every piece jumps by at most `⌈2K⌉₊ + 1` columns
    intro i hi
    have hi' := mem_range.1 hi
    change i < N - 1 at hi'
    have hd := dist_cutVisit_succ_le p hHK (h := i) (by omega)
    have h := int_abs_le_ceil (abs_column_sub_le hd)
    exact_mod_cast h
  · -- the first column
    have hd := dist_cutVisit_zero_le p hN
    have h0 : Geometry.walkCoordinates φ n γ 0 = 0 := by
      have := Geometry.walkCoordinates_natCast φ n γ 0
      simp only [Nat.cast_zero, SimpleGraph.Walk.getVert_zero] at this
      rw [this]
      have hz : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
      rw [hz, smul_zero, map_zero]
    rw [h0] at hd
    have hcol := abs_column_sub_le (x := Geometry.walkCoordinates φ n γ (cutVisit p 0))
      (y := 0) (D := K) hd
    simp only [Pi.zero_apply, zero_add] at hcol
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
    rw [hfl, sub_zero] at hcol
    have h := int_abs_le_ceil (D := K) hcol
    have hK2 : (⌈K⌉₊ : ℤ) ≤ ⌈2 * K⌉₊ := by exact_mod_cast Nat.ceil_mono (by linarith)
    change |cutColumn p 0| ≤ ((⌈2 * K⌉₊ + 1 : ℕ) : ℤ)
    push_cast
    exact h.trans (by omega)
  · -- the last column
    have hd := dist_cutVisit_last_le p hHK hres hN
    have h := int_abs_le_ceil (abs_column_sub_le hd)
    change |((targetColumn φ n γ).toNat : ℤ) - cutColumn p (N - 1)| ≤ ((⌈2 * K⌉₊ + 1 : ℕ) : ℤ)
    rw [hcolJ]
    push_cast
    exact h
  · -- constant rows across unmarked neighbours
    intro i hi hm hm'
    exact hadj i hi (fun h => hm (mem_inter.2 ⟨h, mem_range.2 (by
      change i + 1 < N - 1 at hi; omega)⟩)) (fun h => hm' (mem_inter.2 ⟨h, mem_range.2 hi⟩))
  · exact (Nat.cast_le.2 (card_le_card inter_subset_left)).trans hmarked
  · exact hvar
  · exact hrowb

end AhlbergHoffman.Strict.R415.Recipes.Extraction
