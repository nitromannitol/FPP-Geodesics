/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Pieces
public import AhlbergHoffman.Strict.Interfaces.MI
public import AhlbergHoffman.Strict.Statements.Roads.FlatFace
import AhlbergHoffman.Strict.MI.AllPairs.Geometry
import AhlbergHoffman.Strict.MI.Rate.Lattice

/-! # The cut pieces of the long geodesic in the metric event

The selected cuts are an `OccurrenceCuts` structure on the frame coordinates
`walkCoordinates φ n γ` of the geodesic (the occurrence-time curve of
`Geometry/WalkPieces.lean`, scaled by `1/n`); its `N` cuts are vertex visits and
give the `N - 1` original pieces. `cutVisit` reads them as naturals.

`cut_skeleton_raw_bounds` consumes the three bounds of the metric event: the
all-pairs lower bound at lattice vertices of the box bounds every piece
and both terminal fragments below by `-e_n`, `e_n = n^α + 2μ_max`; the
single-pair bound and the deterministic endpoint defect `B` bound the
total; the geodesic-length bound puts every visited vertex in the box.
Lattice distances are controlled from frame distances by `2‖φ⁻¹‖`.
-/

@[expose] public noncomputable section

open Finset Set
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

theorem planeL1_le_two_norm (x : Plane) : planeL1 x ≤ 2 * ‖x‖ := by
  unfold planeL1
  have h0 := PiLp.norm_apply_le x 0
  have h1 := PiLp.norm_apply_le x 1
  rw [Real.norm_eq_abs] at h0 h1
  linarith

theorem planeL1_le_length {u v : ℤ × ℤ} (p : grid.Walk u v) :
    planeL1 (toPlane v - toPlane u) ≤ p.length := by
  induction p with
  | nil => simp [planeL1]
  | @cons a b c h p ih =>
    have hab := AllPairs.planeL1_adj h
    calc planeL1 (toPlane c - toPlane a)
        = planeL1 ((toPlane c - toPlane b) + (toPlane b - toPlane a)) := by congr 1; abel
      _ ≤ planeL1 (toPlane c - toPlane b) + planeL1 (toPlane b - toPlane a) :=
        Rate.planeL1_add_le _ _
      _ ≤ p.length + 1 := by linarith
      _ = (SimpleGraph.Walk.cons h p).length := by simp

/-- Every visited vertex of a walk from the origin lies in the box of its length. -/
theorem abs_coord_le_length {v : ℤ × ℤ} (γ : grid.Walk 0 v) (k : ℕ) (i : Fin 2) :
    |toPlane (γ.getVert k) i| ≤ γ.length := by
  have h := planeL1_le_length (γ.take k)
  have hlen : ((γ.take k).length : ℝ) ≤ γ.length := by
    rw [SimpleGraph.Walk.take_length]; exact_mod_cast min_le_right _ _
  have h0 : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
  rw [h0, sub_zero] at h
  have hi : |toPlane (γ.getVert k) i| ≤ planeL1 (toPlane (γ.getVert k)) := by
    unfold planeL1
    fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  linarith

/-- Lattice `ℓ¹` distances of visits are controlled by frame distances. -/
theorem planeL1_visits_le (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℝ} (hn : 0 < n) {u v : ℤ × ℤ}
    (γ : grid.Walk u v) (k k' : ℕ) :
    planeL1 (toPlane (γ.getVert k') - toPlane (γ.getVert k)) ≤
      2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * n *
        ‖Geometry.walkCoordinates φ n γ k' - Geometry.walkCoordinates φ n γ k‖ := by
  rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast, ← map_sub, ← smul_sub]
  set Δ := toPlane (γ.getVert k') - toPlane (γ.getVert k)
  have h1 : ‖(1 / n) • Δ‖ ≤ ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖φ ((1 / n) • Δ)‖ := by
    have := (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm (φ ((1 / n) • Δ))
    simpa using this
  have h2 : ‖(1 / n) • Δ‖ = ‖Δ‖ / n := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  rw [h2, div_le_iff₀ hn] at h1
  linarith [planeL1_le_two_norm Δ]

section Cuts

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z}
  {K H : ℝ} {N : ℕ}

/-- The `N` selected cuts as vertex visits (beyond them, the final visit). -/
def cutVisit (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (h : ℕ) : ℕ :=
  if hh : h < N then (p.cut ⟨h, hh⟩).toNat else γ.length

variable (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)

theorem cut_pos (i : Fin N) : 0 < p.cut i := by
  have h1 := p.after i
  have h2 := (p.marks.time_mem i.castSucc).1
  exact_mod_cast h2.trans_lt h1

theorem cutVisit_cast {h : ℕ} (hh : h < N) : (cutVisit p h : ℝ) = p.cut ⟨h, hh⟩ := by
  simp only [cutVisit, hh, ↓reduceDIte]
  have := cut_pos p ⟨h, hh⟩
  rw [show ((p.cut ⟨h, hh⟩).toNat : ℝ) = (((p.cut ⟨h, hh⟩).toNat : ℤ) : ℝ) by norm_cast,
    Int.toNat_of_nonneg this.le]

theorem cutVisit_le_length (h : ℕ) : cutVisit p h ≤ γ.length := by
  unfold cutVisit
  split_ifs with hh
  · have h1 := (p.time_mem ⟨h, hh⟩).2
    have h2 := cut_pos p ⟨h, hh⟩
    have : ((p.cut ⟨h, hh⟩).toNat : ℤ) ≤ γ.length := by
      rw [Int.toNat_of_nonneg h2.le]; exact_mod_cast h1
    exact_mod_cast this
  · exact le_rfl

theorem cutVisit_lt {h : ℕ} (hh : h + 1 < N) : cutVisit p h < cutVisit p (h + 1) := by
  have h1 := p.increasing (show (⟨h, by omega⟩ : Fin N) < (⟨h + 1, hh⟩ : Fin N) from
    Fin.mk_lt_mk.2 (Nat.lt_succ_self h))
  have h2 := cutVisit_cast p (show h < N by omega)
  have h3 := cutVisit_cast p hh
  have : (cutVisit p h : ℝ) < cutVisit p (h + 1) := by rw [h2, h3]; exact_mod_cast h1
  exact_mod_cast this

/-- Consecutive cut positions are within `2K`. -/
theorem dist_cutVisit_succ_le (hHK : H ≤ K) {h : ℕ} (hh : h + 1 < N) :
    dist (Geometry.walkCoordinates φ n γ (cutVisit p (h + 1)))
      (Geometry.walkCoordinates φ n γ (cutVisit p h)) ≤ 2 * K := by
  rw [cutVisit_cast p hh, cutVisit_cast p (show h < N by omega)]
  have hle : (p.cut ⟨h, by omega⟩ : ℝ) ≤ p.cut ⟨h + 1, hh⟩ :=
    by exact_mod_cast (p.increasing (show (⟨h, by omega⟩ : Fin N) < (⟨h + 1, hh⟩ : Fin N) from
      Fin.mk_lt_mk.2 (Nat.lt_succ_self h))).le
  exact p.piece_diameter hHK ⟨h, by omega⟩ ⟨h + 1, hh⟩ rfl ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩

/-- The first cut is within `K` of the origin. -/
theorem dist_cutVisit_zero_le (hN : 0 < N) :
    dist (Geometry.walkCoordinates φ n γ (cutVisit p 0)) (Geometry.walkCoordinates φ n γ 0) ≤ K := by
  rw [cutVisit_cast p hN]
  have h := p.initial_ball ⟨0, hN⟩ rfl (s := (p.cut ⟨0, hN⟩ : ℝ))
    ⟨(cut_pos p ⟨0, hN⟩).le |> fun h => by exact_mod_cast h, le_rfl⟩
  simpa using h

/-- The last cut is within `2K` of the end of the walk. -/
theorem dist_cutVisit_last_le (hHK : H ≤ K)
    (hres : ∀ s ∈ Icc (p.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates φ n γ s)
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) < K)
    (hN : 0 < N) :
    dist (Geometry.walkCoordinates φ n γ (γ.length : ℝ))
      (Geometry.walkCoordinates φ n γ (cutVisit p (N - 1))) ≤ 2 * K := by
  have hlast : N - 1 < N := by omega
  rw [cutVisit_cast p hlast]
  have hc := (p.time_mem ⟨N - 1, hlast⟩).2
  have h1 := p.final_ball hHK hres ⟨N - 1, hlast⟩ (by simp; omega) (s := (γ.length : ℝ))
    ⟨hc, le_rfl⟩
  have h2 := p.final_ball hHK hres ⟨N - 1, hlast⟩ (by simp; omega)
    (s := (p.cut ⟨N - 1, hlast⟩ : ℝ)) ⟨le_rfl, hc⟩
  calc _ ≤ dist (Geometry.walkCoordinates φ n γ (γ.length : ℝ))
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) +
      dist (Geometry.walkCoordinates φ n γ (p.cut ⟨N - 1, hlast⟩ : ℝ))
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) := dist_triangle_right _ _ _
    _ ≤ K + K := add_le_add h1 h2
    _ = 2 * K := by ring

end Cuts

/-- **Raw costs of the cut pieces in the metric event.**
Every piece costs at least `-e_n`; the pieces together cost at
most `|z|₁^α + B + 2e_n`. -/
theorem cut_skeleton_raw_bounds {ω : Config} {μ : PlaneNorm} (f : FlatFace μ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (hgeo : walkCost ω γ = passageTime ω 0 z)
    (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℕ} (hn : 0 < n) {K H : ℝ} {N : ℕ} (hN : 0 < N)
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hHK : H ≤ K)
    (hres : ∀ s ∈ Icc (p.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates φ n γ s)
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) < K)
    {α b C₀ B : ℝ} (hbox : (γ.length : ℝ) ≤ (n : ℝ) ^ b)
    (hC₀ : 4 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * K ≤ C₀)
    (hall : ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) → (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) →
      planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
      μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime ω u v)
    (hsingle : |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| ≤ latticeL1 z ^ α)
    (hB : |μ.1 (toPlane z) - f.h (toPlane z)| ≤ B) :
    (∀ i ∈ range (N - 1), -((n : ℝ) ^ α + 2 * muMax μ) ≤
      rawCost ω f.h γ (cutVisit p i) (cutVisit p (i + 1))) ∧
    (∑ i ∈ range (N - 1), rawCost ω f.h γ (cutVisit p i) (cutVisit p (i + 1))) ≤
      latticeL1 z ^ α + B + 2 * ((n : ℝ) ^ α + 2 * muMax μ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := norm_nonneg (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
  have hdom : ∀ x, f.h x ≤ μ.1 x := f.dominated
  have hboxv : ∀ k i, |toPlane (γ.getVert k) i| ≤ (n : ℝ) ^ b := fun k i =>
    (abs_coord_le_length γ k i).trans hbox
  -- distance control from frame distances
  have hdist : ∀ k k' : ℕ, dist (Geometry.walkCoordinates φ n γ k')
      (Geometry.walkCoordinates φ n γ k) ≤ 2 * K →
      planeL1 (toPlane (γ.getVert k') - toPlane (γ.getVert k)) ≤ C₀ * n := by
    intro k k' hk
    have h := planeL1_visits_le φ hnR γ k k'
    rw [← dist_eq_norm] at h
    calc _ ≤ 2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * n * (2 * K) := h.trans
          (mul_le_mul_of_nonneg_left hk (by positivity))
      _ = 4 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * K * n := by ring
      _ ≤ C₀ * n := mul_le_mul_of_nonneg_right hC₀ hnR.le
  have hK0 : 0 ≤ K := by
    have := dist_cutVisit_zero_le p hN; exact (dist_nonneg).trans this
  refine ⟨fun i hi => ?_, ?_⟩
  · have hi' := mem_range.1 hi
    apply rawCost_lower ω f.h hdom γ (cutVisit_lt p (h := i) (by omega)).le
    have h := hall _ _ (hboxv _) (hboxv _)
      (hdist _ _ (dist_cutVisit_succ_le p hHK (h := i) (by omega)))
    linarith
  · have h0 : γ.getVert 0 = 0 := SimpleGraph.Walk.getVert_zero γ
    have hwc0 := Geometry.walkCoordinates_natCast φ n γ 0
    apply sum_rawCost_le ω f.h hdom γ hgeo (cutVisit p) (N - 1) (cutVisit_le_length p _)
    · have hs := hsingle
      rw [abs_le] at hs hB
      linarith
    · have hd := dist_cutVisit_zero_le p hN
      have hcast : (Geometry.walkCoordinates φ n γ (0 : ℝ)) =
          Geometry.walkCoordinates φ n γ ((0 : ℕ) : ℝ) := by norm_num
      rw [hcast] at hd
      have := hall (γ.getVert 0) (γ.getVert (cutVisit p 0)) (hboxv 0) (hboxv _)
        (hdist 0 _ (hd.trans (by linarith)))
      have hz : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
      rw [h0, hz, sub_zero] at this
      linarith
    · have hd := dist_cutVisit_last_le p hHK hres hN
      have hz := SimpleGraph.Walk.getVert_length γ
      have := hall (γ.getVert (cutVisit p (N - 1))) (γ.getVert γ.length) (hboxv _) (hboxv _)
        (hdist _ _ hd)
      rw [hz] at this
      linarith

end AhlbergHoffman.Strict.R415.Recipes.Extraction
