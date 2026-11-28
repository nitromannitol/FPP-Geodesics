/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Supply
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyGeom

/-!
# Good sources near a scaled target

Ergodic averages supply good sources in a ball of radius proportional to the scale around the
scaled target `n c₀` of the frame coordinates.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem norm_toPlane_le_two_mul_supNorm (w : ℤ × ℤ) : ‖toPlane w‖ ≤ 2 * (Shape.supNorm w : ℝ) := by
  have h := norm_le_abs_coordinates (toPlane w)
  have h1 : |(w.1 : ℝ)| ≤ (Shape.supNorm w : ℝ) := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs]
    simp
  have h2 : |(w.2 : ℝ)| ≤ (Shape.supNorm w : ℝ) := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs]
    simp
  simp only [toPlane] at h ⊢
  simp at h
  linarith

/-- A lattice point within distance `1` of any given plane point. -/
theorem exists_lattice_near (t : Plane) : ∃ x : ℤ × ℤ, ‖toPlane x - t‖ ≤ 1 := by
  refine ⟨(round (t 0), round (t 1)), ?_⟩
  have h := norm_le_abs_coordinates (toPlane (round (t 0), round (t 1)) - t)
  have h0 : |(round (t 0) : ℝ) - t 0| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  have h1 : |(round (t 1) : ℝ) - t 1| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
  simp only [toPlane] at h ⊢
  simp at h
  linarith

theorem ae_exists_source_near_target {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {E : Set Config} (hE : NullMeasurableSet E P)
    (hpos : 0 < P E) (B : Plane ≃ₗᵢ[ℝ] Plane) {c₀ : Plane} (hc₀ : c₀ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ v : ℤ × ℤ, latticeShift v ω ∈ E ∧
      ‖B (toPlane v) - (n : ℝ) • c₀‖ ≤ ρ * n := by
  have hn0 : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  set δ : ℝ := ρ / (4 * ‖c₀‖) with hδ
  have hδpos : 0 < δ := by positivity
  filter_upwards [ae_exists_good_near_of_nullMeasurableSet hP hE hpos hδpos] with ω hω
  choose x hx using fun n : ℕ => exists_lattice_near (B.symm ((n : ℝ) • c₀))
  have hxnorm : ∀ n : ℕ, ‖toPlane (x n)‖ ≤ n * ‖c₀‖ + 1 := by
    intro n
    calc ‖toPlane (x n)‖ ≤ ‖toPlane (x n) - B.symm ((n : ℝ) • c₀)‖ + ‖B.symm ((n : ℝ) • c₀)‖ :=
          by have := norm_le_insert' (toPlane (x n)) (B.symm ((n : ℝ) • c₀)); linarith
      _ ≤ 1 + n * ‖c₀‖ := by
          gcongr
          · exact hx n
          · rw [B.symm.norm_map, norm_smul]; simp
      _ = _ := by ring
  have hxlow : ∀ n : ℕ, n * ‖c₀‖ - 1 ≤ ‖toPlane (x n)‖ := by
    intro n
    have h1 : ‖B.symm ((n : ℝ) • c₀)‖ = n * ‖c₀‖ := by
      rw [B.symm.norm_map, norm_smul]; simp
    have := norm_sub_norm_le (B.symm ((n : ℝ) • c₀)) (B.symm ((n : ℝ) • c₀) - toPlane (x n))
    have h2 := hx n
    rw [norm_sub_rev] at h2
    linarith [norm_sub_rev (B.symm ((n : ℝ) • c₀)) (toPlane (x n)), norm_sub_norm_le
      (B.symm ((n : ℝ) • c₀)) (toPlane (x n))]
  have htend : Tendsto x atTop cofinite := by
    rw [tendsto_def]
    intro s hs
    have hfin : sᶜ.Finite := hs
    obtain ⟨R, hR⟩ := (hfin.image fun y => ‖toPlane y‖).bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt ((R + 1) / ‖c₀‖)
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    by_contra hcon
    have hmem : x n ∈ sᶜ := hcon
    have h1 := hR ⟨x n, hmem, rfl⟩
    have h2 := hxlow n
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : R + 1 < N * ‖c₀‖ := by
      have := (div_lt_iff₀ hn0).mp hN
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hn0.le]
  have hev := htend.eventually hω
  filter_upwards [hev, eventually_ge_atTop ⌈2 * (2 * δ + 1) / ρ⌉₊] with n hn hnN
  obtain ⟨v, hvE, hvd⟩ := hn
  refine ⟨v, hvE, ?_⟩
  have hnN' : 2 * (2 * δ + 1) / ρ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have e1 : ‖B (toPlane v) - (n : ℝ) • c₀‖ = ‖toPlane v - B.symm ((n : ℝ) • c₀)‖ := by
    have := B.norm_map (toPlane v - B.symm ((n : ℝ) • c₀))
    rw [map_sub, B.apply_symm_apply] at this
    exact this
  have e2 : ‖toPlane v - B.symm ((n : ℝ) • c₀)‖ ≤ ‖toPlane (v - x n)‖ + 1 := by
    have : toPlane v - B.symm ((n : ℝ) • c₀) =
        toPlane (v - x n) + (toPlane (x n) - B.symm ((n : ℝ) • c₀)) := by
      rw [toPlane_sub]; abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith [hx n])
  have e3 : ‖toPlane (v - x n)‖ ≤ 2 * (δ * Shape.supNorm (x n)) :=
    (norm_toPlane_le_two_mul_supNorm _).trans (by linarith)
  have e4 : (Shape.supNorm (x n) : ℝ) ≤ n * ‖c₀‖ + 1 :=
    (Shape.supNorm_le_norm_toPlane _).trans (hxnorm n)
  rw [e1]
  have hρn : 2 * (2 * δ + 1) ≤ ρ * n := by
    have := (div_le_iff₀ hρ).mp hnN'
    linarith
  have hδc : δ * ‖c₀‖ = ρ / 4 := by rw [hδ]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left e4 hδpos.le, hδc, hρn]

end AhlbergHoffman.A2.PartB.Late
