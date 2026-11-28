/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.ContactRaysSlope
public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints

/-! # The turned ray of the contact lemma -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set Filter

/-- The real arithmetic of the cone estimate along the second part of the turned ray. -/
theorem turn_cone_arith {a a0 c p0 ε K l nv M s : ℝ} (hc : 2 / 3 ≤ c) (hp0 : p0 < 0)
    (hε : 0 < ε) (hε1 : ε ≤ -p0 / 2) (hε2 : ε ≤ 1 / 3)
    (hK : 3 * |a0| + 5 + nv + 2 * M < K) (hnv : 0 ≤ nv) (hM : 0 ≤ M) (hl : 1 ≤ l)
    (hs : s ≤ nv + K + l) (ha : a ≤ a0 - c * K + p0 * l + 3 / 2) :
    a < -M ∧ a < -ε * s := by
  have ha0 := abs_nonneg a0
  have ha1 := le_abs_self a0
  have hKnn : 0 ≤ K := by linarith
  have h1 : (2 / 3) * K ≤ c * K := mul_le_mul_of_nonneg_right hc hKnn
  have h2 : p0 * l ≤ p0 := by linarith only [mul_nonneg (neg_nonneg.mpr hp0.le) (sub_nonneg.mpr hl)]
  have h3 : ε * K ≤ K / 3 := by linarith only [mul_le_mul_of_nonneg_right hε2 hKnn]
  have h4 : ε * nv ≤ nv / 3 := by linarith only [mul_le_mul_of_nonneg_right hε2 hnv]
  have h5 : (p0 + ε) * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h6 : ε * s ≤ ε * (nv + K + l) := mul_le_mul_of_nonneg_left hs hε.le
  constructor
  · linarith
  · linarith

/-- From `v` below the `A`-axis, a simple lattice ray avoiding `L`, staying at least `3/2` below... (heights at most
`b(v) + 3/2`), with a single direction in the open `A`-southwest quadrant. -/
theorem exists_turned_ray {L : ℕ → ℤ × ℤ} (hLray : Planar.IsRay Planar.squareLattice L)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    {v : ℤ × ℤ}
    (hΓ : ∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
      3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1|) :
    ∃ r : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice r ∧ r 0 = v ∧
      (∃ d : Plane, dir r = {d} ∧ (A d) 0 < 0 ∧ (A d) 1 < 0) ∧
      Disjoint (Set.range r) (Set.range L) ∧
      ∀ k, (A (toPlane (r k))) 1 ≤ (A (toPlane v)) 1 + 3 / 2 := by
  obtain ⟨σx, σy, hx, hy, α, c, hα0, hα1, hc0, hc1, hu0, hu1, hE⟩ := exists_west_data A
  obtain ⟨α', hα'0, hα'1, hn0, hn1⟩ := exists_turn_slope A hx hy hα0 hα1 hc0 hu0 hu1 hE
  obtain ⟨p0, hp0⟩ : ∃ p : ℝ, p = (1 - α') * (σx * frameX A 0) + α' * (σy * frameY A 0) :=
    ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p : ℝ, p = (1 - α') * (σx * frameX A 1) + α' * (σy * frameY A 1) :=
    ⟨_, rfl⟩
  rw [← hp0] at hn0
  rw [← hp1] at hn1
  set ε : ℝ := min (-p0 / 2) (1 / 3) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ -p0 / 2 := min_le_left _ _
  have hε2 : ε ≤ 1 / 3 := min_le_right _ _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_lower_quadrant hLray.injective A hLd hε)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k < N, -M ≤ (A (toPlane (L k))) 0 := by
    refine ⟨∑ k ∈ Finset.range N, |(A (toPlane (L k))) 0|,
      Finset.sum_nonneg (fun k _ => abs_nonneg _), fun k hk => ?_⟩
    have h1 : |(A (toPlane (L k))) 0| ≤ ∑ j ∈ Finset.range N, |(A (toPlane (L j))) 0| :=
      Finset.single_le_sum (f := fun j => |(A (toPlane (L j))) 0|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 hk)
    linarith [neg_abs_le ((A (toPlane (L k))) 0)]
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * |(A (toPlane v)) 0| + 5 + ‖toPlane v‖ + 2 * M)
  set g : ℕ → ℝ := turnSlope α α' K with hg
  have hgs : DigitalSlope g := turnSlope_digital hα0 hα1 hα'0 hα'1 K
  have hray := isRay_digitalPath (z := v) hx hy hgs
  set r := digitalPath v σx σy g with hr
  have key : ∀ n : ℕ,
      (A (toPlane (r n))) 0 = (A (toPlane v)) 0 - c * ((min n K : ℕ) : ℝ) +
        p0 * ((n - K : ℕ) : ℝ) + (g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) ∧
      (A (toPlane (r n))) 1 = (A (toPlane v)) 1 + p1 * ((n - K : ℕ) : ℝ) +
        (g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1) := by
    intro n
    have hn : (n : ℝ) = ((min n K : ℕ) : ℝ) + ((n - K : ℕ) : ℝ) := by
      exact_mod_cast (show n = min n K + (n - K) by omega)
    have e0 := frame_digitalPath A v σx σy g n 0
    have e1 := frame_digitalPath A v σx σy g n 1
    have hgn : g n = α * ((min n K : ℕ) : ℝ) + α' * ((n - K : ℕ) : ℝ) := rfl
    constructor
    · rw [hr, e0, hgn]
      linear_combination (σx * frameX A 0 : ℝ) * hn + ((min n K : ℕ) : ℝ) * hu0 -
        ((n - K : ℕ) : ℝ) * hp0
    · rw [hr, e1, hgn]
      linear_combination (σx * frameX A 1 : ℝ) * hn + ((min n K : ℕ) : ℝ) * hu1 -
        ((n - K : ℕ) : ℝ) * hp1
  have rem0 := abs_frame_remainder_le A hx hy 0
  have rem1 := abs_frame_remainder_le A hx hy 1
  have bnd0 : ∀ n, |(g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0)| ≤ 3 / 2 := by
    intro n
    obtain ⟨f0, f1⟩ := frac_mem hgs n
    rw [abs_mul, abs_of_nonneg f0]
    linarith only [mul_le_mul_of_nonneg_left rem0 f0, f1]
  have bnd1 : ∀ n, |(g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1)| ≤ 3 / 2 := by
    intro n
    obtain ⟨f0, f1⟩ := frac_mem hgs n
    rw [abs_mul, abs_of_nonneg f0]
    linarith only [mul_le_mul_of_nonneg_left rem1 f0, f1]
  refine ⟨r, hray, digitalPath_zero v σx σy hgs, ?_, ?_, ?_⟩
  · set w : Plane := A.symm !₂[p0, p1] with hw
    have hAw : A w = !₂[p0, p1] := by simp [hw]
    have hw0 : w ≠ 0 := by
      intro h
      have := congrArg (fun x : Plane => (A x) 0) h
      simp only [hAw, map_zero] at this
      simp at this
      linarith
    have hdir := dir_eq_of_approx (S := r) hray hw0
      (C := |(A (toPlane v)) 0| + |(A (toPlane v)) 1| + K + 3) (by positivity) ?_
    · refine ⟨‖w‖⁻¹ • w, hdir, ?_, ?_⟩
      · have hpos : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw0)
        simp only [map_smul, hAw, PiLp.smul_apply, smul_eq_mul]
        simpa using mul_neg_of_pos_of_neg hpos hn0
      · have hpos : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw0)
        simp only [map_smul, hAw, PiLp.smul_apply, smul_eq_mul]
        simpa using mul_neg_of_pos_of_neg hpos hn1
    · intro n
      refine ⟨((n - K : ℕ) : ℝ), by positivity, ?_⟩
      have hn : ‖toPlane (r n) - ((n - K : ℕ) : ℝ) • w‖ =
          ‖A (toPlane (r n)) - ((n - K : ℕ) : ℝ) • (!₂[p0, p1] : Plane)‖ := by
        rw [← A.norm_map, map_sub, map_smul, hAw]
      rw [hn]
      refine (norm_le_abs_add _).trans ?_
      obtain ⟨k0, k1⟩ := key n
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [k0, k1]
      have hm : ((min n K : ℕ) : ℝ) ≤ K := by exact_mod_cast min_le_right n K
      have hm0 : (0 : ℝ) ≤ ((min n K : ℕ) : ℝ) := by positivity
      have t0 := abs_add_le ((A (toPlane v)) 0 - c * ((min n K : ℕ) : ℝ))
        ((g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0))
      have t0' := abs_sub ((A (toPlane v)) 0) (c * ((min n K : ℕ) : ℝ))
      have hc' : |c * ((min n K : ℕ) : ℝ)| ≤ K := by
        rw [abs_of_nonneg (by positivity)]; linarith only [hm, mul_nonneg hm0 (sub_nonneg.mpr hc1)]
      have t1 := abs_add_le ((A (toPlane v)) 1)
        ((g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1))
      have e0 : (A (toPlane v)) 0 - c * ((min n K : ℕ) : ℝ) + p0 * ((n - K : ℕ) : ℝ) +
          (g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) - ((n - K : ℕ) : ℝ) * p0 =
          ((A (toPlane v)) 0 - c * ((min n K : ℕ) : ℝ)) +
          (g n - ⌊g n⌋₊) * ((σx * frameX A 0) - σy * frameY A 0) := by ring
      have e1 : (A (toPlane v)) 1 + p1 * ((n - K : ℕ) : ℝ) +
          (g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1) - ((n - K : ℕ) : ℝ) * p1 =
          (A (toPlane v)) 1 + (g n - ⌊g n⌋₊) * ((σx * frameX A 1) - σy * frameY A 1) := by ring
      rw [e0, e1]
      linarith [bnd0 n, bnd1 n]
  · rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨k, hk⟩
    obtain ⟨k0, k1⟩ := key n
    have hm0 : (0 : ℝ) ≤ ((min n K : ℕ) : ℝ) := by positivity
    have hl0 : (0 : ℝ) ≤ ((n - K : ℕ) : ℝ) := by positivity
    rcases le_or_gt n K with hnK | hnK
    · -- the first part lies in the band
      have em : min n K = n := by omega
      have el : n - K = 0 := by omega
      rw [em, el] at k0
      rw [el] at k1
      simp only [Nat.cast_zero, mul_zero, add_zero] at k0
      have hb1 : |(A (toPlane (r n))) 1 - (A (toPlane v)) 1| ≤ 3 / 2 := by
        rw [k1]; simpa using bnd1 n
      have ha : (A (toPlane (r n))) 0 ≤ (A (toPlane v)) 0 + 3 := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [hr, digitalPath_zero v σx σy hgs]; linarith
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
          have hcn : c * 1 ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left this (by linarith)
          have := (abs_le.1 (bnd0 n)).2
          rw [k0]
          linarith
      have := hΓ k (by rw [hk]; exact ha)
      rw [hk] at this
      linarith
    · -- the second part lies in a cone around the west direction
      have em : min n K = K := by omega
      have hl1 : (1 : ℝ) ≤ ((n - K : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - K by omega)
      rw [em] at k0
      have hfar : ‖toPlane (r n)‖ ≤ ‖toPlane v‖ + K + ((n - K : ℕ) : ℝ) := by
        have := norm_digitalPath_le hx hy hgs v n
        have hn : (n : ℝ) = K + ((n - K : ℕ) : ℝ) := by
          exact_mod_cast (show n = K + (n - K) by omega)
        rw [← hr] at this
        linarith
      have hnorm : 0 ≤ ‖toPlane v‖ := norm_nonneg _
      have hr0 := (abs_le.1 (bnd0 n)).2
      have hra : (A (toPlane (r n))) 0 ≤ (A (toPlane v)) 0 - c * K +
          p0 * ((n - K : ℕ) : ℝ) + 3 / 2 := by
        rw [k0]; linarith
      obtain ⟨hM', hcone⟩ := turn_cone_arith hc0 hn0 hε hε1 hε2 hK hnorm hM0 hl1 hfar hra
      rcases lt_or_ge k N with hkN | hkN
      · have := hM k hkN
        rw [hk] at this
        linarith
      · have h1 := (hN k hkN).1
        rw [hk] at h1
        have hρ : 0 < ‖toPlane (r n)‖ := by
          rcases (norm_nonneg (toPlane (r n))).lt_or_eq with h | h
          · exact h
          · exfalso
            have h0 : toPlane (r n) = 0 := norm_eq_zero.1 h.symm
            have h00 : (A (toPlane (r n))) 0 = 0 := by rw [h0]; simp
            rw [← h] at hcone
            linarith
        have hu : (A (unitDir (r n))) 0 = ‖toPlane (r n)‖⁻¹ * (A (toPlane (r n))) 0 := by
          simp [unitDir]
        rw [hu] at h1
        have h2 : ‖toPlane (r n)‖⁻¹ * (A (toPlane (r n))) 0 <
            ‖toPlane (r n)‖⁻¹ * (-ε * ‖toPlane (r n)‖) :=
          mul_lt_mul_of_pos_left hcone (inv_pos.2 hρ)
        have h3 : ‖toPlane (r n)‖⁻¹ * (-ε * ‖toPlane (r n)‖) = -ε := by
          field_simp
        linarith
  · intro n
    obtain ⟨k0, k1⟩ := key n
    have hl0 : (0 : ℝ) ≤ ((n - K : ℕ) : ℝ) := by positivity
    have h1 := (abs_le.1 (bnd1 n)).2
    have h2 : p1 * ((n - K : ℕ) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn1.le hl0
    rw [k1]
    linarith

end AhlbergHoffman.A2.PartB.Late
