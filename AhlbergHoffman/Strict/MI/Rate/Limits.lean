/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.MI.Rate.SkeletonCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Length and displacement limits of full-portion skeletons

The incomplete portion contributes a bounded residual, and the number of full portions tends to
infinity.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace AhlbergHoffman.Strict.Rate

theorem latticeLinf_neg (z : ℤ × ℤ) : latticeLinf (-z) = latticeLinf z := by
  simp [latticeLinf]

theorem latticeLinf_nsmul (N : ℕ) (z : ℤ × ℤ) : latticeLinf (N • z) = N * latticeLinf z := by
  change max (N • z.1).natAbs (N • z.2).natAbs = N * max z.1.natAbs z.2.natAbs
  simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_max_mul_left _ _ _

theorem latticeLinf_pos {z : ℤ × ℤ} (hz : z ≠ 0) : 0 < latticeLinf z := by
  by_contra h
  have heq : latticeLinf z = 0 := Nat.eq_zero_of_not_pos h
  have h0 : z.1.natAbs = 0 := by unfold latticeLinf at heq; omega
  have h1 : z.2.natAbs = 0 := by unfold latticeLinf at heq; omega
  exact hz (Prod.ext (Int.natAbs_eq_zero.1 h0) (Int.natAbs_eq_zero.1 h1))

namespace WalkPieces

theorem full_length_le {u v : ℤ × ℤ} (q : WalkPieces u v) {r : ℕ}
    (hq : ∀ part ∈ q.portions, latticeLinf (part.endVertex - part.startVertex) = r) :
    r * q.portions.length ≤ q.flatten.length := by
  calc r * q.portions.length = ∑ _i : Fin q.portions.length, r := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin q.portions.length, (q.portions.get i).walk.length := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hq _ (List.get_mem _ _)] using latticeLinf_le_length (q.portions.get i).walk
    _ = q.flatten.length := q.sum_lengthFn

theorem displacement_le_count {u v : ℤ × ℤ} (q : WalkPieces u v) {r : ℕ}
    (hq : ∀ part ∈ q.portions, latticeLinf (part.endVertex - part.startVertex) = r) :
    latticeLinf (v - u) ≤ r * q.portions.length := by
  induction q with
  | nil u => simp [portions, latticeLinf]
  | @cons u w v p q ih =>
    have hhead : latticeLinf (w - u) = r := hq ⟨u, w, p⟩ (by simp [portions])
    have htail : ∀ part ∈ q.portions, latticeLinf (part.endVertex - part.startVertex) = r :=
      fun part hp => hq part (List.mem_cons_of_mem _ hp)
    have heq : v - u = (w - u) + (v - w) := by abel
    rw [heq]
    calc latticeLinf ((w - u) + (v - w)) ≤ latticeLinf (w - u) + latticeLinf (v - w) :=
        latticeLinf_add_le _ _
      _ ≤ r + r * q.portions.length := add_le_add (le_of_eq hhead) (ih htail)
      _ = r * (WalkPieces.cons p q).portions.length := by simp [portions]; ring

end WalkPieces

theorem tendsto_portion_count {r : ℕ} {z : ℤ × ℤ} (hz : z ≠ 0)
    (w : ℕ → ℤ × ℤ) (q : (N : ℕ) → WalkPieces 0 (w N))
    (hq : ∀ N part, part ∈ (q N).portions → latticeLinf (part.endVertex - part.startVertex) = r)
    (hres : ∀ N, latticeLinf (N • z - w N) < r) :
    Tendsto (fun N => (q N).portions.length) atTop atTop := by
  have hbound (N : ℕ) : N < r * ((q N).portions.length + 1) := by
    have hsum := latticeLinf_add_le (w N) (N • z - w N)
    have heq : w N + (N • z - w N) = N • z := by abel
    rw [heq, latticeLinf_nsmul] at hsum
    have hcount := (q N).displacement_le_count (hq N)
    rw [sub_zero] at hcount
    have hNz : N ≤ N * latticeLinf z := Nat.le_mul_of_pos_right N (latticeLinf_pos hz)
    have hresN := hres N
    nlinarith only [hsum, hcount, hresN, hNz]
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (r * (M + 1))] with N hN
  have hh := hbound N
  by_contra h
  have hle : (q N).portions.length + 1 ≤ M + 1 := by omega
  have hmul := Nat.mul_le_mul_left r hle
  omega

/-- Bounded residuals vanish after division by the radial scale. -/
theorem tendsto_scaled_displacements {r : ℕ} {z : ℤ × ℤ}
    (w : ℕ → ℤ × ℤ) (q : (N : ℕ) → WalkPieces 0 (w N))
    (hres : ∀ N, latticeLinf (N • z - w N) < r) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i, toPlane ((q N).displacementFn i)) atTop (𝓝 (toPlane z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (by simpa only [zero_mul] using hinv.mul_const (2 * (r : ℝ)))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← toPlane_sum, (q N).sum_displacementFn, sub_zero]
  have heq : (N : ℝ)⁻¹ • toPlane (w N) - toPlane z =
      (N : ℝ)⁻¹ • toPlane (w N - N • z) := by
    rw [R413.toPlane_sub, toPlane_nsmul, smul_sub, smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
  apply mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hN0.le)
  have hnorm := R413.norm_le_abs_add_abs (toPlane (w N - N • z))
  have hle := latticeL1_le_two_latticeLinf (w N - N • z)
  have hneg : latticeLinf (w N - N • z) = latticeLinf (N • z - w N) := by
    rw [← latticeLinf_neg (N • z - w N), neg_sub]
  rw [hneg] at hle
  have hh : (latticeLinf (N • z - w N) : ℝ) ≤ r := by exact_mod_cast (hres N).le
  exact hnorm.trans (hle.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))

end AhlbergHoffman.Strict.Rate
