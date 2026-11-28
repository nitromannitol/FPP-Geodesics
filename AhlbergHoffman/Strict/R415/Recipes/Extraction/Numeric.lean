/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Recipe
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Orientation
import AhlbergHoffman.Strict.MI.AllPairs.Geometry
import AhlbergHoffman.Strict.Roads.Geometry
import Mathlib.Tactic

/-! # Asymptotics of the extraction target

The target is `x_n^⋆`, with the column index `j_n` satisfying `cN ≤ j_n ≤ CN`.

With `N = n^L` and the target `nearestVertex(nN e)` toward an endpoint `e` of the flat
(`extractionTargetAt`):

* `eventually_rpow_le`: `C n^a ≤ ε n^b` for large `n` when `a < b`;
* `norm_scaledTarget_sub_le`: `‖x_n^⋆ − Na‖ ≤ 1/n`; `latticeL1_target_le`:
  `‖n x_n^⋆‖₁ ≤ (‖a‖₁ + 1) nN`;
* `abs_frame_target_sub_le`, `abs_eCoord_target_sub_le`: the frame and `E`-coordinates
  of `x_n^⋆` are within `‖φ‖/n` (resp. `‖E⁻¹‖₁‖φ‖/n`) of `N` times those of `a`;
* `toNat_floor_half_bounds`: the rounding `⌊x + 1/2⌋₊` of the column count.
-/

@[expose] public noncomputable section

open Filter Topology Finset Matrix

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- For `a < b`, eventually `C n^a ≤ ε n^b`. -/
theorem eventually_rpow_le {a b : ℝ} (hab : a < b) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ ε * (n : ℝ) ^ b := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(b - a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hpos : 0 < ε / (|C| + 1) := by positivity
  filter_upwards [ht.eventually (ge_mem_nhds hpos), eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hsplit : (n : ℝ) ^ a = (n : ℝ) ^ (-(b - a)) * (n : ℝ) ^ b := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hnb : 0 ≤ (n : ℝ) ^ b := Real.rpow_nonneg hn0.le _
  have hna : 0 ≤ (n : ℝ) ^ (-(b - a)) := Real.rpow_nonneg hn0.le _
  have hC1 : 0 < |C| + 1 := by positivity
  have h1' : |C| * (n : ℝ) ^ (-(b - a)) ≤ ε := by
    have := mul_le_mul_of_nonneg_left hn (abs_nonneg C)
    have h2 : |C| * (ε / (|C| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hC1]; nlinarith [abs_nonneg C]
    linarith
  calc C * (n : ℝ) ^ a ≤ |C| * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0.le _)
    _ = (|C| * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b := by rw [hsplit]; ring
    _ ≤ ε * (n : ℝ) ^ b := mul_le_mul_of_nonneg_right h1' hnb

theorem natCast_pow_eq_rpow (n L : ℕ) : ((n ^ L : ℕ) : ℝ) = (n : ℝ) ^ (L : ℝ) := by
  rw [Nat.cast_pow, Real.rpow_natCast]

/-- For `a < L`, eventually `C n^a ≤ ε n^L`. -/
theorem eventually_le_scale {L : ℕ} {a : ℝ} (ha : a < L) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ ε * ((n ^ L : ℕ) : ℝ) := by
  filter_upwards [eventually_rpow_le ha C hε] with n hn
  rwa [natCast_pow_eq_rpow]

/-- Constants are eventually below `ε n^L`, `L ≥ 1`. -/
theorem eventually_const_le_scale {L : ℕ} (hL : 1 ≤ L) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C ≤ ε * ((n ^ L : ℕ) : ℝ) := by
  filter_upwards [eventually_le_scale (L := L) (a := 0) (by exact_mod_cast hL) C hε,
    eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  rwa [Real.rpow_zero, mul_one] at hn

section Target

variable {μ : PlaneNorm} (ep : Plane) (L : ℕ)

theorem norm_target_sub_le (n : ℕ) :
    ‖toPlane (extractionTargetAt ep L n) - (((n * n ^ L : ℕ) : ℕ) : ℝ) • ep‖ ≤ 1 :=
  Geometry.nearestVertex_norm _

theorem latticeL1_target_le {n : ℕ} (hn : 1 ≤ n) :
    latticeL1 (extractionTargetAt ep L n) ≤ (planeL1 ep + 1) * ((n : ℝ) * ((n ^ L : ℕ) : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (((n * n ^ L : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by positivity))
  have h := Geometry.nearestVertex_length_upper ep h1
  unfold extractionTargetAt
  push_cast at h ⊢
  exact h

theorem latticeL1_target_nonneg (n : ℕ) : 0 ≤ latticeL1 (extractionTargetAt ep L n) := by
  unfold latticeL1 planeL1; positivity

/-- `‖x_n^⋆ − Na‖ ≤ 1/n`. -/
theorem norm_scaledTarget_sub_le {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n) - ((n ^ L : ℕ) : ℝ) • ep‖ ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n) - ((n ^ L : ℕ) : ℝ) • ep =
      (1 / (n : ℝ)) • (toPlane (extractionTargetAt ep L n) - (((n * n ^ L : ℕ) : ℕ) : ℝ) • ep) := by
    rw [smul_sub, smul_smul]
    congr 2
    push_cast
    field_simp
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / (n : ℝ) * ‖toPlane (extractionTargetAt ep L n) - (((n * n ^ L : ℕ) : ℕ) : ℝ) • ep‖
      ≤ 1 / n * 1 := mul_le_mul_of_nonneg_left (norm_target_sub_le ep L n) (by positivity)
    _ = 1 / n := mul_one _

variable (φ : Plane ≃L[ℝ] (Fin 2 → ℝ))

theorem abs_clm_apply_le (w : Plane) (k : Fin 2) :
    |φ w k| ≤ ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (φ w) k).trans ((φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm w)

/-- The frame coordinates of `x_n^⋆` are within `‖φ‖/n` of `N φ(a)`. -/
theorem abs_frame_target_sub_le {n : ℕ} (hn : 1 ≤ n) (k : Fin 2) :
    |φ ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n)) k - ((n ^ L : ℕ) : ℝ) * φ ep k| ≤
      ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / n := by
  have h := abs_clm_apply_le φ
    ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n) - ((n ^ L : ℕ) : ℝ) • ep) k
  have e : φ ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n) - ((n ^ L : ℕ) : ℝ) • ep) k =
      φ ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n)) k - ((n ^ L : ℕ) : ℝ) * φ ep k := by
    rw [map_sub, Pi.sub_apply, map_smul φ (((n ^ L : ℕ) : ℝ)) ep, Pi.smul_apply, smul_eq_mul]
  rw [e] at h
  refine h.trans ?_
  rw [div_eq_mul_one_div (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_scaledTarget_sub_le ep L hn) (norm_nonneg _)

theorem eCoord_smul (E : P4.PlaneMatrix) (k : Fin 2) (c : ℝ) (w : Fin 2 → ℝ) :
    eCoord E k (c • w) = c * eCoord E k w := by
  unfold eCoord; rw [mulVec_smul]; rfl

/-- The `E`-coordinates of `φ(x_n^⋆)` are within `‖E⁻¹‖₁‖φ‖/n` of `N` times those of
`φ(a)`. -/
theorem abs_eCoord_target_sub_le (E : P4.PlaneMatrix) {n : ℕ} (hn : 1 ≤ n) (k : Fin 2) :
    |eCoord E k (φ ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n))) -
      ((n ^ L : ℕ) : ℝ) * eCoord E k (φ ep)| ≤
      matAbsSum E⁻¹ * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / n) := by
  have e : eCoord E k (φ ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n))) -
      ((n ^ L : ℕ) : ℝ) * eCoord E k (φ ep) = eCoord E k
        (φ ((1 / (n : ℝ)) • toPlane (extractionTargetAt ep L n) - ((n ^ L : ℕ) : ℝ) • ep)) := by
    rw [map_sub, map_smul φ (((n ^ L : ℕ) : ℝ)) ep, eCoord_sub, eCoord_smul]
  rw [e]
  refine (abs_eCoord_le E k _).trans (mul_le_mul_of_nonneg_left ?_ (matAbsSum_nonneg _))
  refine ((φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _).trans ?_
  rw [div_eq_mul_one_div (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_scaledTarget_sub_le ep L hn) (norm_nonneg _)

end Target

/-- The rounding of the column count. -/
theorem toNat_floor_half_bounds (x : ℝ) :
    x - 1 / 2 ≤ ((⌊x + 1 / 2⌋).toNat : ℝ) ∧
      (0 ≤ x + 1 / 2 → ((⌊x + 1 / 2⌋).toNat : ℝ) ≤ x + 1 / 2) := by
  have h1 := Int.lt_floor_add_one (x + 1 / 2)
  have h2 := Int.floor_le (x + 1 / 2)
  have h3 : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≤ (((⌊x + 1 / 2⌋).toNat : ℤ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  have hc : (((⌊x + 1 / 2⌋).toNat : ℤ) : ℝ) = ((⌊x + 1 / 2⌋).toNat : ℝ) := by norm_cast
  refine ⟨by linarith, fun h0 => ?_⟩
  have hf : 0 ≤ ⌊x + 1 / 2⌋ := Int.floor_nonneg.2 h0
  have h4 : (((⌊x + 1 / 2⌋).toNat : ℤ) : ℝ) = ((⌊x + 1 / 2⌋ : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg hf]
  linarith

/-- `n^α + C ≤ ε n` for large `n` when `α < 1`. -/
theorem eventually_rpow_add_le {α : ℝ} (hα : α < 1) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α + C ≤ ε * n := by
  filter_upwards [eventually_rpow_le hα 1 (half_pos hε),
    eventually_rpow_le (a := 0) (b := 1) one_pos C (half_pos hε)] with n h1 h2
  rw [Real.rpow_one, one_mul] at h1
  rw [Real.rpow_zero, mul_one, Real.rpow_one] at h2
  linarith

section Errors

variable {μ : PlaneNorm} (ep : Plane) (L : ℕ)

theorem latticeL1_target_rpow_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    latticeL1 (extractionTargetAt ep L n) ^ α ≤
      (planeL1 ep + 1) ^ α * (n : ℝ) ^ (((L : ℝ) + 1) * α) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hla : 0 ≤ planeL1 ep + 1 := by unfold planeL1; positivity
  have hS : (n : ℝ) * ((n ^ L : ℕ) : ℝ) = (n : ℝ) ^ ((L : ℝ) + 1) := by
    rw [natCast_pow_eq_rpow, Real.rpow_add hn0, Real.rpow_one]; ring
  calc latticeL1 (extractionTargetAt ep L n) ^ α
      ≤ ((planeL1 ep + 1) * ((n : ℝ) * ((n ^ L : ℕ) : ℝ))) ^ α :=
        Real.rpow_le_rpow (latticeL1_target_nonneg ep L n) (latticeL1_target_le ep L hn) hα
    _ = (planeL1 ep + 1) ^ α * (n : ℝ) ^ (((L : ℝ) + 1) * α) := by
        rw [Real.mul_rpow hla (by positivity), hS, ← Real.rpow_mul hn0.le]

/-- `C ‖n x_n^⋆‖₁^α ≤ ε N` for large `n` when `(L+1)α < L`. -/
theorem eventually_target_rpow_le {α : ℝ} (hα : 0 ≤ α) (hLα : ((L : ℝ) + 1) * α < L)
    {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * latticeL1 (extractionTargetAt ep L n) ^ α ≤ ε * ((n ^ L : ℕ) : ℝ) := by
  filter_upwards [eventually_le_scale (L := L) hLα (C * (planeL1 ep + 1) ^ α) hε,
    eventually_ge_atTop 1] with n h1 hn
  calc C * latticeL1 (extractionTargetAt ep L n) ^ α
      ≤ C * ((planeL1 ep + 1) ^ α * (n : ℝ) ^ (((L : ℝ) + 1) * α)) :=
        mul_le_mul_of_nonneg_left (latticeL1_target_rpow_le ep L hα hn) hC
    _ = C * (planeL1 ep + 1) ^ α * (n : ℝ) ^ (((L : ℝ) + 1) * α) := by ring
    _ ≤ ε * ((n ^ L : ℕ) : ℝ) := h1

/-- `Klen ‖n x_n^⋆‖₁ ≤ n^{L+2}` for large `n` (the box of the metric event). -/
theorem eventually_box (Klen : ℝ) :
    ∀ᶠ n : ℕ in atTop, Klen * latticeL1 (extractionTargetAt ep L n) ≤ (n : ℝ) ^ ((L : ℝ) + 2) := by
  filter_upwards [eventually_rpow_le (a := (L : ℝ) + 1) (b := (L : ℝ) + 2) (by linarith)
    (|Klen| * (planeL1 ep + 1)) one_pos, eventually_ge_atTop 1] with n h1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (n : ℝ) * ((n ^ L : ℕ) : ℝ) = (n : ℝ) ^ ((L : ℝ) + 1) := by
    rw [natCast_pow_eq_rpow, Real.rpow_add hn0, Real.rpow_one]; ring
  have h2 := latticeL1_target_le ep L hn
  rw [hS] at h2
  calc Klen * latticeL1 (extractionTargetAt ep L n)
      ≤ |Klen| * latticeL1 (extractionTargetAt ep L n) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (latticeL1_target_nonneg ep L n)
    _ ≤ |Klen| * ((planeL1 ep + 1) * (n : ℝ) ^ ((L : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |Klen| * (planeL1 ep + 1) * (n : ℝ) ^ ((L : ℝ) + 1) := by ring
    _ ≤ 1 * (n : ℝ) ^ ((L : ℝ) + 2) := h1
    _ = (n : ℝ) ^ ((L : ℝ) + 2) := one_mul _

/-- The bad-piece budget of the extraction record: the raw-cost total of
the selected pieces over the penalty `min(c₁/2, 1) n` of one bad piece. -/
def badBudget (μ : PlaneNorm) (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n α Klen L1 B K c₁ : ℝ) : ℝ :=
  (L1 ^ α + B + 2 * (n ^ α + 2 * muMax μ) + (n ^ α + 2 * muMax μ) *
    (Geometry.frameStepBound φ * (Klen * L1) / (n * K))) / (min (c₁ / 2) 1 * n)

theorem frac_target_le (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {Klen K : ℝ} (hKlen : 0 ≤ Klen)
    (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n) :
    Geometry.frameStepBound φ * (Klen * latticeL1 (extractionTargetAt ep L n)) / (n * K) ≤
      Geometry.frameStepBound φ * (Klen * (planeL1 ep + 1)) / K * ((n ^ L : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfs : 0 ≤ Geometry.frameStepBound φ := zero_le_one.trans (Geometry.one_le_frameStepBound φ)
  rw [div_le_iff₀ (by positivity)]
  have e : Geometry.frameStepBound φ * (Klen * (planeL1 ep + 1)) / K * ((n ^ L : ℕ) : ℝ) *
      (n * K) = Geometry.frameStepBound φ * (Klen * ((planeL1 ep + 1) *
        ((n : ℝ) * ((n ^ L : ℕ) : ℝ)))) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (latticeL1_target_le ep L hn) hKlen)
    hfs

/-- The bad-piece budget is `o(N)`. -/
theorem eventually_badBudget_le (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {α Klen B K c₁ : ℝ}
    (hα : 0 ≤ α) (hα1 : α < 1) (hLα : ((L : ℝ) + 1) * α < L) (hL : 1 ≤ L) (hKlen : 0 ≤ Klen)
    (hK : 0 < K) (hc₁ : 0 < c₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, badBudget μ φ n α Klen (latticeL1 (extractionTargetAt ep L n)) B K c₁ ≤
      ε * ((n ^ L : ℕ) : ℝ) := by
  have hcc0 : 0 < min (c₁ / 2) 1 := lt_min (by linarith) one_pos
  have hm := AllPairs.muMax_nonneg μ
  have hfs : 0 ≤ Geometry.frameStepBound φ := zero_le_one.trans (Geometry.one_le_frameStepBound φ)
  have hla : 0 < planeL1 ep + 1 := by unfold planeL1; positivity
  have hC'0 : 0 ≤ Geometry.frameStepBound φ * (Klen * (planeL1 ep + 1)) / K := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hε4 : 0 < ε * min (c₁ / 2) 1 / 4 := by positivity
  have hε4' : 0 < ε * min (c₁ / 2) 1 / 4 /
      (Geometry.frameStepBound φ * (Klen * (planeL1 ep + 1)) / K + 1) := by positivity
  filter_upwards [eventually_target_rpow_le ep L hα hLα zero_le_one hε4,
    eventually_const_le_scale hL (B + 4 * muMax μ) hε4,
    eventually_le_scale (L := L) (a := α) (by linarith) 2 hε4,
    eventually_rpow_add_le hα1 (2 * muMax μ) hε4', eventually_ge_atTop 1]
    with n h1 h2 h3 h4 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ ((n ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hn
  have he0 : 0 ≤ (n : ℝ) ^ α + 2 * muMax μ := by positivity
  have hfrac := frac_target_le ep L φ hKlen hK hn
  set C' := Geometry.frameStepBound φ * (Klen * (planeL1 ep + 1)) / K with hC'
  set Nn := ((n ^ L : ℕ) : ℝ) with hNn
  set e := (n : ℝ) ^ α + 2 * muMax μ with he
  set cc := min (c₁ / 2) 1 with hcc
  have h4' : e * (C' + 1) ≤ ε * cc / 4 * n := by
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ C' + 1)
    calc e * (C' + 1) ≤ ε * cc / 4 / (C' + 1) * n * (C' + 1) := this
      _ = ε * cc / 4 * n := by field_simp
  have hA : e * (Geometry.frameStepBound φ * (Klen * latticeL1 (extractionTargetAt ep L n)) /
      (n * K)) ≤ ε * cc / 4 * n * Nn := by
    calc _ ≤ e * (C' * Nn) := mul_le_mul_of_nonneg_left hfrac he0
      _ ≤ e * ((C' + 1) * Nn) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) he0
      _ = e * (C' + 1) * Nn := by ring
      _ ≤ ε * cc / 4 * n * Nn := mul_le_mul_of_nonneg_right h4' (by positivity)
  have hX : latticeL1 (extractionTargetAt ep L n) ^ α + B + 2 * e ≤ 3 * (ε * cc / 4) * Nn := by
    rw [he]; linarith
  have hXn : 3 * (ε * cc / 4) * Nn ≤ 3 * (ε * cc / 4) * Nn * n := by
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ 3 * (ε * cc / 4) * Nn)
    linarith
  unfold badBudget
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The fine excess `(excess + e'M)/n` of the extraction record is `o(N)`, for the excess
`‖h‖ + B + ‖n x_n^⋆‖₁^α`. -/
theorem eventually_fineExtra_le (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (Ch : ℝ) {α Klen B ϱ : ℝ}
    (hα : 0 ≤ α) (hα1 : α < 1) (hLα : ((L : ℝ) + 1) * α < L) (hL : 1 ≤ L) (hKlen : 0 ≤ Klen)
    (hϱ : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Ch + B + latticeL1 (extractionTargetAt ep L n) ^ α +
      fineSlack μ φ n α * fineCountBound φ n Klen (latticeL1 (extractionTargetAt ep L n)) ϱ) / n ≤
        ε * ((n ^ L : ℕ) : ℝ) := by
  have hm := AllPairs.muMax_nonneg μ
  have hfs : 0 ≤ Geometry.frameStepBound φ := zero_le_one.trans (Geometry.one_le_frameStepBound φ)
  have hla : 0 < planeL1 ep + 1 := by unfold planeL1; positivity
  have hφs := norm_nonneg (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
  set C'' := Geometry.frameStepBound φ * (Klen * (planeL1 ep + 1)) / ϱ with hC''
  have hC''0 : 0 ≤ C'' := by positivity
  set cs := 2 * muMax μ + 4 * muMax μ * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
    Geometry.frameStepBound φ with hcs
  have hε2 : 0 < ε / 4 := by positivity
  have hε2' : 0 < ε / 2 / (C'' + 1) := by positivity
  filter_upwards [eventually_target_rpow_le ep L hα hLα zero_le_one hε2,
    eventually_const_le_scale hL (Ch + B) hε2,
    eventually_rpow_add_le hα1 cs hε2', eventually_ge_atTop 1] with n h1 h2 h3 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ ((n ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hn
  set Nn := ((n ^ L : ℕ) : ℝ) with hNn
  have hslack : fineSlack μ φ n α = (n : ℝ) ^ α + cs := by
    unfold fineSlack; rw [hcs]; ring
  have hs0 : 0 ≤ (n : ℝ) ^ α + cs := by positivity
  have hcount : fineCountBound φ n Klen (latticeL1 (extractionTargetAt ep L n)) ϱ ≤ (C'' + 1) * Nn := by
    unfold fineCountBound
    have h := frac_target_le ep L φ hKlen hϱ hn
    have e1 : Geometry.frameStepBound φ * (Klen * latticeL1 (extractionTargetAt ep L n)) / (n * ϱ) =
        Geometry.frameStepBound φ * (Klen * latticeL1 (extractionTargetAt ep L n)) / ((n : ℝ) * ϱ) :=
      rfl
    rw [e1]
    nlinarith
  have h3' : ((n : ℝ) ^ α + cs) * (C'' + 1) ≤ ε / 2 * n := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ C'' + 1)
    calc ((n : ℝ) ^ α + cs) * (C'' + 1) ≤ ε / 2 / (C'' + 1) * n * (C'' + 1) := this
      _ = ε / 2 * n := by field_simp
  have hprod : fineSlack μ φ n α * fineCountBound φ n Klen (latticeL1 (extractionTargetAt ep L n)) ϱ ≤
      ε / 2 * n * Nn := by
    rw [hslack]
    calc ((n : ℝ) ^ α + cs) * fineCountBound φ n Klen (latticeL1 (extractionTargetAt ep L n)) ϱ
        ≤ ((n : ℝ) ^ α + cs) * ((C'' + 1) * Nn) := mul_le_mul_of_nonneg_left hcount hs0
      _ = ((n : ℝ) ^ α + cs) * (C'' + 1) * Nn := by ring
      _ ≤ ε / 2 * n * Nn := mul_le_mul_of_nonneg_right h3' (by positivity)
  have hXn : 2 * (ε / 4) * Nn ≤ 2 * (ε / 4) * Nn * n := by
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ 2 * (ε / 4) * Nn)
    linarith
  rw [div_le_iff₀ hn0]
  have h1' := h1
  rw [one_mul] at h1'
  linarith

end Errors

end AhlbergHoffman.Strict.R415.Recipes.Extraction
