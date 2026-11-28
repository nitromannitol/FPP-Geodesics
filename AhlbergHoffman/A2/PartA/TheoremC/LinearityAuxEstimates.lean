/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Cshape.Net
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Deterministic estimates for the line criterion

The representative defined by a limsup is the Busemann function on rays. The
remaining estimates concern its restriction to a lattice line and the supplied
two-point segment bound; they use no probabilistic input.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_isBusemann {ω : Config} {g : ℕ → Z2} (hg : IsRay ω g) :
    IsBusemann ω g (theoremCBusemann ω g) := by
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg
  have heq : theoremCBusemann ω g = B := by
    funext x y
    exact (hB x y).limsup_eq
  rw [heq]
  exact hB

theorem theoremC_sign_index_abs (positive : Bool) (n : ℕ) :
    |((theoremCSign positive * (n + 1 : ℕ) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
  cases positive
  · have h : ((theoremCSign false * (n + 1 : ℕ) : ℤ) : ℝ) = -((n : ℝ) + 1) := by
      simp [theoremCSign]
    rw [h, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  · have h : ((theoremCSign true * (n + 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) + 1 := by
      simp [theoremCSign]
    rw [h, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

theorem theoremC_segment_abs {a b : Plane →L[ℝ] ℝ}
    {B : Z2 → Z2 → ℝ} {x y : Z2} {e : ℝ}
    (h : min (a (toPlane (y - x))) (b (toPlane (y - x))) - e ≤ B x y ∧
      B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + e) :
    |B x y| ≤ (‖a‖ + ‖b‖) * ‖toPlane (y - x)‖ + e := by
  have ha : |a (toPlane (y - x))| ≤ ‖a‖ * ‖toPlane (y - x)‖ := a.le_opNorm _
  have hb : |b (toPlane (y - x))| ≤ ‖b‖ * ‖toPlane (y - x)‖ := b.le_opNorm _
  have hna : 0 ≤ ‖a‖ * ‖toPlane (y - x)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnb : 0 ≤ ‖b‖ * ‖toPlane (y - x)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [abs_le] at ha hb ⊢
  constructor
  · have : -(‖a‖ * ‖toPlane (y - x)‖ + ‖b‖ * ‖toPlane (y - x)‖) ≤
        min (a (toPlane (y - x))) (b (toPlane (y - x))) :=
      le_min (by linarith only [ha.1, hnb]) (by linarith only [hb.1, hna])
    linarith only [h.1, this]
  · have : max (a (toPlane (y - x))) (b (toPlane (y - x))) ≤
        ‖a‖ * ‖toPlane (y - x)‖ + ‖b‖ * ‖toPlane (y - x)‖ :=
      max_le (by linarith only [ha.2, hnb]) (by linarith only [hb.2, hna])
    linarith only [h.2, this]

theorem theoremC_quotient_eventually_bounded {ω : Config} {a b : Plane →L[ℝ] ℝ}
    {g : ℕ → Z2} (hg : IsRay ω g) (hseg : theoremCSegment ω a b g)
    (w : Z2) (positive : Bool) :
    ∀ᶠ n in atTop, |theoremCQuotient ω g w positive n| ≤
      (‖a‖ + ‖b‖) * ‖toPlane w‖ + 1 := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖toPlane w‖
  have hB := theoremC_isBusemann hg
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hseg R 1 zero_lt_one)] with n hn
  have hn0 : 0 ≤ (n : ℝ) + 1 := by positivity
  set k : ℤ := theoremCSign positive * (n + 1 : ℕ)
  have hk : |(k : ℝ)| = (n : ℝ) + 1 := theoremC_sign_index_abs positive n
  have hkn : ‖toPlane (k • w)‖ = ((n : ℝ) + 1) * ‖toPlane w‖ := by
    rw [R418.toPlane_zsmul, norm_smul, Real.norm_eq_abs, hk]
  have hbox : |(((k • w).1 : ℤ) : ℝ)| ≤ (R : ℝ) * (n + 1 : ℕ) ∧
      |(((k • w).2 : ℤ) : ℝ)| ≤ (R : ℝ) * (n + 1 : ℕ) := by
    have hle : ‖toPlane (k • w)‖ ≤ (R : ℝ) * (n + 1 : ℕ) := by
      rw [hkn, Nat.cast_add, Nat.cast_one]
      nlinarith only [mul_le_mul_of_nonneg_left hR hn0]
    exact ⟨(Shape.abs_fst_le_norm_toPlane _).trans hle,
      (Shape.abs_snd_le_norm_toPlane _).trans hle⟩
  have hh := theoremC_segment_abs (hn _ hB 0 (k • w) (by simp; positivity) hbox)
  simp only [sub_zero, one_mul, Nat.cast_add, Nat.cast_one] at hh
  rw [hkn] at hh
  unfold theoremCQuotient
  rw [abs_div, hk, div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  nlinarith only [hh]

theorem theoremC_quotient_tendsto_of_linear {ω : Config} {g : ℕ → Z2}
    {r : Plane →L[ℝ] ℝ} (hg : IsRay ω g) (hr : BusemannLinearTo ω g r)
    {w : Z2} (hw : w ≠ 0) (positive : Bool) :
    Tendsto (theoremCQuotient ω g w positive) atTop (𝓝 (r (toPlane w))) := by
  obtain ⟨B, hB, hlin⟩ := hr
  have hEq := R418.isBusemann_unique (theoremC_isBusemann hg) hB
  have hinj : Function.Injective (fun n : ℕ =>
      (theoremCSign positive * (n + 1 : ℕ) : ℤ) • w) := by
    intro m n h
    have h' := smul_left_injective ℤ hw h
    cases positive <;> simp_all [theoremCSign]
  have hesc : Tendsto (fun n : ℕ =>
      (theoremCSign positive * (n + 1 : ℕ) : ℤ) • w) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  have hnorm : 0 < ‖toPlane w‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hw
    apply Prod.ext
    · have h0 := congrArg (fun p : Plane => p 0) h
      simpa [toPlane] using h0
    · have h1 := congrArg (fun p : Plane => p 1) h
      simpa [toPlane] using h1
  have ht := (hlin.comp hesc).mul_const ‖toPlane w‖
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine ht.congr fun n => ?_
  set k : ℤ := theoremCSign positive * (n + 1 : ℕ)
  have hk : |(k : ℝ)| = (n : ℝ) + 1 := theoremC_sign_index_abs positive n
  have hk0 : (k : ℝ) ≠ 0 := abs_pos.mp (by rw [hk]; positivity)
  change (|B 0 (k • w) - r (toPlane (k • w))| / ‖toPlane (k • w)‖) *
    ‖toPlane w‖ = ‖theoremCQuotient ω g w positive n - r (toPlane w)‖
  rw [theoremCQuotient, hEq, R418.toPlane_zsmul, map_smul, smul_eq_mul,
    Real.norm_eq_abs, show B 0 (k • w) / (k : ℝ) - r (toPlane w) =
      (B 0 (k • w) - (k : ℝ) * r (toPlane w)) / (k : ℝ) by field_simp,
    abs_div, norm_smul, Real.norm_eq_abs]
  field_simp

theorem theoremC_line_error_bound {ω : Config} {g : ℕ → Z2} {w : Z2} {c : ℝ}
    (hline : ∀ positive : Bool, Tendsto (theoremCQuotient ω g w positive) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ k : ℤ,
      |theoremCBusemann ω g 0 (k • w) - (k : ℝ) * c| ≤ ε * |(k : ℝ)| + K := by
  have hp : Tendsto (fun n : ℕ => theoremCBusemann ω g 0 ((n : ℤ) • w) / n)
      atTop (𝓝 c) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [theoremCQuotient, theoremCSign, ↓reduceIte, one_mul, Int.cast_natCast]
      using (show Tendsto (fun n => theoremCQuotient ω g w true n) atTop (𝓝 c) from hline true)
  have hm : Tendsto (fun n : ℕ => -theoremCBusemann ω g 0 ((-(n : ℤ)) • w) / n)
      atTop (𝓝 c) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [theoremCQuotient, theoremCSign, Bool.false_eq_true, ↓reduceIte,
      neg_mul, one_mul, Int.cast_neg, Int.cast_natCast, div_neg, neg_div]
      using (show Tendsto (fun n => theoremCQuotient ω g w false n) atTop (𝓝 c) from hline false)
  obtain ⟨Kp, hKp0, hKp⟩ := R418.exists_bound_of_tendsto_div hp hε
  obtain ⟨Km, hKm0, hKm⟩ := R418.exists_bound_of_tendsto_div hm hε
  refine ⟨Kp + Km, add_nonneg hKp0 hKm0, fun k => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    linarith only [hKp n, hKm0]
  · have h := hKm n
    rw [show -theoremCBusemann ω g 0 ((-(n : ℤ)) • w) - (n : ℝ) * c =
      -(theoremCBusemann ω g 0 ((-(n : ℤ)) • w) - (-(n : ℤ) : ℝ) * c) by push_cast; ring,
      abs_neg] at h
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h ⊢
    linarith only [h, hKp0]

theorem theoremC_floor_remainder {δ : Plane →L[ℝ] ℝ} {w : Z2}
    (hd : 0 < δ (toPlane w)) (z : Z2) :
    let k : ℤ := ⌊δ (toPlane z) / δ (toPlane w)⌋
    0 ≤ δ (toPlane (z - k • w)) ∧
      δ (toPlane (z - k • w)) < δ (toPlane w) ∧
      |(k : ℝ)| ≤ (‖δ‖ / δ (toPlane w)) * ‖toPlane z‖ + 1 := by
  dsimp only
  set k : ℤ := ⌊δ (toPlane z) / δ (toPlane w)⌋
  have hlo : (k : ℝ) ≤ δ (toPlane z) / δ (toPlane w) := Int.floor_le _
  have hhi : δ (toPlane z) / δ (toPlane w) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo' := (le_div_iff₀ hd).mp hlo
  have hhi' := (div_lt_iff₀ hd).mp hhi
  have heq : δ (toPlane (z - k • w)) = δ (toPlane z) - (k : ℝ) * δ (toPlane w) := by
    rw [R418.toPlane_sub, R418.toPlane_zsmul, map_sub, map_smul, smul_eq_mul]
  refine ⟨by rw [heq]; linarith only [hlo'], by rw [heq]; nlinarith only [hhi'], ?_⟩
  have habs : |(k : ℝ)| ≤ |δ (toPlane z) / δ (toPlane w)| + 1 := by
    rw [abs_le]
    constructor
    · linarith only [hhi, neg_abs_le (δ (toPlane z) / δ (toPlane w))]
    · linarith only [hlo, le_abs_self (δ (toPlane z) / δ (toPlane w))]
  have hδ := δ.le_opNorm (toPlane z)
  rw [Real.norm_eq_abs] at hδ
  have hdiv := div_le_div_of_nonneg_right hδ hd.le
  rw [abs_div, abs_of_pos hd] at habs
  calc |(k : ℝ)| ≤ |δ (toPlane z)| / δ (toPlane w) + 1 := habs
    _ ≤ (‖δ‖ * ‖toPlane z‖) / δ (toPlane w) + 1 := by linarith only [hdiv]
    _ = (‖δ‖ / δ (toPlane w)) * ‖toPlane z‖ + 1 := by ring

theorem theoremC_slope_eval {a b : Plane →L[ℝ] ℝ} {w : Z2}
    (hw : 0 < b (toPlane w) - a (toPlane w)) (c : ℝ) :
    theoremCSlope a b w c (toPlane w) = c := by
  simp only [theoremCSlope, add_apply, smul_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

end AhlbergHoffman.A2.PartA
