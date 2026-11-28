/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Rayb.Busemann

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Complex.Arg

/-!
# Deterministic estimates for the finite endpoint envelope
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

noncomputable def slopeCoord (r : Plane →L[ℝ] ℝ) : ℂ :=
  ⟨r (toPlane (1, 0)), r (toPlane (0, 1))⟩

theorem argCCW_reverse_of_not {z₁ z₂ z₃ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0)
    (h₃ : z₃ ≠ 0) (h₁₂ : z₁.arg ≠ z₂.arg) (h₁₃ : z₁.arg ≠ z₃.arg)
    (h₂₃ : z₂.arg ≠ z₃.arg) (hnot : ¬ ArgCCW z₁ z₂ z₃) : ArgCCW z₃ z₂ z₁ := by
  have h12 : z₁.arg < z₂.arg ∨ z₂.arg < z₁.arg := lt_or_gt_of_ne h₁₂
  have h13 : z₁.arg < z₃.arg ∨ z₃.arg < z₁.arg := lt_or_gt_of_ne h₁₃
  have h23 : z₂.arg < z₃.arg ∨ z₃.arg < z₂.arg := lt_or_gt_of_ne h₂₃
  simp only [ArgCCW] at hnot ⊢
  rcases h12 with h12 | h21 <;> rcases h13 with h13 | h31 <;>
    rcases h23 with h23 | h32 <;> simp_all

theorem slopeCoord_ne_zero_of_supporting {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : Convex.IsSupporting μ.1 r) : slopeCoord r ≠ 0 := by
  intro hz
  have h0 : r (toPlane (1, 0)) = 0 := by
    have := congrArg Complex.re hz
    simpa [slopeCoord] using this
  have h1 : r (toPlane (0, 1)) = 0 := by
    have := congrArg Complex.im hz
    simpa [slopeCoord] using this
  have he0 : toPlane (1, 0) = Convex.e0 := by
    ext i
    fin_cases i <;> simp [toPlane, Convex.e0]
  have he1 : toPlane (0, 1) = Convex.e1 := by
    ext i
    fin_cases i <;> simp [toPlane, Convex.e1]
  rw [he0] at h0
  rw [he1] at h1
  have hzero : r = 0 := by
    ext x
    rw [Convex.decomp x]
    simp [map_add, map_smul, smul_eq_mul, h0, h1]
  exact (Convex.IsSupporting.ne_zero hr) hzero

theorem eq_of_slopeCoord_arg_eq {μ : PlaneNorm} {r s : Plane →L[ℝ] ℝ}
    (hr : Convex.IsSupporting μ.1 r) (hs : Convex.IsSupporting μ.1 s)
    (harg : (slopeCoord r).arg = (slopeCoord s).arg) : r = s := by
  have hr0 := slopeCoord_ne_zero_of_supporting hr
  have hs0 := slopeCoord_ne_zero_of_supporting hs
  have hsame : SameRay ℝ (slopeCoord r) (slopeCoord s) :=
    Complex.sameRay_of_arg_eq harg
  unfold SameRay at hsame
  rcases hsame with hbad | hbad | ⟨c, d, hc, hd, hcd⟩
  · exact (hr0 hbad).elim
  · exact (hs0 hbad).elim
  have hRe : c * r (toPlane (1, 0)) = d * s (toPlane (1, 0)) := by
    have h := congrArg Complex.re hcd
    simpa [slopeCoord, Complex.real_smul] using h
  have hIm : c * r (toPlane (0, 1)) = d * s (toPlane (0, 1)) := by
    have h := congrArg Complex.im hcd
    simpa [slopeCoord, Complex.real_smul] using h
  have hfun : ∀ x : Plane, c * r x = d * s x := by
    intro x
    have hrx : r x = x 0 * r Convex.e0 + x 1 * r Convex.e1 := by
      calc
        r x = r (x 0 • Convex.e0 + x 1 • Convex.e1) := congrArg r (Convex.decomp x)
        _ = x 0 * r Convex.e0 + x 1 * r Convex.e1 := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hsx : s x = x 0 * s Convex.e0 + x 1 * s Convex.e1 := by
      calc
        s x = s (x 0 • Convex.e0 + x 1 • Convex.e1) := congrArg s (Convex.decomp x)
        _ = x 0 * s Convex.e0 + x 1 * s Convex.e1 := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hrx, hsx]
    have he0 : toPlane (1, 0) = Convex.e0 := by
      ext i
      fin_cases i <;> simp [toPlane, Convex.e0]
    have he1 : toPlane (0, 1) = Convex.e1 := by
      ext i
      fin_cases i <;> simp [toPlane, Convex.e1]
    rw [he0] at hRe
    rw [he1] at hIm
    calc
      c * (x 0 * r Convex.e0 + x 1 * r Convex.e1) =
          x 0 * (c * r Convex.e0) + x 1 * (c * r Convex.e1) := by ring
      _ = x 0 * (d * s Convex.e0) + x 1 * (d * s Convex.e1) := by rw [hRe, hIm]
      _ = d * (x 0 * s Convex.e0 + x 1 * s Convex.e1) := by ring
  obtain ⟨p, hp, hrp, hrle⟩ := hr
  obtain ⟨q, hq, hsq, hsle⟩ := hs
  have hcd₁ : c ≤ d := by
    have := hsle p hp.le
    have h := hfun p
    rw [hrp] at h
    nlinarith
  have hcd₂ : d ≤ c := by
    have := hrle q hq.le
    have h := hfun q
    rw [hsq] at h
    nlinarith
  have hcd_eq : c = d := le_antisymm hcd₁ hcd₂
  ext x
  have h := hfun x
  rw [hcd_eq] at h
  exact (mul_left_cancel₀ hd.ne' h)

theorem slopeCCW_reverse_of_not {μ : PlaneNorm} {a b s : Plane →L[ℝ] ℝ}
    (ha : Convex.IsSupporting μ.1 a) (hb : Convex.IsSupporting μ.1 b)
    (hs : Convex.IsSupporting μ.1 s) (hab : a ≠ b) (has : a ≠ s) (hbs : b ≠ s)
    (hnot : ¬ SlopeCCW a s b) : SlopeCCW b s a := by
  have hA0 := slopeCoord_ne_zero_of_supporting ha
  have hB0 := slopeCoord_ne_zero_of_supporting hb
  have hS0 := slopeCoord_ne_zero_of_supporting hs
  have hargAS : (slopeCoord a).arg ≠ (slopeCoord s).arg := by
    intro h
    exact has (eq_of_slopeCoord_arg_eq ha hs h)
  have hargAB : (slopeCoord a).arg ≠ (slopeCoord b).arg := by
    intro h
    exact hab (eq_of_slopeCoord_arg_eq ha hb h)
  have hargSB : (slopeCoord s).arg ≠ (slopeCoord b).arg := by
    intro h
    exact hbs (eq_of_slopeCoord_arg_eq hb hs h.symm)
  have hccw := argCCW_reverse_of_not hA0 hS0 hB0 hargAS hargAB hargSB (by
    simpa [SlopeCCW, slopeCoord] using hnot)
  simpa [SlopeCCW, slopeCoord] using hccw

theorem isCompact_supportSet_b11 (μ : PlaneNorm) (p : Plane) (hp : μ.1 p = 1) :
    IsCompact (supportSet μ p) := by
  have hle : ∀ r ∈ supportSet μ p, ∀ q, r q ≤ μ.1 q := by
    intro r hr q
    exact Convex.IsSupporting.le μ.2 hr.1 q
  have hclosed : IsClosed (supportSet μ p) := by
    rw [show supportSet μ p = {r | (∀ q, r q ≤ μ.1 q) ∧ r p = 1} by
      ext r
      constructor
      · intro hr
        exact ⟨fun q => Convex.IsSupporting.le μ.2 hr.1 q, hr.2⟩
      · rintro ⟨hdom, hval⟩
        refine ⟨⟨p, hp, hval, fun q hq => (hdom q).trans hq⟩, hval⟩]
    rw [Set.ofPred_and, Set.ofPred_forall]
    change IsClosed ((⋂ q : Plane, {r : Plane →L[ℝ] ℝ | r q ≤ μ.1 q}) ∩
      {r : Plane →L[ℝ] ℝ | r p = 1})
    apply IsClosed.inter
    · exact isClosed_iInter fun q : Plane =>
        isClosed_le (ContinuousLinearMap.apply ℝ (E := Plane) ℝ q).continuous continuous_const
    · exact isClosed_eq (ContinuousLinearMap.apply ℝ (E := Plane) ℝ p).continuous continuous_const
  obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
  have hbounded : Bornology.IsBounded (supportSet μ p) := by
    apply (Metric.isBounded_iff_subset_closedBall (0 : Plane →L[ℝ] ℝ)).2
    refine ⟨C, ?_⟩
    intro r hr
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Convex.norm_le_of_le (fun q => hle r hr q) hC0 hC
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩

theorem exists_finset_support_approx (μ : PlaneNorm) (D : Set (Plane →L[ℝ] ℝ))
    (hsupport : ∀ u : Plane, ‖u‖ = 1 →
      ∃ r ∈ D, Convex.IsSupporting μ.1 r ∧ r u = μ.1 u)
    {a b : Plane →L[ℝ] ℝ} (ha : a ∈ D) (hb : b ∈ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Plane →L[ℝ] ℝ), a ∈ S ∧ b ∈ S ∧ (↑S : Set (Plane →L[ℝ] ℝ)) ⊆ D ∧
      (∀ z : Plane, ∃ r ∈ S, μ.1 z - δ * ‖z‖ ≤ r z) ∧
      (∀ z : Plane, ∃ r ∈ S, r z ≤ -μ.1 z + δ * ‖z‖) := by
  classical
  let rsel : Plane → Plane →L[ℝ] ℝ := fun u =>
    if hu : ‖u‖ = 1 then Classical.choose (hsupport u hu) else a
  have hrsel (u : Plane) (hu : ‖u‖ = 1) :
      rsel u ∈ D ∧ Convex.IsSupporting μ.1 (rsel u) ∧ rsel u u = μ.1 u := by
    simp only [rsel, dite_eq_left hu]
    exact Classical.choose_spec (hsupport u hu)
  let U : Plane → Set Plane := fun u => {v | |rsel u v - μ.1 v| < δ}
  have hUopen : ∀ u, IsOpen (U u) := by
    intro u
    exact isOpen_lt
      (Continuous.abs ((rsel u).continuous.sub (Convex.continuous_seminorm μ.1)))
      continuous_const
  have hUmem (u : Plane) (hu : ‖u‖ = 1) : u ∈ U u := by
    change |rsel u u - μ.1 u| < δ
    rw [(hrsel u hu).2.2]
    simpa using hδ
  obtain ⟨t, htSphere, htCover⟩ :=
    (isCompact_sphere (0 : Plane) 1).elim_nhds_subcover U fun u hu =>
      (hUopen u).mem_nhds (hUmem u (by simpa using hu))
  let S : Finset (Plane →L[ℝ] ℝ) := insert a (insert b (t.image rsel))
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hSD : (↑S : Set (Plane →L[ℝ] ℝ)) ⊆ D := by
    intro r hr
    simp only [S, Finset.mem_coe, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact ha
    · exact hb
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
      exact (hrsel u (by simpa using htSphere u hu)).1
  have hunitUpper : ∀ v : Plane, ‖v‖ = 1 →
      ∃ r ∈ S, μ.1 v - δ ≤ r v := by
    intro v hv
    obtain ⟨u, hu, hvU⟩ := Set.mem_iUnion₂.1 (htCover (by simpa using hv))
    have hu' : ‖u‖ = 1 := by simpa using htSphere u hu
    have hclose := (abs_lt.mp (show |rsel u v - μ.1 v| < δ from hvU))
    refine ⟨rsel u, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
    · linarith
  have hunitLower : ∀ v : Plane, ‖v‖ = 1 →
      ∃ r ∈ S, r v ≤ -μ.1 v + δ := by
    intro v hv
    obtain ⟨r, hr, happrox⟩ := hunitUpper (-v) (by simpa using hv)
    refine ⟨r, hr, ?_⟩
    have happrox' : μ.1 v - δ ≤ -r v := by simpa using happrox
    linarith
  refine ⟨S, haS, hbS, hSD, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      exact ⟨a, haS, by simp⟩
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let v := ‖z‖⁻¹ • z
      have hv : ‖v‖ = 1 := by
        simp [v, norm_smul, hzpos.ne']
      obtain ⟨r, hrS, hrv⟩ := hunitUpper v hv
      have hzv : z = ‖z‖ • v := by
        dsimp [v]
        rw [smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
      refine ⟨r, hrS, ?_⟩
      have hμz : μ.1 z = ‖z‖ * μ.1 v := by
        calc
          μ.1 z = μ.1 (‖z‖ • v) := congrArg μ.1 hzv
          _ = ‖‖z‖‖ * μ.1 v := SeminormClass.map_smul_eq_mul μ.1 ‖z‖ v
          _ = ‖z‖ * μ.1 v := by rw [Real.norm_of_nonneg hzpos.le]
      have hrz : r z = ‖z‖ * r v := by
        calc
          r z = r (‖z‖ • v) := congrArg r hzv
          _ = ‖z‖ * r v := by rw [map_smul, smul_eq_mul]
      rw [hμz, hrz]
      have hmul := mul_le_mul_of_nonneg_left hrv hzpos.le
      nlinarith
  · intro z
    by_cases hz : z = 0
    · subst z
      exact ⟨a, haS, by simp⟩
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let v := ‖z‖⁻¹ • z
      have hv : ‖v‖ = 1 := by
        simp [v, norm_smul, hzpos.ne']
      obtain ⟨r, hrS, hrv⟩ := hunitLower v hv
      have hzv : z = ‖z‖ • v := by
        dsimp [v]
        rw [smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
      refine ⟨r, hrS, ?_⟩
      have hμz : μ.1 z = ‖z‖ * μ.1 v := by
        calc
          μ.1 z = μ.1 (‖z‖ • v) := congrArg μ.1 hzv
          _ = ‖‖z‖‖ * μ.1 v := SeminormClass.map_smul_eq_mul μ.1 ‖z‖ v
          _ = ‖z‖ * μ.1 v := by rw [Real.norm_of_nonneg hzpos.le]
      have hrz : r z = ‖z‖ * r v := by
        calc
          r z = r (‖z‖ • v) := congrArg r hzv
          _ = ‖z‖ * r v := by rw [map_smul, smul_eq_mul]
      rw [hμz, hrz]
      have hmul := mul_le_mul_of_nonneg_left hrv hzpos.le
      nlinarith

theorem eventually_busemann_linear_box {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} {r : Plane →L[ℝ] ℝ}
    (hB : IsBusemann ω g B)
    (hlin : R418.AsympLinearTo (B 0) r) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
      (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |B x y - r (toPlane (y - x))| ≤ ε * n := by
  let R' := max R 0
  let η := ε / (8 * R' + 4)
  have hη : 0 < η := by dsimp [η, R']; positivity
  obtain ⟨K, hK0, hK⟩ := R418.exists_bound_of_tendsto
    (f := fun z => B 0 z - r (toPlane z)) hlin hη
  filter_upwards [eventually_ge_atTop (⌈(4 * K / ε)⌉₊ + 1)] with n hn x y hx hy
  have hn0 : 0 < (n : ℝ) := by
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1
  have hRnonneg : 0 ≤ R := by
    have h := hx.1
    have hnonneg : 0 ≤ |(x.1 : ℝ)| := abs_nonneg _
    have hRn : 0 ≤ R * (n : ℝ) := le_trans hnonneg h
    exact (mul_nonneg_iff_of_pos_right hn0).mp hRn
  have hR' : R' = R := max_eq_left hRnonneg
  have hnormx : ‖toPlane x‖ ≤ 2 * R' * n := by
    calc
      ‖toPlane x‖ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := R418.norm_toPlane_le_abs_add_abs x
      _ ≤ R * n + R * n := add_le_add hx.1 hx.2
      _ = 2 * R' * n := by rw [hR']; ring
  have hnormy : ‖toPlane y‖ ≤ 2 * R' * n := by
    calc
      ‖toPlane y‖ ≤ |(y.1 : ℝ)| + |(y.2 : ℝ)| := R418.norm_toPlane_le_abs_add_abs y
      _ ≤ R * n + R * n := add_le_add hy.1 hy.2
      _ = 2 * R' * n := by rw [hR']; ring
  have hadd := R418.isBusemann_add hB 0 x y
  have hrepr : B x y - r (toPlane (y - x)) =
      (B 0 y - r (toPlane y)) - (B 0 x - r (toPlane x)) := by
    rw [hadd, R418.toPlane_sub, map_sub]
    ring
  have herr : |B x y - r (toPlane (y - x))| ≤
      η * (‖toPlane x‖ + ‖toPlane y‖) + 2 * K := by
    rw [hrepr]
    calc
      |(B 0 y - r (toPlane y)) - (B 0 x - r (toPlane x))| ≤
          |B 0 y - r (toPlane y)| + |B 0 x - r (toPlane x)| := abs_sub _ _
      _ ≤ (η * ‖toPlane y‖ + K) + (η * ‖toPlane x‖ + K) :=
        add_le_add (hK y) (hK x)
      _ = η * (‖toPlane x‖ + ‖toPlane y‖) + 2 * K := by ring
  have hnK : 2 * K ≤ ε / 2 * n := by
    have hn' : 4 * K / ε ≤ n := by
      have hn'' : ⌈4 * K / ε⌉₊ ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn'')
    rw [div_le_iff₀ hε] at hn'
    nlinarith
  have hηnorm : η * (‖toPlane x‖ + ‖toPlane y‖) ≤ ε / 2 * n := by
    have hsum : ‖toPlane x‖ + ‖toPlane y‖ ≤ 4 * R' * n := by linarith
    have hfac : η * (4 * R') ≤ ε / 2 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by dsimp [R']; positivity)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ ε) (le_max_right R 0)]
    calc
      η * (‖toPlane x‖ + ‖toPlane y‖) ≤ η * (4 * R' * n) :=
        mul_le_mul_of_nonneg_left hsum hη.le
      _ = (η * (4 * R')) * n := by ring
      _ ≤ ε / 2 * n := mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg n)
  calc
    |B x y - r (toPlane (y - x))| ≤ η * (‖toPlane x‖ + ‖toPlane y‖) + 2 * K := herr
    _ ≤ ε / 2 * n + ε / 2 * n := add_le_add hηnorm hnK
    _ = ε * n := by ring
end AhlbergHoffman.A2.PartB
