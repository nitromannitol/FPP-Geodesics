/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.SpineErgodic
public import AhlbergHoffman.R418.Metric.Moving

/-!
# Helpers for remote and moving roots

* the shape estimate at every root, by pulling back the origin event along `θ_x`;
* density of bad sites: the square ergodic theorem (lattice form) for the indicator of `A` bounds the
  density of the sites `p` with `θ_p ω ∈ A`;
* remote roots: the argument of `R418.ae_eventually_abs_passageTime_sub_le` (excess, good sites, triangle
  inequality at a good site) with the density of bad sites in place of the i.i.d. density lemma, for
  `ε = 1/(k+1)`, then the finite exceptional set of roots is turned into a radius `N₀`;
* moving roots: deterministic; remote roots by the remote-root estimate, the finitely many near roots by
  the fixed-root estimate at each of them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **The shape estimate at every root (helper).** -/
theorem ae_forall_root_tendsto_of_isShapeNorm' {P : Measure Config}
    (hinv : IsTranslationInvariant P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  refine ae_all_iff.2 fun x => ?_
  filter_upwards [(hinv x).quasiMeasurePreserving.ae hμ] with ω hω
  refine hω.congr fun z => ?_
  rw [passageTime_latticeShift, zero_add, add_comm z x]

open Classical in
/-- **Density of bad sites (helper).** -/
theorem ae_eventually_card_filter_le_of_ergodic' {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {A : Set Config} (hA : MeasurableSet A) {θ : ℝ}
    (hθ : P.real A < θ) :
    ∀ᵐ ω ∂P, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (((Shape.box r).filter fun p => latticeShift p ω ∈ A).card : ℝ) ≤ θ * (2 * r + 1) ^ 2 := by
  set f : Config → ℝ := A.indicator fun _ => 1 with hf
  have hfm : MemLp f 2 P := (memLp_const (1 : ℝ)).indicator hA
  have hint : ∫ ω, f ω ∂P = P.real A := by
    rw [hf, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  filter_upwards [Spine.ae_tendsto_latticeSquareAverage P hP (by norm_num : (1 : ℝ≥0∞) < 2) hfm]
    with ω hω
  rw [hint] at hω
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hω.eventually (gt_mem_nhds hθ))
  refine ⟨r₀, fun r hr => ?_⟩
  have h := hr₀ r hr
  have hpos : (0 : ℝ) < (2 * r + 1) ^ 2 := by positivity
  rw [div_lt_iff₀ hpos] at h
  have hsum : (∑ i ∈ Finset.Icc (-(r : ℤ)) r, ∑ j ∈ Finset.Icc (-(r : ℤ)) r,
      f (latticeShift (i, j) ω)) =
      (((Shape.box r).filter fun p => latticeShift p ω ∈ A).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Shape.box, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hf, Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum] at h
  exact h.le

theorem latticeShift_apply_eq_envAct (p : ℤ × ℤ) (ω : Config) :
    latticeShift p ω = R418.envAct p ω := by
  rw [latticeShift_eq_shift]

open Classical in
/-- Under full-group ergodicity: for every `ε > 0`, almost surely, for all `x`
outside a finite set and all `z`, `|T(x, x + z) - μ(z)| ≤ ε max(|x|, |z|)`. -/
theorem ae_eventually_abs_passageTime_sub_le' {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ x in cofinite, ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ ε * max ‖toPlane x‖ ‖toPlane z‖ := by
  obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  set D := 2 * η + 2 * C with hD
  have hD0 : 0 ≤ D := by positivity
  set δ := min 1 (ε / (6 * D + 6)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : 2 * D * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (6 * D + 6) := min_le_right _ _
    have h2 : 2 * D * δ ≤ 2 * D * (ε / (6 * D + 6)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * D * (ε / (6 * D + 6)) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hε]
    linarith
  set θ := δ ^ 2 / 50 with hθ
  have hθδ : 25 * θ < δ ^ 2 := by rw [hθ]; linarith only [pow_pos hδ0 2]
  -- the excess is almost surely finite
  have hfin : ∀ᵐ ω ∂P, R418.excess μ η ω < ∞ := by
    filter_upwards [hμ] with ω hω using R418.excess_lt_top hη0 hω
  set s : ℕ → Set Config := fun M => {ω | ((M : ℝ≥0) : ℝ≥0∞) < R418.excess μ η ω} with hsdef
  have hsm : ∀ M, MeasurableSet (s M) := fun M =>
    measurableSet_lt measurable_const (R418.measurable_excess μ η)
  have hanti : Antitone s := fun a b hab ω hω =>
    show ((a : ℝ≥0) : ℝ≥0∞) < R418.excess μ η ω from lt_of_le_of_lt (by exact_mod_cast hab) hω
  have hinter : P (⋂ M, s M) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hfin)
    simp only [mem_iInter, hsdef, mem_ofPred_eq] at hω
    simp only [mem_ofPred_eq, not_lt, top_le_iff]
    by_contra hne
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hne
    exact absurd (hω M) (not_lt.2 (by exact_mod_cast hM.le))
  have htend := tendsto_measure_iInter_atTop (μ := P) (fun M => (hsm M).nullMeasurableSet)
    hanti ⟨0, measure_ne_top P _⟩
  rw [hinter] at htend
  have hθ0 : 0 < θ := by positivity
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hθ0))).exists
  have hMθ : P.real (s M) < θ := by
    rw [Measure.real]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hM |>.trans_le
      (ENNReal.toReal_ofReal hθ0.le).le
  filter_upwards [ae_eventually_card_filter_le_of_ergodic' hP (hsm M) hMθ] with ω ⟨r₀, hr₀⟩
  have hev := Shape.tendsto_norm_toPlane_cofinite.eventually
    (eventually_ge_atTop (max (max (2 / δ) r₀) (6 * M / ε)))
  filter_upwards [hev] with x hx z
  have hx1 : 2 / δ ≤ ‖toPlane x‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : (r₀ : ℝ) ≤ ‖toPlane x‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 6 * M / ε ≤ ‖toPlane x‖ := (le_max_right _ _).trans hx
  have hsx := R418.norm_toPlane_le_two_mul_supNorm x
  have hsx' := Shape.supNorm_le_norm_toPlane x
  obtain ⟨p, hpbad, hpx⟩ := R418.exists_good_near (bad := fun p => latticeShift p ω ∈ s M) hδ1
    hθδ hr₀ (x := x) (by
      have : 2 ≤ δ * ‖toPlane x‖ := by rwa [div_le_iff₀' hδ0] at hx1
      have h := mul_le_mul_of_nonneg_left hsx hδ0.le
      linarith only [this, h])
    (by
      have : (r₀ : ℝ) ≤ 2 * Shape.supNorm x := by linarith
      exact_mod_cast this)
  have hp : R418.excess μ η (R418.envAct p ω) ≤ (M : ℝ≥0) := by
    rw [← latticeShift_apply_eq_envAct]
    exact not_lt.1 hpbad
  have hb := R418.abs_sub_le_of_near hC hη0.le ω
    (fun w => R418.abs_sub_le_of_excess_envAct_le hp w) z (x := x)
  have hxp : ‖toPlane x - toPlane p‖ ≤ 2 * δ * ‖toPlane x‖ := by
    rw [← R418.toPlane_sub]
    have h1 := R418.norm_toPlane_le_two_mul_supNorm (x - p)
    rw [R418.supNorm_sub_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left hsx' hδ0.le
    linarith only [h1, hpx, h2]
  have hM' : 2 * (M : ℝ) ≤ ε / 3 * ‖toPlane x‖ := by
    rw [div_le_iff₀ hε] at hx3
    linarith only [hx3]
  have hz := le_max_right ‖toPlane x‖ ‖toPlane z‖
  have hxm := le_max_left ‖toPlane x‖ ‖toPlane z‖
  have hDx : D * ‖toPlane x - toPlane p‖ ≤ ε / 3 * ‖toPlane x‖ := by
    have := mul_le_mul_of_nonneg_left hxp hD0
    have h5 := mul_le_mul_of_nonneg_right hδD (norm_nonneg (toPlane x))
    linarith only [this, h5]
  simp only [NNReal.coe_natCast] at hb
  have e1 : η * ‖toPlane z‖ ≤ ε / 3 * max ‖toPlane x‖ ‖toPlane z‖ := by
    rw [hη]; exact mul_le_mul_of_nonneg_left hz (by positivity)
  have e2 : D * ‖toPlane x - toPlane p‖ ≤ ε / 3 * max ‖toPlane x‖ ‖toPlane z‖ :=
    hDx.trans (mul_le_mul_of_nonneg_left hxm (by positivity))
  have e3 : 2 * (M : ℝ) ≤ ε / 3 * max ‖toPlane x‖ ‖toPlane z‖ :=
    hM'.trans (mul_le_mul_of_nonneg_left hxm (by positivity))
  linarith

/-- A property holding for all but finitely many lattice points holds beyond some radius. -/
theorem exists_radius_of_eventually_cofinite {Q : ℤ × ℤ → Prop} (h : ∀ᶠ x in cofinite, Q x) :
    ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → Q x := by
  rw [eventually_cofinite] at h
  obtain ⟨B, hB⟩ := (h.image fun x => ‖toPlane x‖).bddAbove
  refine ⟨B + 1, fun x hx => ?_⟩
  by_contra hQ
  have := hB ⟨x, hQ, rfl⟩
  linarith

/-- **Remote roots (helper).** -/
theorem ae_remote_roots_of_isShapeNorm' {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ η * max ‖toPlane x‖ ‖toPlane z‖ := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ x in cofinite, ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤
        1 / ((k : ℝ) + 1) * max ‖toPlane x‖ ‖toPlane z‖ := fun k =>
    ae_eventually_abs_passageTime_sub_le' hP hμ (by positivity)
  filter_upwards [ae_all_iff.2 hk] with ω hω η hη
  obtain ⟨k, hkη⟩ := exists_nat_one_div_lt hη
  obtain ⟨N₀, hN₀⟩ := exists_radius_of_eventually_cofinite (hω k)
  refine ⟨N₀, fun x hx z => (hN₀ x hx z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hkη.le ((norm_nonneg _).trans (le_max_left _ _))

/-- **Moving roots from remote roots, deterministic form (helper).** -/
theorem moving_roots_of_remote_roots' (ω : Config) (g : ℤ × ℤ → ℝ)
    (hfar : ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - g z| ≤ η * max ‖toPlane x‖ ‖toPlane z‖)
    (hroot : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - g z| / ‖toPlane z‖) cofinite (𝓝 0))
    (R η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ, (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
      (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - g (y - x)| ≤ η * n := by
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set η' : ℝ := η / (4 * R' + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'R : ∀ n : ℝ, 0 ≤ n → η' * (4 * R' * n) ≤ η * n := by
    intro n hn
    rw [hη', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hη.le hn]
  obtain ⟨N₀, hN₀⟩ := hfar η' hη'0
  -- the finitely many near roots
  have hF : {x : ℤ × ℤ | ‖toPlane x‖ < N₀}.Finite := R418.finite_setOf_norm_toPlane_lt N₀
  have hnear : ∀ x ∈ {x : ℤ × ℤ | ‖toPlane x‖ < N₀}, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ,
      ‖toPlane z‖ ≤ 4 * R' * n → |(passageTime ω x (x + z) : ℝ) - g z| ≤ η * n := by
    intro x _
    have hev : ∀ᶠ z in cofinite, z ≠ 0 ∧
        |(passageTime ω x (x + z) : ℝ) - g z| / ‖toPlane z‖ < η' :=
      (eventually_cofinite_ne 0).and ((hroot x).eventually (eventually_lt_nhds hη'0))
    rw [eventually_cofinite] at hev
    obtain ⟨K, hK⟩ := (hev.image fun z => |(passageTime ω x (x + z) : ℝ) - g z|).bddAbove
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (K / η)
    refine eventually_atTop.2 ⟨n₀, fun n hn z hz => ?_⟩
    by_cases hzbad : ¬(z ≠ 0 ∧ |(passageTime ω x (x + z) : ℝ) - g z| / ‖toPlane z‖ < η')
    · have h1 := hK ⟨z, hzbad, rfl⟩
      have h2 : K / η ≤ n := hn₀.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hη] at h2
      linarith
    · push Not at hzbad
      obtain ⟨hz0, hlt⟩ := hzbad
      have hn' : 0 < ‖toPlane z‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hz0)
      rw [div_lt_iff₀ hn'] at hlt
      have h3 : η' * ‖toPlane z‖ ≤ η' * (4 * R' * n) := mul_le_mul_of_nonneg_left hz hη'0.le
      have h4 := hη'R n (Nat.cast_nonneg n)
      linarith
  have hnear' := (hF.eventually_all (l := atTop)).2 hnear
  filter_upwards [hnear'] with n hn x y hx hy
  have hxR : ‖toPlane x‖ ≤ 2 * R' * n := by
    have h1 := R418.norm_toPlane_le_abs_add_abs x
    have h2 : R * n ≤ R' * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
    linarith [hx.1, hx.2]
  have hyR : ‖toPlane y‖ ≤ 2 * R' * n := by
    have h1 := R418.norm_toPlane_le_abs_add_abs y
    have h2 : R * n ≤ R' * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
    linarith [hy.1, hy.2]
  have hzR : ‖toPlane (y - x)‖ ≤ 4 * R' * n := by
    rw [R418.toPlane_sub]
    have := norm_sub_le (toPlane y) (toPlane x)
    linarith
  have hxy : x + (y - x) = y := by abel
  by_cases hfarx : N₀ ≤ ‖toPlane x‖
  · have h := hN₀ x hfarx (y - x)
    rw [hxy] at h
    have hmax : max ‖toPlane x‖ ‖toPlane (y - x)‖ ≤ 4 * R' * n := by
      refine max_le ?_ hzR
      have : 0 ≤ 2 * R' * n := by positivity
      linarith
    calc |(passageTime ω x y : ℝ) - g (y - x)| ≤ η' * max ‖toPlane x‖ ‖toPlane (y - x)‖ := h
      _ ≤ η' * (4 * R' * n) := mul_le_mul_of_nonneg_left hmax hη'0.le
      _ ≤ η * n := hη'R n (Nat.cast_nonneg n)
  · have h := hn x (not_le.1 hfarx) (y - x) hzR
    rwa [hxy] at h

end AhlbergHoffman.A2
