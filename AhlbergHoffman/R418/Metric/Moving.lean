/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv

/-!
# The `metric` lemma: the moving-root shape estimate

For i.i.d. weights with shape norm `μ`:

* `ae_forall_root_tendsto`: almost surely `T(x, x + z) = μ(z) + o(|z|)` at every root `x`;
* `ae_eventually_abs_passageTime_sub_le`: the moving-root estimate: for every `ε > 0`, almost
  surely, for all large `|x|` and all `z`, `|T(x, x + z) - μ(z)| ≤ ε max(|x|, |z|)`;
* `ae_abs_passageTime_sub_le`: the uniform form `|T(x, y) - μ(y - x)| ≤ ε (|x| + |y|) + K`, for
  every `ε > 0` on one event, from which the box shape estimate follows (`ae_boxshape`).

The proof: with `R_η(x) = sup_z (|T(x, x + z) - μ(z)| - η |z|)₊` (`excess`), the square
ergodic theorem bounds the density of the sites with `R_η > M`, so every large `x` has a site `p`
with `R_η(p) ≤ M` within `δ |x|` (`exists_good_near`); the triangle inequality at `p`
(`abs_sub_le_of_near`) concludes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

/-! ### Shifts as powers of coordinate permutations -/

theorem edgeShift_neg (v : ℤ × ℤ) : Bridge.edgeShift (-v) = (Bridge.edgeShift v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← Bridge.edgeShift_add, neg_add_cancel, Bridge.edgeShift_zero]

theorem edgeShift_zpow (v : ℤ × ℤ) (n : ℤ) :
    Bridge.edgeShift v ^ n = Bridge.edgeShift (n • v) := by
  induction n using Int.induction_on with
  | zero => simp [Bridge.edgeShift_zero]
  | succ n ih => rw [zpow_add_one, ih, ← Bridge.edgeShift_add, add_smul, one_smul]
  | pred n ih =>
    rw [zpow_sub_one, ih, ← edgeShift_neg, ← Bridge.edgeShift_add, sub_smul, one_smul,
      sub_eq_add_neg]

theorem comp_edgeShift_zpow (ω : Config) (i j : ℤ) :
    ω ∘ ⇑(Bridge.edgeShift (0, 1) ^ j) ∘ ⇑(Bridge.edgeShift (1, 0) ^ i) = envAct (i, j) ω := by
  rw [envAct, Shape.shift_apply, ← Equiv.Perm.coe_mul, edgeShift_zpow, edgeShift_zpow,
    ← Bridge.edgeShift_add]
  congr 3
  ext <;> simp

/-! ### Roots -/

variable {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm}

/-- Almost surely the shape asymptotics hold at every root. -/
theorem ae_forall_root_tendsto [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) := by
  refine ae_all_iff.2 fun x => ?_
  filter_upwards [(Shape.measurePreserving_shift hP x).quasiMeasurePreserving.ae hμ] with ω hω
  refine hω.congr fun z => ?_
  rw [Shape.passageTime_shift, zero_add, add_comm z x]

/-! ### The excess of a configuration -/

/-- `R_η = sup_z (|T(0, z) - μ(z)| - η |z|)₊`. -/
noncomputable def excess (μ : PlaneNorm) (η : ℝ) (ω : Config) : ℝ≥0∞ :=
  ⨆ z : ℤ × ℤ, ENNReal.ofReal (|(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| - η * ‖toPlane z‖)

theorem measurable_excess (μ : PlaneNorm) (η : ℝ) : Measurable (excess μ η) :=
  Measurable.iSup fun z => ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp
      ((Shape.measurable_passageTime_real 0 z).sub measurable_const)).sub measurable_const)

theorem excess_lt_top {η : ℝ} (hη : 0 < η) {ω : Config}
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0)) : excess μ η ω < ∞ := by
  obtain ⟨K, -, hK⟩ := exists_bound_of_tendsto
    (f := fun z => (passageTime ω 0 z : ℝ) - μ.1 (toPlane z)) h hη
  refine lt_of_le_of_lt (iSup_le fun z => ?_) (ENNReal.ofReal_lt_top (r := K))
  exact ENNReal.ofReal_le_ofReal (by linarith [hK z])

theorem abs_sub_le_of_excess_le {η : ℝ} {ω : Config} {M : ℝ≥0} (h : excess μ η ω ≤ M)
    (z : ℤ × ℤ) : |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| ≤ η * ‖toPlane z‖ + M := by
  have h1 := (le_iSup (fun z : ℤ × ℤ => ENNReal.ofReal
    (|(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| - η * ‖toPlane z‖)) z).trans h
  rw [← ENNReal.ofReal_coe_nnreal] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff M.2).1 h1
  rw [sub_le_iff_le_add] at h2
  rw [add_comm]
  exact h2

/-- The excess at a root `p`. -/
theorem abs_sub_le_of_excess_envAct_le {η : ℝ} {ω : Config} {M : ℝ≥0} {p : ℤ × ℤ}
    (h : excess μ η (envAct p ω) ≤ M) (w : ℤ × ℤ) :
    |(passageTime ω p (p + w) : ℝ) - μ.1 (toPlane w)| ≤ η * ‖toPlane w‖ + M := by
  have := abs_sub_le_of_excess_le h w
  rwa [passageTime_envAct, zero_add, add_comm w p] at this

/-! ### The triangle inequality at a good site -/

/-- The triangle inequality at a good site `p`. -/
theorem abs_sub_le_of_near {C η M : ℝ} (hC : ∀ v, μ.1 v ≤ C * ‖v‖) (hη : 0 ≤ η) (ω : Config)
    {x p : ℤ × ℤ}
    (hp : ∀ w, |(passageTime ω p (p + w) : ℝ) - μ.1 (toPlane w)| ≤ η * ‖toPlane w‖ + M)
    (z : ℤ × ℤ) :
    |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤
      η * ‖toPlane z‖ + (2 * η + 2 * C) * ‖toPlane x - toPlane p‖ + 2 * M := by
  set d := toPlane x - toPlane p with hd
  have hx := hp (x - p)
  have hy := hp (x + z - p)
  rw [show p + (x - p) = x by abel, toPlane_sub] at hx
  rw [show p + (x + z - p) = x + z by abel, toPlane_sub, toPlane_add,
    show toPlane x + toPlane z - toPlane p = d + toPlane z by rw [hd]; abel] at hy
  rw [← hd] at hx
  have t1 : (passageTime ω x (x + z) : ℝ) ≤ passageTime ω x p + passageTime ω p (x + z) := by
    exact_mod_cast Shape.passageTime_triangle ω x p (x + z)
  have t2 : (passageTime ω p (x + z) : ℝ) ≤ passageTime ω p x + passageTime ω x (x + z) := by
    exact_mod_cast Shape.passageTime_triangle ω p x (x + z)
  have t3 : (passageTime ω x p : ℝ) = passageTime ω p x := by
    rw [Shape.passageTime_symm]
  have m1 : μ.1 (d + toPlane z) ≤ μ.1 d + μ.1 (toPlane z) := map_add_le_add μ.1 _ _
  have m2 : μ.1 (toPlane z) ≤ μ.1 (d + toPlane z) + μ.1 d := by
    have := map_add_le_add μ.1 (d + toPlane z) (-d)
    rwa [add_neg_cancel_comm, map_neg_eq_map] at this
  have m3 : μ.1 d ≤ C * ‖d‖ := hC d
  have n1 : ‖d + toPlane z‖ ≤ ‖d‖ + ‖toPlane z‖ := norm_add_le _ _
  have n2 := mul_le_mul_of_nonneg_left n1 hη
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

/-! ### Good sites -/

theorem supNorm_add_le (x y : ℤ × ℤ) :
    Shape.supNorm (x + y) ≤ Shape.supNorm x + Shape.supNorm y := by
  simp only [Shape.supNorm, Prod.fst_add, Prod.snd_add]
  have h1 := Int.natAbs_add_le x.1 y.1
  have h2 := Int.natAbs_add_le x.2 y.2
  omega

theorem supNorm_neg (x : ℤ × ℤ) : Shape.supNorm (-x) = Shape.supNorm x := by
  simp [Shape.supNorm]

theorem supNorm_sub_comm (x y : ℤ × ℤ) : Shape.supNorm (x - y) = Shape.supNorm (y - x) := by
  rw [← neg_sub, supNorm_neg]

open Classical in
/-- **Good sites**, counting part: if the bad sites have density at most `θ` in large
boxes and `25 θ < δ²`, every site of large sup norm `s` has a good site within sup distance
`δ s`. -/
theorem exists_good_near {bad : ℤ × ℤ → Prop} {θ δ : ℝ} (hδ1 : δ ≤ 1)
    (hθ : 25 * θ < δ ^ 2) {r₀ : ℕ}
    (hcount : ∀ r ≥ r₀, (((Shape.box r).filter bad).card : ℝ) ≤ θ * (2 * r + 1) ^ 2)
    {x : ℤ × ℤ} (hx1 : 1 ≤ δ * Shape.supNorm x) (hx2 : r₀ ≤ 2 * Shape.supNorm x) :
    ∃ p, ¬ bad p ∧ (Shape.supNorm (p - x) : ℝ) ≤ δ * Shape.supNorm x := by
  classical
  set s := Shape.supNorm x with hs
  have hδ0 : 0 < δ := by
    by_contra h
    push Not at h
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  set k := ⌊δ * s⌋₊ with hk
  have hk1 : (k : ℝ) ≤ δ * s := Nat.floor_le (by positivity)
  have hk2 : δ * s < k + 1 := Nat.lt_floor_add_one _
  have hks : k ≤ s := by
    have : (k : ℝ) ≤ s := hk1.trans (by nlinarith)
    exact_mod_cast this
  by_contra hall
  push Not at hall
  have hsub : (Shape.box k).map (addRightEmbedding x) ⊆ (Shape.box (2 * s)).filter bad := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    have hqk : Shape.supNorm q ≤ k := by
      simp only [Shape.box, Finset.mem_product, Finset.mem_Icc] at hq
      simp only [Shape.supNorm, max_le_iff]
      omega
    refine Finset.mem_filter.2 ⟨Shape.mem_box ?_, ?_⟩
    · have := supNorm_add_le q x
      simp only [addRightEmbedding_apply] at *
      omega
    · by_contra hb
      have := hall (q + x) hb
      simp only [add_sub_cancel_right] at this
      have : (Shape.supNorm q : ℝ) ≤ k := by exact_mod_cast hqk
      linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Shape.card_box] at hcard
  have hc := hcount (2 * s) hx2
  have hcard' : ((2 * k + 1) ^ 2 : ℝ) ≤ θ * (2 * ((2 * s : ℕ) : ℝ) + 1) ^ 2 :=
    le_trans (by exact_mod_cast hcard) hc
  push_cast at hcard'
  have h1 : δ * s ≤ 2 * k + 1 := by linarith
  have h2 : (δ * s) ^ 2 ≤ (2 * k + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (4 * (s : ℝ) + 1) ^ 2 ≤ 25 * s ^ 2 := by nlinarith
  have hθ0 : 0 ≤ θ := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (2 * (k : ℝ) + 1), sq_nonneg (4 * (s : ℝ) + 1)]
  have h4 : θ * (4 * (s : ℝ) + 1) ^ 2 ≤ θ * (25 * s ^ 2) := mul_le_mul_of_nonneg_left h3 hθ0
  have h5 : δ ^ 2 * s ^ 2 ≤ 25 * θ * s ^ 2 := by nlinarith
  have h6 : δ ^ 2 ≤ 25 * θ := le_of_mul_le_mul_right (by nlinarith) (by positivity : (0:ℝ) < s ^ 2)
  linarith

open Classical in
/-- **Good sites**, ergodic part: by the square ergodic theorem, almost surely the sites
`p` with `envAct p ω ∈ A` have density at most `θ > P(A)` in all large boxes. -/
theorem ae_eventually_card_filter_le [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    {A : Set Config} (hA : MeasurableSet A) {θ : ℝ} (hθ : P.real A < θ) :
    ∀ᵐ ω ∂P, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      (((Shape.box r).filter fun p => envAct p ω ∈ A).card : ℝ) ≤ θ * (2 * r + 1) ^ 2 := by
  classical
  set f : Config → ℝ := A.indicator fun _ => 1 with hf
  have hfm : Measurable f := measurable_const.indicator hA
  have hfC : ∀ ω, |f ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [hf, h]
  have hsq := ae_tendsto_squareAverage_comp_perm hP.1 hP.2 (Bridge.edgeShift (0, 1))
    (Bridge.eventually_disjoint_iterate_edgeShift (v := (1, 0)) (by decide)) hfm hfC
  have hint : ∫ ω, f ω ∂P = P.real A := by
    rw [hf, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  filter_upwards [hsq] with ω hω
  rw [hint] at hω
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hω.eventually (gt_mem_nhds hθ))
  refine ⟨r₀, fun r hr => ?_⟩
  have h := hr₀ r hr
  have hpos : (0 : ℝ) < (2 * r + 1) ^ 2 := by positivity
  rw [div_lt_iff₀ hpos] at h
  have hsum : (∑ i ∈ Finset.Icc (-(r : ℤ)) r, ∑ j ∈ Finset.Icc (-(r : ℤ)) r,
      f (ω ∘ ⇑(Bridge.edgeShift (0, 1) ^ j) ∘ ⇑(Bridge.edgeShift (1, 0) ^ i))) =
      (((Shape.box r).filter fun p => envAct p ω ∈ A).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Shape.box, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [comp_edgeShift_zpow]
    simp only [hf, Set.indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum] at h
  exact h.le

/-! ### The moving-root estimate -/

open Classical in
/-- **The moving-root estimate.** For every `ε > 0`, almost surely, for all `x` outside a finite set and all
`z`, `|T(x, x + z) - μ(z)| ≤ ε max(|x|, |z|)`. -/
theorem ae_eventually_abs_passageTime_sub_le [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hμ : IsShapeNorm P μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ x in cofinite, ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ ε * max ‖toPlane x‖ ‖toPlane z‖ := by
  classical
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
      nlinarith
    linarith
  set θ := δ ^ 2 / 50 with hθ
  have hθδ : 25 * θ < δ ^ 2 := by rw [hθ]; nlinarith [pow_pos hδ0 2]
  -- the excess is almost surely finite
  have hfin : ∀ᵐ ω ∂P, excess μ η ω < ∞ := by
    filter_upwards [hμ] with ω hω using excess_lt_top hη0 hω
  set s : ℕ → Set Config := fun M => {ω | ((M : ℝ≥0) : ℝ≥0∞) < excess μ η ω} with hsdef
  have hsm : ∀ M, MeasurableSet (s M) := fun M =>
    measurableSet_lt measurable_const (measurable_excess μ η)
  have hanti : Antitone s := fun a b hab ω hω =>
    show ((a : ℝ≥0) : ℝ≥0∞) < excess μ η ω from lt_of_le_of_lt (by exact_mod_cast hab) hω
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
  filter_upwards [ae_eventually_card_filter_le hP (hsm M) hMθ] with ω ⟨r₀, hr₀⟩
  have hev := Shape.tendsto_norm_toPlane_cofinite.eventually
    (eventually_ge_atTop (max (max (2 / δ) r₀) (6 * M / ε)))
  filter_upwards [hev] with x hx z
  have hx1 : 2 / δ ≤ ‖toPlane x‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : (r₀ : ℝ) ≤ ‖toPlane x‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 6 * M / ε ≤ ‖toPlane x‖ := (le_max_right _ _).trans hx
  have hsx := norm_toPlane_le_two_mul_supNorm x
  have hsx' := Shape.supNorm_le_norm_toPlane x
  obtain ⟨p, hpbad, hpx⟩ := exists_good_near (bad := fun p => envAct p ω ∈ s M) hδ1 hθδ hr₀
    (x := x) (by
      have : 2 ≤ δ * ‖toPlane x‖ := by rwa [div_le_iff₀' hδ0] at hx1
      nlinarith)
    (by
      have : (r₀ : ℝ) ≤ 2 * Shape.supNorm x := by linarith
      exact_mod_cast this)
  have hp : excess μ η (envAct p ω) ≤ (M : ℝ≥0) := not_lt.1 hpbad
  have hb := abs_sub_le_of_near hC hη0.le ω (fun w => abs_sub_le_of_excess_envAct_le hp w) z
    (x := x)
  have hxp : ‖toPlane x - toPlane p‖ ≤ 2 * δ * ‖toPlane x‖ := by
    rw [← toPlane_sub]
    have h1 := norm_toPlane_le_two_mul_supNorm (x - p)
    rw [supNorm_sub_comm] at h1
    nlinarith
  have hM' : 2 * (M : ℝ) ≤ ε / 3 * ‖toPlane x‖ := by
    rw [div_le_iff₀ hε] at hx3
    nlinarith
  have hz := le_max_right ‖toPlane x‖ ‖toPlane z‖
  have hxm := le_max_left ‖toPlane x‖ ‖toPlane z‖
  have hDx : D * ‖toPlane x - toPlane p‖ ≤ ε / 3 * ‖toPlane x‖ := by
    have := mul_le_mul_of_nonneg_left hxp hD0
    nlinarith [norm_nonneg (toPlane x)]
  simp only [NNReal.coe_natCast] at hb
  have e1 : η * ‖toPlane z‖ ≤ ε / 3 * max ‖toPlane x‖ ‖toPlane z‖ := by
    rw [hη]; exact mul_le_mul_of_nonneg_left hz (by positivity)
  have e2 : D * ‖toPlane x - toPlane p‖ ≤ ε / 3 * max ‖toPlane x‖ ‖toPlane z‖ :=
    hDx.trans (mul_le_mul_of_nonneg_left hxm (by positivity))
  have e3 : 2 * (M : ℝ) ≤ ε / 3 * max ‖toPlane x‖ ‖toPlane z‖ :=
    hM'.trans (mul_le_mul_of_nonneg_left hxm (by positivity))
  linarith

end AhlbergHoffman.R418
