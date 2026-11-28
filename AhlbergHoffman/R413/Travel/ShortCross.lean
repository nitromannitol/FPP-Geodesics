/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Travel.Lemma3
public import AhlbergHoffman.R413.Glue.Scales

/-!
# Short crossings

`shortCrossStatement`: for every `C`, `P(E(s, n)) → 1` jointly as `s → ∞` and `1 ≤ n ≤ C s`.

If `n` is large, local near-optimal travel at scale `n` between `0` and `(n, ⌊bn⌋)`, with error
`K n / (2C)` and tube radius `min(1/2, 1/C) n`, gives a crossing inside `D(s, n)` of cost below
`m₀ n + K s`. If `n` is bounded, the straight horizontal path from `(0, 0)` to `(n, 0)` lies in
`D(s, n)` for large `s` and its cost is a finite random variable.

We also record the conversion of walks to vertex sequences (`walk_toSeq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Convex

/-- A walk as a vertex sequence. -/
theorem walk_toSeq (ω : Config) {u v : ℤ × ℤ} (w : grid.Walk u v) :
    IsLPath w.getVert w.length ∧ w.getVert 0 = u ∧ w.getVert w.length = v ∧
      (∀ k, w.getVert k ∈ w.support) ∧ segCost ω w.getVert 0 w.length = walkCost ω w := by
  refine ⟨fun k hk => w.adj_getVert_succ hk, w.getVert_zero, w.getVert_length,
    fun k => w.getVert_mem_support k, ?_⟩
  rw [segCost, ← Finset.range_eq_Ico, walkCost_eq_sum]

/-- The cost of the straight horizontal path from `(0, 0)` to `(n, 0)`. -/
noncomputable def straightCost (ω : Config) (n : ℕ) : ℝ :=
  segCost ω (fun k => ((k : ℤ), (0 : ℤ))) 0 n

theorem measurable_straightCost (n : ℕ) : Measurable fun ω => straightCost ω n := by
  unfold straightCost segCost
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply (toEdge ((k : ℤ), (0 : ℤ)) (((k + 1 : ℕ) : ℤ), (0 : ℤ)))).coe_nnreal_real

theorem tendsto_measure_lt_of_measurable {P : Measure Config} [IsProbabilityMeasure P]
    {X : Config → ℝ} (hX : Measurable X) :
    Tendsto (fun x : ℝ => P {ω | x < X ω}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun x : ℝ => {ω | x < X ω})
    (fun x => (measurableSet_lt measurable_const hX).nullMeasurableSet)
    (fun x x' h ω hω => lt_of_le_of_lt h hω) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ x : ℝ, {ω : Config | x < X ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨_, le_rfl⟩
  rw [hempty, measure_empty] at h
  exact h

theorem constK_ge (aL aR : ℝ) : 100 ≤ constK aL aR := by
  rw [constK]; nlinarith [abs_nonneg aL, abs_nonneg aR]

/-- **Short crossings.** -/
theorem shortCrossStatement : ShortCrossStatement := by
  intro P _ F _ hP hF μ hμ b hb C δ hδ
  set m₀ := μ.1 (dirVec b) with hm₀
  set K := constK (aLeft μ.1 b) (aRight μ.1 b) with hK
  have hK100 : 100 ≤ K := constK_ge _ _
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  set η₃ := K / (2 * C') with hη₃
  set δ₃ := min (1 / 2) (1 / C') with hδ₃
  have hδ₃pos : 0 < δ₃ := lt_min (by norm_num) (by positivity)
  obtain ⟨n₀, hn₀⟩ := lemma3 hP hμ (D := 3) (η := η₃) (δ := δ₃) (by norm_num) (by positivity)
    hδ₃pos hδ
  set N₀ := ⌈max n₀ 2⌉₊ with hN₀
  -- bounded `n`
  have hsmall : ∀ᶠ x : ℝ in atTop, ∀ n ∈ Finset.range N₀, P {ω | x < straightCost ω n} ≤ δ :=
    (Finset.eventually_all _).2 fun n _ =>
      (tendsto_measure_lt_of_measurable (measurable_straightCost n)).eventually (Iic_mem_nhds hδ)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hsmall
  have hμe := apply_nonneg μ.1 e1
  refine ⟨⌈max (max ((x₀ + 1) / K) N₀) (2 * μ.1 e1 / K + 1)⌉₊ + 1, fun s n hs hn hnC => ?_⟩
  have hsR : max (max ((x₀ + 1) / K) N₀) (2 * μ.1 e1 / K + 1) + 1 ≤ (s : ℝ) := by
    have := Nat.le_ceil (max (max ((x₀ + 1) / K) N₀) (2 * μ.1 e1 / K + 1))
    have h2 : ((⌈max (max ((x₀ + 1) / K) N₀) (2 * μ.1 e1 / K + 1)⌉₊ + 1 : ℕ) : ℝ) ≤ s := by
      exact_mod_cast hs
    push_cast at h2
    linarith
  have hKpos : 0 < K := by linarith
  have hs1 : (1 : ℝ) ≤ s := by
    have : (0 : ℝ) ≤ max (max ((x₀ + 1) / K) N₀) (2 * μ.1 e1 / K + 1) :=
      le_trans (by positivity) (le_max_right _ _)
    linarith
  rcases lt_or_ge n N₀ with hnN | hnN
  · -- bounded `n`: the straight path
    have hNs : (N₀ : ℝ) ≤ s := by
      have := le_max_right ((x₀ + 1) / K) (N₀ : ℝ)
      have := le_max_left (max ((x₀ + 1) / K) (N₀ : ℝ)) (2 * μ.1 e1 / K + 1)
      linarith
    have hxs : x₀ ≤ K * s - 1 := by
      have h1 := le_max_left ((x₀ + 1) / K) (N₀ : ℝ)
      have h2 := le_max_left (max ((x₀ + 1) / K) (N₀ : ℝ)) (2 * μ.1 e1 / K + 1)
      have h3 : (x₀ + 1) / K ≤ s := by linarith
      rw [div_le_iff₀ hKpos] at h3
      linarith
    refine le_trans (measure_mono fun ω hω => ?_) (hx₀ (K * s - 1) hxs n (Finset.mem_range.2 hnN))
    simp only [mem_compl_iff, crossEvent, mem_ofPred_eq, not_exists, not_and] at hω
    have hpath : IsLPath (fun k => ((k : ℤ), (0 : ℤ))) n := by
      intro k _
      rw [grid_adj_iff]
      left; ext <;> simp
    have hreg : ∀ k ≤ n, ((k : ℤ), (0 : ℤ)) ∈ DRegion b s n := by
      intro k hk
      have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
      have hnR : (n : ℝ) ≤ N₀ := by exact_mod_cast hnN.le
      refine ⟨by omega, by omega, ?_⟩
      simp only [rc]
      push_cast
      rw [zero_sub, abs_neg, abs_mul, Nat.abs_cast]
      have := mul_le_mul hb hkR (Nat.cast_nonneg k) zero_le_one
      linarith
    have h := hω (fun k => ((k : ℤ), (0 : ℤ))) n hpath (by simp) (by simp) hreg
    show K * s - 1 < straightCost ω n
    rw [straightCost]
    have : 0 ≤ m₀ * n := mul_nonneg (apply_nonneg _ _) (Nat.cast_nonneg n)
    linarith [not_lt.1 h]
  · -- large `n`: Lemma 3 at scale `n`
    have hn2 : (2 : ℝ) ≤ n := by
      have h1 := Nat.le_ceil (max n₀ 2)
      have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hnN
      linarith [le_max_right n₀ 2]
    have hnn₀ : n₀ ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (max n₀ 2)
      have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hnN
      linarith [le_max_left n₀ 2]
    have hnorm : ‖toPlane (zt b n) - toPlane 0‖ ≤ 3 * n := by
      have h1 := norm_toPlane_zt_le hb n
      have : toPlane (0 : ℤ × ℤ) = 0 := by rw [eq_iff]; simp [toPlane]
      rw [this, sub_zero]
      linarith
    refine le_trans (measure_mono (compl_subset_compl.2 fun ω hω => ?_)) (hn₀ n hnn₀ 0 (zt b n) hnorm)
    obtain ⟨W, hWc, hWt⟩ := hω
    obtain ⟨hz, hz0, hzl, hzs, hzc⟩ := walk_toSeq ω W
    have hnC' : (n : ℝ) ≤ C' * s := hnC.trans (by gcongr; exact le_max_left _ _)
    have h0 : toPlane (0 : ℤ × ℤ) = 0 := by rw [eq_iff]; simp [toPlane]
    refine ⟨W.getVert, W.length, hz, by rw [hz0]; rfl, by rw [hzl]; simp [zt], fun k _ => ?_, ?_⟩
    · -- the tube lies in `D(s, n)`
      have hx := hWt _ (hzs k)
      set x := W.getVert k
      have hne : (segment ℝ (toPlane (0 : ℤ × ℤ)) (toPlane (zt b n))).Nonempty :=
        ⟨_, left_mem_segment ℝ _ _⟩
      obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).1 (lt_of_le_of_lt hx (lt_add_one _))
      obtain ⟨a, t, ha, ht, hat, rfl⟩ := hy
      rw [h0, smul_zero, zero_add] at hxy
      rw [dist_eq_norm] at hxy
      have hc0 := abs_apply_le_norm (toPlane x - t • toPlane (zt b n)) 0
      have hc1 := abs_apply_le_norm (toPlane x - t • toPlane (zt b n)) 1
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
      have e0 : toPlane x 0 = x.1 := by simp [toPlane]
      have e1' : toPlane x 1 = x.2 := by simp [toPlane]
      have f0 : toPlane (zt b n) 0 = n := by simp [toPlane, zt]
      have f1 : toPlane (zt b n) 1 = ⌊b * n⌋ := by simp [toPlane, zt]
      rw [e0, f0] at hc0
      rw [e1', f1] at hc1
      have ht1 : t ≤ 1 := by linarith
      have hδn : δ₃ * n ≤ n / 2 := by
        have := min_le_left (1 / 2 : ℝ) (1 / C')
        nlinarith
      have hδs : δ₃ * n ≤ s := by
        have h1 : δ₃ ≤ 1 / C' := min_le_right _ _
        have h2 : δ₃ * n ≤ 1 / C' * (C' * s) := by
          calc δ₃ * n ≤ 1 / C' * n := by gcongr
            _ ≤ 1 / C' * (C' * s) := by gcongr
        rwa [one_div, inv_mul_cancel_left₀ (by positivity)] at h2
      have hc0' := lt_of_le_of_lt hc0 hxy
      have hc1' := lt_of_le_of_lt hc1 hxy
      have hfl : |(⌊b * n⌋ : ℝ) - b * n| ≤ 1 := abs_floor_sub_le _
      have htn : 0 ≤ t * n := mul_nonneg ht (Nat.cast_nonneg n)
      have htn' : t * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) ht1
      have hX := abs_lt.1 hc0'
      refine ⟨?_, ?_, ?_⟩
      · have : (-(n : ℤ) : ℝ) ≤ x.1 := by push_cast; linarith
        exact_mod_cast this
      · have : (x.1 : ℝ) ≤ ((2 * n : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · simp only [rc]
        have e : (x.2 : ℝ) - b * x.1 = ((x.2 : ℝ) - t * ⌊b * n⌋) - b * ((x.1 : ℝ) - t * n) +
            t * ((⌊b * n⌋ : ℝ) - b * n) := by ring
        have h1 : |b * ((x.1 : ℝ) - t * n)| ≤ δ₃ * n + 1 := by
          rw [abs_mul]
          calc |b| * |(x.1 : ℝ) - t * n| ≤ 1 * |(x.1 : ℝ) - t * n| := by gcongr
            _ ≤ δ₃ * n + 1 := by rw [one_mul]; exact hc0'.le
        have h2 : |t * ((⌊b * n⌋ : ℝ) - b * n)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg ht]
          calc t * |(⌊b * n⌋ : ℝ) - b * n| ≤ 1 * 1 := by gcongr
            _ = 1 := one_mul 1
        rw [e]
        calc |((x.2 : ℝ) - t * ⌊b * n⌋) - b * ((x.1 : ℝ) - t * n) + t * ((⌊b * n⌋ : ℝ) - b * n)|
            ≤ |(x.2 : ℝ) - t * ⌊b * n⌋| + |b * ((x.1 : ℝ) - t * n)| +
                |t * ((⌊b * n⌋ : ℝ) - b * n)| :=
              (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ ≤ (δ₃ * n + 1) + (δ₃ * n + 1) + 1 := add_le_add (add_le_add hc1'.le h1) h2
          _ ≤ 8 * s := by linarith
    · -- the cost
      rw [hzc]
      have hcost : μ.1 (toPlane (zt b n) - toPlane 0) ≤ n * m₀ + μ.1 e1 := by
        rw [h0, sub_zero]; exact seminorm_toPlane_zt_le μ.1 n
      have hη : η₃ * n ≤ K * s / 2 := by
        rw [hη₃, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have he1 : μ.1 e1 < K * s / 2 := by
        have h1 := le_max_right (max ((x₀ + 1) / K) (N₀ : ℝ)) (2 * μ.1 e1 / K + 1)
        have h2 : 2 * μ.1 e1 / K < s := by linarith
        rw [div_lt_iff₀ hKpos] at h2
        linarith
      linarith

/-- **The good-scale statement with the short crossings proved**: the long-crossing lemma and the
deficient-path lemma give the good-scale statement. -/
theorem goodScaleStatement_of_lemma6_lemma8 (h6 : Lemma6Statement) (h8 : Lemma8Statement) :
    GoodScaleStatement :=
  goodScaleStatement_of h6 shortCrossStatement h8

end AhlbergHoffman.R413
