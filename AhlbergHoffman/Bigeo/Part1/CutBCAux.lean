/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.CouplingLawAux
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Metric.Box

/-!
# Uniform shape theorem along a subsequence of cut environments

Along a deterministic subsequence `n_k`, the environments `V_{n_k}` satisfy the
shape theorem uniformly with error `ε (|x| + |y| + n_k)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Bigeo.Part1

/-- The bad event `A_{n,ε}`. -/
def shapeBad (μ : PlaneNorm) (n : ℕ) (ε : ℝ) : Set Config :=
  {ω | ∃ x y : ℤ × ℤ, ε * (‖toPlane x‖ + ‖toPlane y‖ + n) <
    |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))|}

theorem measurableSet_shapeBad (μ : PlaneNorm) (n : ℕ) (ε : ℝ) :
    MeasurableSet (shapeBad μ n ε) := by
  have : shapeBad μ n ε = ⋃ x : ℤ × ℤ, ⋃ y : ℤ × ℤ, {ω : Config | ε * (‖toPlane x‖ + ‖toPlane y‖ + n) <
    |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))|} := by
    ext ω; simp [shapeBad]
  rw [this]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y => ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((AhlbergHoffman.Shape.measurable_passageTime_real x y).sub_const _))

theorem shapeBad_antitone (μ : PlaneNorm) {ε : ℝ} (hε : 0 ≤ ε) :
    Antitone fun n : ℕ => shapeBad μ n ε := by
  intro m n hmn ω ⟨x, y, h⟩
  refine ⟨x, y, lt_of_le_of_lt ?_ h⟩
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  nlinarith

theorem tendsto_measure_shapeBad (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P (shapeBad μ n ε)) atTop (𝓝 0) := by
  obtain ⟨F, hF, hiid, -⟩ := hP
  have hae := R418.ae_abs_passageTime_sub_le hiid hμ
  have h0 : P (⋂ n : ℕ, shapeBad μ n ε) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro ω hω hgood
    obtain ⟨K, hK0, hK⟩ := hgood (ε / 2) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / ε)
    obtain ⟨x, y, hxy⟩ := Set.mem_iInter.1 hω n
    have := hK x y
    rw [← R418.toPlane_sub] at this
    have hn' : 2 * K < ε * n := by
      have := (div_lt_iff₀ hε).1 hn; linarith
    have h1 := norm_nonneg (toPlane x)
    have h2 := norm_nonneg (toPlane y)
    nlinarith [mul_nonneg hε.le h1, mul_nonneg hε.le h2]
  have := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => shapeBad μ n ε)
    (fun n => (measurableSet_shapeBad μ n ε).nullMeasurableSet) (shapeBad_antitone μ hε.le)
    ⟨0, measure_ne_top _ _⟩
  rwa [h0] at this

theorem map_cutV (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (n : ℕ) :
    (P.prod (auxLaw P)).map (fun p : Config × AuxConfig => cutV J n p.1 p.2) = P := by
  have h : (P.prod (auxLaw P)).map
      (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) = P.prod P := by
    obtain ⟨F, hF, hiid, -⟩ := hP
    have hPeq : P = Measure.infinitePi fun _ : Edge => F :=
      eq_infinitePi_of_iIndepFun hiid.1 hiid.2
    subst hPeq
    exact map_cut_coupling_infinitePi F J n
  have h2 := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map measurable_fst
    ((measurable_cutV J n).prodMk (measurable_cutW J n))] at h2
  rw [Measure.map_fst_prod] at h2
  simpa [Function.comp_def] using h2

theorem exists_subseq_shape_cutV (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ ε > 0, ∀ᶠ k in atTop, ∀ x y : ℤ × ℤ,
      |(passageTime (cutV J (nk k) p.1 p.2) x y : ℝ) - μ.1 (toPlane (y - x))| ≤
        ε * (‖toPlane x‖ + ‖toPlane y‖ + nk k) := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, P (shapeBad μ n ((1 / 2) ^ k)) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have h := tendsto_measure_shapeBad P hP μ hμ (hpos k)
    have hlt : (0 : ℝ≥0∞) < (1 / 2) ^ k := by
      apply ENNReal.pow_pos; simp
    exact eventually_atTop.1 ((h.eventually (gt_mem_nhds hlt)).mono fun n hn => hn.le)
  choose N hN using hN
  let nk : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), N i
  have hnk : StrictMono nk := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have := Finset.sum_range_succ N (k + 1)
    simp only [nk]
    omega
  have hnkN : ∀ k, N k ≤ nk k := fun k => by
    have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : k < k + 1))
    simp only [nk]; omega
  refine ⟨nk, hnk, ?_⟩
  set S : ℕ → Set (Config × AuxConfig) :=
    fun k => (fun p => cutV J (nk k) p.1 p.2) ⁻¹' shapeBad μ (nk k) ((1 / 2) ^ k) with hS
  have hmeas : ∀ k, (P.prod (auxLaw P)) (S k) = P (shapeBad μ (nk k) ((1 / 2) ^ k)) := by
    intro k
    rw [hS]
    simp only
    rw [← Measure.map_apply (measurable_cutV J (nk k)) (measurableSet_shapeBad μ _ _),
      map_cutV P hP μ J (nk k)]
  have hsum : (∑' k, (P.prod (auxLaw P)) (S k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) ?_ (ENNReal.tsum_le_tsum fun k => ?_)
    · rw [ENNReal.tsum_geometric]
      simp
    · rw [hmeas k]; exact hN k _ (hnkN k)
  filter_upwards [ae_eventually_notMem hsum] with p hp ε hε
  have hev : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k ≤ ε :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (ge_mem_nhds hε)
  filter_upwards [hp, hev] with k hk hke x y
  have hk' : p ∉ (fun p => cutV J (nk k) p.1 p.2) ⁻¹' shapeBad μ (nk k) ((1 / 2) ^ k) := hk
  simp only [mem_preimage, shapeBad, mem_ofPred_eq, not_exists, not_lt] at hk'
  refine (hk' x y).trans (mul_le_mul_of_nonneg_right hke ?_)
  have := norm_nonneg (toPlane x); have := norm_nonneg (toPlane y); positivity

end AhlbergHoffman.Bigeo.Part1
