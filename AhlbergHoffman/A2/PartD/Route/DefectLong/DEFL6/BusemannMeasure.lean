/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.BusemannAlg
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Measurability of the restricted Busemann increment and its shifts

The truncated increment `dlStep` of two restricted Busemann functions at the sites `0, 1`, its
measurability, and its behaviour under the joint shift; plus elementary real-analysis lemmas for the
Birkhoff-type averaging in the proof of the equality of restricted Busemann functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

instance dlCountableWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  SimpleGraph.Walk.support_injective.countable

theorem measurable_passageTimeIn (H : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    Measurable fun ω : Config => passageTimeIn ω H x y := by
  unfold passageTimeIn
  refine Measurable.iInf fun p => Measurable.iInf_Prop _ ?_
  exact (Shape.measurable_walkCost p).coe_nnreal_ennreal

theorem measurable_passageTimeIn_ray {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (H : Set (ℤ × ℤ)) (x : ℤ × ℤ) (k : ℕ) :
    Measurable fun ω : Config => passageTimeIn ω H x (G ω 0 k) := by
  have hg : Measurable fun ω : Config => G ω 0 k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hG)
  have : Measurable fun p : Config × (ℤ × ℤ) => passageTimeIn p.1 H x p.2 :=
    measurable_from_prod_countable_left (fun y => measurable_passageTimeIn H x y)
  exact this.comp (measurable_id.prodMk hg)

/-- The difference of restricted passage times from sites `i, j` to the `k`-th vertex of the canonical
ray from the origin. -/
noncomputable def dlXS (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (i j : ℤ)
    (k : ℕ) : ℝ :=
  (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (G ω 0 k)).toReal -
    (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (G ω 0 k)).toReal

theorem measurable_dlXS {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (n t : ℤ × ℤ)
    (i j : ℤ) (k : ℕ) : Measurable fun ω => dlXS n t G ω i j k :=
  (measurable_passageTimeIn_ray hG _ _ k).ennreal_toReal.sub
    (measurable_passageTimeIn_ray hG _ _ k).ennreal_toReal

/-- The configurations having a restricted Busemann function along their canonical ray. -/
def dlBusC (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Set Config :=
  {ω | (∀ i, ∀ᶠ k in atTop,
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (G ω 0 k) ≠ ⊤) ∧
    ∀ i j, ∃ l, Tendsto (fun k => dlXS n t G ω i j k) atTop (𝓝 l)}

theorem mem_dlBusC_iff {n t : ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} :
    ω ∈ dlBusC n t G ↔ ∃ b, IsSiteBusemann ω n t (G ω 0) b := by
  constructor
  · rintro ⟨h1, h2⟩
    choose b hb using h2
    exact ⟨b, h1, hb⟩
  · rintro ⟨b, hb1, hb2⟩
    exact ⟨hb1, fun i j => ⟨b i j, hb2 i j⟩⟩

theorem measurableSet_dlBusC {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (n t : ℤ × ℤ) :
    MeasurableSet (dlBusC n t G) := by
  have e1 : ∀ i, MeasurableSet {ω : Config | ∀ᶠ k in atTop,
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (G ω 0 k) ≠ ⊤} := by
    intro i
    have : {ω : Config | ∀ᶠ k in atTop,
        passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (G ω 0 k) ≠ ⊤} =
        ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
          {ω : Config | passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (G ω 0 k) ≠ ⊤} := by
      ext ω; simp [eventually_atTop]
    rw [this]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact (measurable_passageTimeIn_ray hG _ _ k) (measurableSet_singleton ⊤).compl
  have e2 : ∀ i j, MeasurableSet {ω : Config | ∃ l, Tendsto (fun k => dlXS n t G ω i j k) atTop (𝓝 l)} :=
    fun i j => StronglyMeasurable.measurableSet_exists_tendsto
      (fun k => (measurable_dlXS hG n t i j k).stronglyMeasurable)
  have : dlBusC n t G = (⋂ i, {ω : Config | ∀ᶠ k in atTop,
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (G ω 0 k) ≠ ⊤}) ∩
      ⋂ i, ⋂ j, {ω : Config | ∃ l, Tendsto (fun k => dlXS n t G ω i j k) atTop (𝓝 l)} := by
    ext ω; simp [dlBusC]
  rw [this]
  exact (MeasurableSet.iInter e1).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter (e2 i))

/-- Both copies of the joining have a restricted Busemann function along their canonical rays. -/
def dlBusSet (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Set (Config × Config) :=
  {q | q.1 ∈ dlBusC n t G ∧ q.2 ∈ dlBusC n t G}

theorem measurableSet_dlBusSet {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (n t : ℤ × ℤ) :
    MeasurableSet (dlBusSet n t G) :=
  ((measurableSet_dlBusC hG n t).preimage measurable_fst).inter
    ((measurableSet_dlBusC hG n t).preimage measurable_snd)

/-- The truncated increment `min 1 |B(0,1) - B'(0,1)|` of the two restricted Busemann functions, `0` when
they do not exist. -/
noncomputable def dlStep (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (q : Config × Config) : ℝ :=
  (dlBusSet n t G).indicator (fun q => min 1 |limUnder atTop (fun k => dlXS n t G q.1 0 1 k) -
    limUnder atTop (fun k => dlXS n t G q.2 0 1 k)|) q

theorem dlStep_nonneg (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (q : Config × Config) :
    0 ≤ dlStep n t G q := by
  unfold dlStep
  refine Set.indicator_nonneg (fun q _ => ?_) q
  exact le_min zero_le_one (abs_nonneg _)

theorem dlStep_le_one (n t : ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (q : Config × Config) :
    dlStep n t G q ≤ 1 := by
  unfold dlStep
  by_cases h : q ∈ dlBusSet n t G
  · rw [Set.indicator_of_mem h]; exact min_le_left _ _
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

theorem measurable_dlStep {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G) (n t : ℤ × ℤ) :
    Measurable (dlStep n t G) := by
  have hΓ := measurableSet_dlBusSet hG n t
  refine measurable_of_tendsto_metrizable (f := fun k q => (dlBusSet n t G).indicator
    (fun q => min 1 |dlXS n t G q.1 0 1 k - dlXS n t G q.2 0 1 k|) q) (fun k => ?_) ?_
  · refine (Measurable.indicator ?_ hΓ)
    have h1 : Measurable fun q : Config × Config => dlXS n t G q.1 0 1 k :=
      (measurable_dlXS hG n t 0 1 k).comp measurable_fst
    have h2 : Measurable fun q : Config × Config => dlXS n t G q.2 0 1 k :=
      (measurable_dlXS hG n t 0 1 k).comp measurable_snd
    exact measurable_const.min (continuous_abs.measurable.comp (h1.sub h2))
  · rw [tendsto_pi_nhds]
    intro q
    by_cases h : q ∈ dlBusSet n t G
    · simp only [dlStep, Set.indicator_of_mem h]
      have h1 := tendsto_nhds_limUnder (mem_dlBusC_iff.1 h.1 |>.elim fun b hb =>
        ⟨b 0 1, hb.2 0 1⟩ : ∃ l, Tendsto (fun k => dlXS n t G q.1 0 1 k) atTop (𝓝 l))
      have h2 := tendsto_nhds_limUnder (mem_dlBusC_iff.1 h.2 |>.elim fun b hb =>
        ⟨b 0 1, hb.2 0 1⟩ : ∃ l, Tendsto (fun k => dlXS n t G q.2 0 1 k) atTop (𝓝 l))
      exact (continuous_const.min (continuous_abs.comp (continuous_sub.comp
        (continuous_fst.prodMk continuous_snd)))).continuousAt.tendsto.comp (h1.prodMk_nhds h2)
    · simp only [dlStep, Set.indicator_of_notMem h]
      exact tendsto_const_nhds

theorem dlStep_eq {n t : ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {q : Config × Config}
    {b b' : ℤ → ℤ → ℝ} (hb : IsSiteBusemann q.1 n t (G q.1 0) b)
    (hb' : IsSiteBusemann q.2 n t (G q.2 0) b') : dlStep n t G q = min 1 |b 0 1 - b' 0 1| := by
  have h : q ∈ dlBusSet n t G := ⟨mem_dlBusC_iff.2 ⟨b, hb⟩, mem_dlBusC_iff.2 ⟨b', hb'⟩⟩
  have e1 : limUnder atTop (fun k => dlXS n t G q.1 0 1 k) = b 0 1 := (hb.2 0 1).limUnder_eq
  have e2 : limUnder atTop (fun k => dlXS n t G q.2 0 1 k) = b' 0 1 := (hb'.2 0 1).limUnder_eq
  simp only [dlStep, Set.indicator_of_mem h, e1, e2]

theorem dlStep_eq_zero_of_not {n t : ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {q : Config × Config}
    (h : q ∉ dlBusSet n t G) : dlStep n t G q = 0 := by
  simp only [dlStep, Set.indicator_of_notMem h]

/-- Covariance and coalescence of the canonical family at the configuration `ω`. -/
def dlCov (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : Prop :=
  (∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun k => G ω (x + z) k - z) ∧
    ∀ x y : ℤ × ℤ, Coalesce (G ω x) (G ω y)

theorem dl_isSiteBusemann_shift_canonical {n t : ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} (hω : dlCov G ω) {b : ℤ → ℤ → ℝ} (hb : IsSiteBusemann ω n t (G ω 0) b) (m : ℤ) :
    IsSiteBusemann (latticeShift (m • tangent n) ω) n t (G (latticeShift (m • tangent n) ω) 0)
      (fun i j => b (i + m) (j + m)) := by
  have h1 := dl_isSiteBusemann_of_coalesce hb (hω.2 0 (0 + m • tangent n))
  have h2 := dl_isSiteBusemann_shift h1 m
  rw [hω.1 0 (m • tangent n)]
  exact h2

theorem dlJointShift_neg_shift (z : ℤ × ℤ) (q : Config × Config) :
    dlJointShift (-z) (dlJointShift z q) = q := by
  simp only [dlJointShift, latticeShift_latticeShift, add_neg_cancel, latticeShift_zero]

theorem dl_mem_dlBusSet_shift {n t : ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {q : Config × Config}
    (h1 : dlCov G q.1) (h2 : dlCov G q.2) (hq : q ∈ dlBusSet n t G) (m : ℤ) :
    dlJointShift (m • tangent n) q ∈ dlBusSet n t G := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := (⟨mem_dlBusC_iff.1 hq.1, mem_dlBusC_iff.1 hq.2⟩ :
    (∃ b, IsSiteBusemann q.1 n t (G q.1 0) b) ∧ ∃ b', IsSiteBusemann q.2 n t (G q.2 0) b')
  exact ⟨mem_dlBusC_iff.2 ⟨_, dl_isSiteBusemann_shift_canonical h1 hb m⟩,
    mem_dlBusC_iff.2 ⟨_, dl_isSiteBusemann_shift_canonical h2 hb' m⟩⟩

theorem dl_not_mem_dlBusSet_shift {n t : ℤ × ℤ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {q : Config × Config} (m : ℤ) (h1 : dlCov G (dlJointShift (m • tangent n) q).1)
    (h2 : dlCov G (dlJointShift (m • tangent n) q).2) (hq : q ∉ dlBusSet n t G) :
    dlJointShift (m • tangent n) q ∉ dlBusSet n t G := by
  intro h
  have := dl_mem_dlBusSet_shift h1 h2 h (-m)
  rw [neg_smul, dlJointShift_neg_shift] at this
  exact hq this

theorem dl_busemann_bound {ω : Config} {n t : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {b : ℤ → ℤ → ℝ}
    (hb : IsSiteBusemann ω n t g b) {ρ : ℤ → ℝ} {ε C : ℝ} {j : ℤ}
    (h : ∀ᶠ k in atTop, |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
      (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) - ρ j| ≤
        ε * |(j : ℝ)| + C) : |b 0 j - ρ j| ≤ ε * |(j : ℝ)| + C :=
  le_of_tendsto (((hb.2 0 j).sub_const (ρ j)).abs) h

theorem dl_telescope {w : ℤ → ℤ → ℝ} (hw : ∀ i j k, w i k = w i j + w j k) (N : ℕ) :
    ∑ m ∈ Finset.range N, w (m : ℤ) ((m : ℤ) + 1) = w 0 (N : ℤ) := by
  induction N with
  | zero => simp [show w 0 0 = 0 by have := hw 0 0 0; linarith]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    exact (hw 0 (N : ℤ) ((N : ℤ) + 1)).symm

theorem dl_sum_bound {u v : ℤ → ℤ → ℝ} (hu : ∀ i j k, u i k = u i j + u j k)
    (hv : ∀ i j k, v i k = v i j + v j k) (hord : ∀ i j, i ≤ j → u i j ≤ v i j) {ρ : ℤ → ℝ}
    {ε C₁ C₂ : ℝ} (h1 : ∀ j : ℤ, |u 0 j - ρ j| ≤ ε * |(j : ℝ)| + C₁)
    (h2 : ∀ j : ℤ, |v 0 j - ρ j| ≤ ε * |(j : ℝ)| + C₂) (N : ℕ) :
    ∑ m ∈ Finset.range N, min 1 |u (m : ℤ) ((m : ℤ) + 1) - v (m : ℤ) ((m : ℤ) + 1)| ≤
      2 * ε * N + C₁ + C₂ := by
  have step : ∀ m : ℕ, min 1 |u (m : ℤ) ((m : ℤ) + 1) - v (m : ℤ) ((m : ℤ) + 1)| ≤
      v (m : ℤ) ((m : ℤ) + 1) - u (m : ℤ) ((m : ℤ) + 1) := by
    intro m
    have := hord (m : ℤ) ((m : ℤ) + 1) (by omega)
    refine (min_le_right _ _).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  refine (Finset.sum_le_sum fun m _ => step m).trans ?_
  rw [Finset.sum_sub_distrib, dl_telescope hv, dl_telescope hu]
  have a1 := h1 (N : ℤ)
  have a2 := h2 (N : ℤ)
  have hN : |((N : ℤ) : ℝ)| = N := by simp
  rw [hN] at a1 a2
  have b1 := (abs_le.1 a1).2
  have b2 := (abs_le.1 a2).1
  linarith [(abs_le.1 a1).1, (abs_le.1 a2).2]

theorem dl_avg_tendsto {S : ℕ → ℝ} (h0 : ∀ N, 0 ≤ S N)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, S N ≤ ε * N + C) :
    Tendsto (fun N : ℕ => S N / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := hb (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * |C| / ε)
  refine ⟨M + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hMN : (M : ℝ) < N := by exact_mod_cast (by omega : M < N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 N) hNpos.le), div_lt_iff₀ hNpos]
  have := hC N
  have h2 : 2 * |C| / ε < N := hM.trans hMN
  rw [div_lt_iff₀ hε] at h2
  have := le_abs_self C
  nlinarith

end AhlbergHoffman.A2.PartD
