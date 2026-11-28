/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.BusemannMeasure
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# Equality of the restricted Busemann functions on the joining

The restricted Busemann increments of the two copies are ordered and sublinear in sum; the
truncated increment at sites `0, 1` is a stationary function whose Birkhoff sums are `o(N)`, hence it
vanishes almost surely. The ordering and the restricted drift enter as hypotheses of the `_of` statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem dlJointShift_zero (q : Config × Config) : dlJointShift 0 q = q := by
  simp [dlJointShift, latticeShift_zero]

/-- The conclusion of the restricted drift estimate for the ray `g` in the environment `ω`. -/
def dlDriftBound (n t : ℤ × ℤ) (r : Plane →L[ℝ] ℝ) (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
    |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
        (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
      r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C

/-- Pointwise: the Birkhoff sums of the truncated increments are `o(N)`. -/
theorem dl_avg_step_tendsto {n t : ℤ × ℤ} {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {q : Config × Config}
    (h : ∀ m : ℤ, (dlCov G (dlJointShift (m • tangent n) q).1 ∧
        dlDriftBound n t r (dlJointShift (m • tangent n) q).1
          (G (dlJointShift (m • tangent n) q).1 0)) ∧
      (dlCov G (dlJointShift (m • tangent n) q).2 ∧
        dlDriftBound n t r (dlJointShift (m • tangent n) q).2
          (G (dlJointShift (m • tangent n) q).2 0)) ∧
      ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann (dlJointShift (m • tangent n) q).1 n t
          (G (dlJointShift (m • tangent n) q).1 0) b →
        IsSiteBusemann (dlJointShift (m • tangent n) q).2 n t
          (G (dlJointShift (m • tangent n) q).2 0) b' →
        (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j)) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
      dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q)) / N) atTop (𝓝 0) := by
  have h0 := h 0
  simp only [zero_smul, dlJointShift_zero] at h0
  obtain ⟨⟨hc1, hd1⟩, ⟨hc2, hd2⟩, hord⟩ := h0
  by_cases hΓ : q ∈ dlBusSet n t G
  · obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := (⟨mem_dlBusC_iff.1 hΓ.1, mem_dlBusC_iff.1 hΓ.2⟩ :
      (∃ b, IsSiteBusemann q.1 n t (G q.1 0) b) ∧ ∃ b', IsSiteBusemann q.2 n t (G q.2 0) b')
    have hstep : ∀ m : ℤ, dlStep n t G (dlJointShift (m • tangent n) q) =
        min 1 |b m (m + 1) - b' m (m + 1)| := by
      intro m
      rw [dlStep_eq (q := dlJointShift (m • tangent n) q)
        (dl_isSiteBusemann_shift_canonical hc1 hb m)
        (dl_isSiteBusemann_shift_canonical hc2 hb' m)]
      simp only [zero_add, add_comm (1 : ℤ) m]
    have hadd := dl_busemann_add hb
    have hadd' := dl_busemann_add hb'
    have hsum : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, ∑ i ∈ Finset.range N,
        dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q) ≤ ε * N + C := by
      intro ε hε
      obtain ⟨C₁, hC₁⟩ := hd1 (ε / 2) (by positivity)
      obtain ⟨C₂, hC₂⟩ := hd2 (ε / 2) (by positivity)
      refine ⟨C₁ + C₂, fun N => ?_⟩
      simp only [hstep]
      have e1 := fun j => dl_busemann_bound (ρ := fun j => r (toPlane (j • tangent n))) hb (hC₁ j)
      have e2 := fun j => dl_busemann_bound (ρ := fun j => r (toPlane (j • tangent n))) hb' (hC₂ j)
      rcases hord b b' hb hb' with ho | ho
      · have := dl_sum_bound hadd hadd' ho e1 e2 N
        linarith
      · have := dl_sum_bound hadd' hadd ho e2 e1 N
        simp only [abs_sub_comm (b' _ _) (b _ _)] at this
        linarith
    exact dl_avg_tendsto (fun N => Finset.sum_nonneg fun i _ => dlStep_nonneg _ _ _ _) hsum
  · have hz : ∀ i : ℕ, dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q) = 0 := fun i =>
      dlStep_eq_zero_of_not (dl_not_mem_dlBusSet_shift (i : ℤ) (h i).1.1 (h i).2.1.1 hΓ)
    simp only [hz, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds

theorem dl_eq_of_step_zero {n t : ℤ × ℤ} {ω ω' : Config} {g g' : ℕ → ℤ × ℤ} {b b' : ℤ → ℤ → ℝ}
    (hb : IsSiteBusemann ω n t g b) (hb' : IsSiteBusemann ω' n t g' b')
    (h : ∀ m : ℤ, b m (m + 1) = b' m (m + 1)) : b = b' := by
  have hadd := dl_busemann_add hb
  have hadd' := dl_busemann_add hb'
  have key : ∀ j : ℤ, b 0 j = b' 0 j := by
    intro j
    induction j using Int.induction_on with
    | zero => rw [dl_busemann_self hb, dl_busemann_self hb']
    | succ i ih => rw [hadd 0 i (i + 1), hadd' 0 i (i + 1), ih, h]
    | pred i ih =>
      have e1 := hadd 0 (-(i : ℤ) - 1) (-(i : ℤ))
      have e2 := hadd' 0 (-(i : ℤ) - 1) (-(i : ℤ))
      have e3 := h (-(i : ℤ) - 1)
      simp only [sub_add_cancel] at e3
      linarith
  funext i j
  have e1 := hadd 0 i j
  have e2 := hadd' 0 i j
  rw [key i, key j] at e1
  linarith

theorem ae_restricted_busemann_eq_on_joining_of (P : Measure Config) [IsProbabilityMeasure P]
    {r : Plane →L[ℝ] ℝ} {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsCanonicalFamily P G r) {n : ℤ × ℤ}
    (t : ℤ × ℤ) {κ : Kernel Config Config} (hκ : IsRedrawKernel P n t κ)
    (hD56 : ∀ᵐ q ∂(P.compProd κ), ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
      IsSiteBusemann q.2 n t (G q.2 0) b' →
      (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j))
    (hD51 : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, IsRay ω g → BusemannLinearTo ω g r → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ j : ℤ, ∀ᶠ k in atTop,
        |((passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t 0) (g k)).toReal -
            (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g k)).toReal) -
          r (toPlane (j • tangent n))| ≤ ε * |(j : ℝ)| + C) :
    ∀ᵐ q ∂(P.compProd κ), ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
      IsSiteBusemann q.2 n t (G q.2 0) b' → b = b' := by
  have hκm : IsMarkovKernel κ := hκ.1
  set μ' := P.compProd κ with hμ'
  have hGm : Measurable G := hG.1.1
  have hfst : μ'.map Prod.fst = P := dl_fst_compProd_map P κ
  have hsnd : μ'.map Prod.snd = P := hκ.2.2.2.1
  have hΦ : ∀ m : ℤ, MeasurePreserving (dlJointShift (m • tangent n)) μ' μ' := fun m =>
    ⟨measurable_dlJointShift _, hκ.2.2.2.2.2 m⟩
  have hGdP : ∀ᵐ ω ∂P, dlCov G ω ∧ dlDriftBound n t r ω (G ω 0) := by
    filter_upwards [hG.1.2.2.1, hG.1.2.2.2, hG.1.2.1, hG.2, hD51] with ω h1 h2 h3 h4 h5
    exact ⟨⟨h1, h2⟩, h5 (G ω 0) (h3 0).2 h4⟩
  let Good : Config × Config → Prop := fun q =>
    (dlCov G q.1 ∧ dlDriftBound n t r q.1 (G q.1 0)) ∧ (dlCov G q.2 ∧ dlDriftBound n t r q.2 (G q.2 0)) ∧
      ∀ b b' : ℤ → ℤ → ℝ, IsSiteBusemann q.1 n t (G q.1 0) b →
        IsSiteBusemann q.2 n t (G q.2 0) b' →
        (∀ i j : ℤ, i ≤ j → b i j ≤ b' i j) ∨ (∀ i j : ℤ, i ≤ j → b' i j ≤ b i j)
  have hGood : ∀ᵐ q ∂μ', Good q := by
    have h1 : ∀ᵐ q ∂μ', dlCov G q.1 ∧ dlDriftBound n t r q.1 (G q.1 0) :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact hGdP)
    have h2 : ∀ᵐ q ∂μ', dlCov G q.2 ∧ dlDriftBound n t r q.2 (G q.2 0) :=
      ae_of_ae_map measurable_snd.aemeasurable (by rw [hsnd]; exact hGdP)
    filter_upwards [h1, h2, hD56] with q a b c using ⟨a, b, c⟩
  have hAll : ∀ᵐ q ∂μ', ∀ m : ℤ, Good (dlJointShift (m • tangent n) q) :=
    ae_all_iff.2 fun m => (hΦ m).quasiMeasurePreserving.ae hGood
  -- the Birkhoff averages tend to zero
  have hlim : ∀ᵐ q ∂μ', Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
      dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q)) / N) atTop (𝓝 0) := by
    filter_upwards [hAll] with q hq
    exact dl_avg_step_tendsto hq
  -- stationarity
  have hmeas : Measurable (dlStep n t G) := measurable_dlStep hGm n t
  have hint : ∀ m : ℤ, Integrable (fun q => dlStep n t G (dlJointShift (m • tangent n) q)) μ' := by
    intro m
    refine Integrable.of_bound (C := 1) (hmeas.comp (measurable_dlJointShift _)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (dlStep_nonneg _ _ _ _)]
    exact dlStep_le_one _ _ _ _
  have hstat : ∀ m : ℤ, ∫ q, dlStep n t G (dlJointShift (m • tangent n) q) ∂μ' =
      ∫ q, dlStep n t G q ∂μ' := by
    intro m
    have := integral_map (μ := μ') (φ := dlJointShift (m • tangent n))
      (measurable_dlJointShift _).aemeasurable (f := dlStep n t G) hmeas.aestronglyMeasurable
    rw [(hΦ m).map_eq] at this
    exact this.symm
  have hI0 : ∫ q, dlStep n t G q ∂μ' = 0 := by
    have hA : ∀ N : ℕ, ∫ q, (∑ i ∈ Finset.range N,
        dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q)) / N ∂μ' =
        if N = 0 then 0 else ∫ q, dlStep n t G q ∂μ' := by
      intro N
      rw [integral_div, integral_finsetSum (Finset.range N)
        (f := fun (i : ℕ) q => dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q))
        (fun i _ => hint (i : ℤ))]
      simp only [hstat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases hN : N = 0
      · simp [hN]
      · simp only [hN, ite_false]; field_simp
    have hT : Tendsto (fun N : ℕ => ∫ q, (∑ i ∈ Finset.range N,
        dlStep n t G (dlJointShift ((i : ℤ) • tangent n) q)) / N ∂μ') atTop (𝓝 (∫ _ : Config × Config, (0 : ℝ) ∂μ')) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
        (integrable_const 1) (fun N => ?_) hlim
      · exact ((Finset.measurable_sum _ fun i _ => hmeas.comp (measurable_dlJointShift _)).div_const _).aestronglyMeasurable
      · refine Eventually.of_forall fun q => ?_
        rw [Real.norm_eq_abs]
        by_cases hN : N = 0
        · simp [hN]
        · have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
          rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => dlStep_nonneg _ _ _ _) hNpos.le),
            div_le_one hNpos]
          calc _ ≤ ∑ i ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ => dlStep_le_one _ _ _ _
            _ = N := by simp
    simp only [integral_zero] at hT
    have hT' : Tendsto (fun _ : ℕ => ∫ q, dlStep n t G q ∂μ') atTop (𝓝 0) := by
      refine hT.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hA N]; simp [show N ≠ 0 by omega]
    exact tendsto_nhds_unique tendsto_const_nhds hT'
  have hF0 : ∀ᵐ q ∂μ', dlStep n t G q = 0 := by
    have hi : Integrable (dlStep n t G) μ' := by
      simpa only [zero_smul, dlJointShift_zero] using hint 0
    have := (integral_eq_zero_iff_of_nonneg (fun q => dlStep_nonneg n t G q) hi).1 hI0
    exact this
  have hF0all : ∀ᵐ q ∂μ', ∀ m : ℤ, dlStep n t G (dlJointShift (m • tangent n) q) = 0 :=
    ae_all_iff.2 fun m => (hΦ m).quasiMeasurePreserving.ae hF0
  filter_upwards [hAll, hF0all] with q hq hz b b' hb hb'
  have hq0 := hq 0
  simp only [zero_smul, dlJointShift_zero] at hq0
  refine dl_eq_of_step_zero hb hb' fun m => ?_
  have h1 := hz m
  rw [dlStep_eq (q := dlJointShift (m • tangent n) q)
    (dl_isSiteBusemann_shift_canonical hq0.1.1 hb m)
    (dl_isSiteBusemann_shift_canonical hq0.2.1.1 hb' m)] at h1
  simp only [zero_add, add_comm (1 : ℤ) m] at h1
  rcases min_eq_iff.1 h1 with ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd h one_ne_zero
  · have := abs_eq_zero.1 h
    linarith

end AhlbergHoffman.A2.PartD
