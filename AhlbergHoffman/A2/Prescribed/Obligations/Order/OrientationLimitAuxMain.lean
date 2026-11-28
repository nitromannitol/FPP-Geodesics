/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceAreaReal
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterWeights
public import AhlbergHoffman.A2.Faces.Obligations.Area.SmallTimesTight
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxGeometry
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxEstimate
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxProb

/-!
# The orientation sign: the random argument

Helper for `det_nonneg_of_ae_endsCCW`. On the almost sure event on which the configuration is metric, the
three families are represented ends with Busemann functions linear to the slopes, and the ends are
counterclockwise: the sum over the faces of `[0, N]²` of the three-colour areas is nonnegative, equals
`N²` times the determinant of the slopes up to `3 (D_m + δ_N + M)(T_s + 4 N M)`, and this error divided
by `N²` is the product of a factor tending to zero almost surely and a factor bounded in `L¹`. If the
determinant were negative the product of the two factors would stay above a positive constant, which
contradicts that the integral of `min 1` of the product tends to zero.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

open AhlbergHoffman.A2.Faces

/-- The deviation of the explicit Busemann function of the `i`-th family from its slope. -/
noncomputable def orientPsi (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (ω : Config) (i : Fin 3) (x : ℤ × ℤ) : ℝ :=
  orientBusemann ω (G i ω 0) 0 x - r i (toPlane x)

/-- The small factor `3 (D_m + δ_N + M) / N`. -/
noncomputable def orientYr (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (ω : Config) (N : ℕ) : ℝ :=
  3 * (orientDm ω N + orientDev (orientPsi G r ω) N + orientM r) / N

/-- The tight factor `T_s / N + 4 M`. -/
noncomputable def orientZr (r : Fin 3 → Plane →L[ℝ] ℝ) (ω : Config) (N : ℕ) : ℝ :=
  orientTs ω N / N + 4 * orientM r

theorem orientYr_nonneg (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (ω : Config) (N : ℕ) : 0 ≤ orientYr G r ω N := by
  unfold orientYr
  exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (orientDm_nonneg ω N)
    (orientDev_nonneg _ N)) (orientM_nonneg r))) (Nat.cast_nonneg N)

theorem orientZr_nonneg (r : Fin 3 → Plane →L[ℝ] ℝ) (ω : Config) (N : ℕ) : 0 ≤ orientZr r ω N := by
  unfold orientZr
  exact add_nonneg (div_nonneg (orientTs_nonneg ω N) (Nat.cast_nonneg N))
    (mul_nonneg (by norm_num) (orientM_nonneg r))

theorem orientSteps_length (N : ℕ) : (orientSteps N).length = 4 * N := by
  simp [orientSteps, List.length_zip]

theorem orientSteps_adj {N : ℕ} {p : (ℤ × ℤ) × (ℤ × ℤ)} (hp : p ∈ orientSteps N) :
    grid.Adj p.1 p.2 :=
  (squarePerimeter_step hp).2.2.adj

/-- **The key inequality.** Almost surely, for every `N ≥ 1`, `- det ≤ Y_N Z_N`. -/
theorem orient_key_ineq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (hG : ∀ i, IsCanonicalFamily P (G i) (r i))
    (hE : ∀ᵐ ω ∂P, EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, 0 < N → -orientDet r ≤ orientYr G r ω N * orientZr r ω N := by
  have hmet := ae_isMetricConfig P hP
  have hlin : ∀ᵐ ω ∂P, ∀ i, BusemannLinearTo ω (G i ω 0) (r i) := ae_all_iff.2 fun i => (hG i).2
  have hray : ∀ᵐ ω ∂P, ∀ i, ∀ x, G i ω x ∈ rays ω x := ae_all_iff.2 fun i => (hG i).1.2.1
  have hcoal : ∀ᵐ ω ∂P, ∀ i, ∀ x y, Coalesce (G i ω x) (G i ω y) :=
    ae_all_iff.2 fun i => (hG i).1.2.2.2
  filter_upwards [hmet, hlin, hray, hcoal, hE] with ω hω hl hr hc hccw N hN
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → ℤ × ℤ → ℤ × ℤ → ℝ, ∀ i, B i = orientBusemann ω (G i ω 0) :=
    ⟨fun i => orientBusemann ω (G i ω 0), fun i => rfl⟩
  have hBus : ∀ i, IsBusemann ω (G i ω 0) (B i) := fun i => by
    rw [hB i]
    obtain ⟨B', hB', -⟩ := hl i
    exact isBusemann_orientBusemann hB'
  have hpsi : ∀ i x, orientPsi G r ω i x = B i 0 x - r i (toPlane x) := fun i x => by
    simp [orientPsi, hB i]
  have hface : ∀ z, 0 ≤ listSum ω [B 0 0, B 1 0, B 2 0] (unitFace z) := fun z =>
    (faceArea_toReal_eq_listSum ω hω (fun i => G i ω) B (fun i => ⟨hr i, hc i⟩) hBus hccw z).2.1
  have hnn : 0 ≤ listSum ω [B 0 0, B 1 0, B 2 0] (squarePerimeter (1, 0) N) := by
    rw [← sum_listSum_unitFace]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hface _
  have herr := abs_listSum_perimeter_sub_le ω (fun i => B i 0) r
    (fun i x y => abs_busemann_zero_sub_le (hBus i) x y) N (orientDev (orientPsi G r ω) N)
    (orientDm ω N)
    (fun i x hx => by
      have := le_orientDev (orientPsi G r ω) (squarePerimeter_mem_box hx) i
      rwa [hpsi] at this)
    (fun p hp => by
      have h := squarePerimeter_step hp
      exact passageTime_le_orientDm ω h.1 h.2.1 h.2.2)
  beta_reduce at herr
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (abs_le.1 herr).2
  have heq : orientYr G r ω N * orientZr r ω N =
      3 * ((orientDm ω N + orientDev (orientPsi G r ω) N + orientM r) *
        (orientTs ω N + 4 * N * orientM r)) / (N : ℝ) ^ 2 := by
    unfold orientYr orientZr
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  nlinarith

/-- **The small factor tends to zero almost surely.** -/
theorem orient_tendsto_Y (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (hG : ∀ i, IsCanonicalFamily P (G i) (r i)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => orientYr G r ω N) atTop (𝓝 0) := by
  have hlin : ∀ᵐ ω ∂P, ∀ i, BusemannLinearTo ω (G i ω 0) (r i) := ae_all_iff.2 fun i => (hG i).2
  filter_upwards [hlin, (perimeter_passageTimes P hP).2] with ω hl hs
  have hdev : Tendsto (fun N : ℕ => orientDev (orientPsi G r ω) N / N) atTop (𝓝 0) := by
    refine tendsto_orientDev_div _ fun i => ?_
    obtain ⟨B', hB', hlim⟩ := hl i
    have : ∀ y, orientPsi G r ω i y = B' 0 y - r i (toPlane y) := fun y => by
      simp [orientPsi, orientBusemann_eq hB']
    simp only [this]
    exact hlim
  have hdm : Tendsto (fun N : ℕ => orientDm ω N / N) atTop (𝓝 0) :=
    tendsto_orientDm_div ω fun ε hε => hs 1 ε hε
  have hM : Tendsto (fun N : ℕ => orientM r / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := ((hdm.add hdev).add hM).const_mul 3
  rw [show (3 : ℝ) * (0 + 0 + 0) = 0 by norm_num] at h3
  refine h3.congr fun N => ?_
  unfold orientYr
  ring

theorem aemeasurable_orientYr (P : Measure Config) [IsProbabilityMeasure P]
    (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (hG : ∀ i, IsCanonicalFamily P (G i) (r i)) (N : ℕ) :
    AEMeasurable (fun ω => orientYr G r ω N) P := by
  have hlin : ∀ i, ∀ᵐ ω ∂P, ∃ B, IsBusemann ω (G i ω 0) B := fun i =>
    (hG i).2.mono fun ω ⟨B, hB, _⟩ => ⟨B, hB⟩
  have hdev : AEMeasurable (fun ω => orientDev (orientPsi G r ω) N) P := by
    unfold orientDev
    refine aemeasurable_sup' (orientBox_nonempty N) fun x _ => ?_
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    exact continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_orientBusemann P (hG i).1.1 (hlin i) 0 x).sub_const _)
  unfold orientYr
  exact ((((measurable_orientDm N).aemeasurable.add hdev).add_const _).const_mul 3).div_const _

theorem aemeasurable_orientZr (P : Measure Config) [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C)
    (r : Fin 3 → Plane →L[ℝ] ℝ) (N : ℕ) : AEMeasurable (fun ω => orientZr r ω N) P := by
  have hTs : Integrable (fun ω => orientTs ω N) P :=
    (integrable_sum_passageTime P hC (orientSteps N) fun p hp => orientSteps_adj hp).1
  unfold orientZr
  exact (hTs.aemeasurable.div_const _).add_const _

theorem lintegral_orientZr_le (P : Measure Config) [IsProbabilityMeasure P] {C : ℝ}
    (hC : ∀ x y : ℤ × ℤ, grid.Adj x y →
      Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C)
    (r : Fin 3 → Plane →L[ℝ] ℝ) {N : ℕ} (hN : 0 < N) :
    ∫⁻ ω, ENNReal.ofReal (orientZr r ω N) ∂P ≤ ENNReal.ofReal (4 * max C 0 + 4 * orientM r) := by
  obtain ⟨hTs0, hTsC⟩ :=
    integrable_sum_passageTime P hC (orientSteps N) fun p hp => orientSteps_adj hp
  have hTs : Integrable (fun ω => orientTs ω N) P := hTs0
  have hfi : Integrable (fun ω => orientZr r ω N) P := by
    unfold orientZr
    exact (hTs.div_const _).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (orientZr_nonneg r · N))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∫ ω, orientZr r ω N ∂P = (∫ ω, orientTs ω N ∂P) / N + 4 * orientM r := by
    unfold orientZr
    rw [integral_add (hTs.div_const _) (integrable_const _), integral_div]
    simp
  rw [h1]
  have h2 : ∫ ω, orientTs ω N ∂P ≤ 4 * N * max C 0 := by
    have : ∫ ω, orientTs ω N ∂P ≤ (orientSteps N).length * C := hTsC
    rw [orientSteps_length] at this
    push_cast at this
    have h3 : (4 * (N : ℝ)) * C ≤ (4 * (N : ℝ)) * max C 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    linarith
  have h4 : (∫ ω, orientTs ω N ∂P) / N ≤ 4 * max C 0 := by
    rw [div_le_iff₀ hN']
    linarith
  linarith

/-- **The determinant of the slopes is nonnegative** (the random argument, with the determinant
written as `orientDet`). -/
theorem orientDet_nonneg_of_ae_endsCCW (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (hG : ∀ i, IsCanonicalFamily P (G i) (r i))
    (hE : ∀ᵐ ω ∂P, EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)) : 0 ≤ orientDet r := by
  by_contra hD
  replace hD := not_le.1 hD
  obtain ⟨C, hC⟩ := (perimeter_passageTimes P hP).1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (orientYr G r ω (n + 1))) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_orientYr P G r hG (n + 1))
  have hZ : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (orientZr r ω (n + 1))) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_orientZr P hC r (n + 1))
  have hY0 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.ofReal (orientYr G r ω (n + 1))) atTop (𝓝 0) := by
    filter_upwards [orient_tendsto_Y P hP G r hG] with ω h
    have := ENNReal.tendsto_ofReal ((tendsto_add_atTop_iff_nat 1).2 h)
    simpa using this
  have hZC : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (orientZr r ω (n + 1)) ∂P ≤
      ENNReal.ofReal (4 * max C 0 + 4 * orientM r) := fun n =>
    lintegral_orientZr_le P hC r (Nat.succ_pos n)
  have hlim := tendsto_lintegral_min_one_of_ae_tendsto_zero P
    (fun n ω => ENNReal.ofReal (orientYr G r ω (n + 1)))
    (fun n ω => ENNReal.ofReal (orientZr r ω (n + 1))) hY hZ hY0 _ ENNReal.ofReal_ne_top hZC
  have hkey := orient_key_ineq P hP G r hG hE
  have hlow : ∀ n : ℕ, ENNReal.ofReal (min 1 (-orientDet r)) ≤
      ∫⁻ ω, min 1 (ENNReal.ofReal (orientYr G r ω (n + 1)) *
        ENNReal.ofReal (orientZr r ω (n + 1))) ∂P := by
    intro n
    calc ENNReal.ofReal (min 1 (-orientDet r))
        = ∫⁻ _ω, ENNReal.ofReal (min 1 (-orientDet r)) ∂P := by simp
      _ ≤ _ := by
        refine lintegral_mono_ae (hkey.mono fun ω hω => ?_)
        have h1 := hω (n + 1) (Nat.succ_pos n)
        rw [← ENNReal.ofReal_mul (orientYr_nonneg G r ω (n + 1))]
        refine le_min ?_ ?_
        · exact ENNReal.ofReal_le_one.2 (min_le_left _ _)
        · exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans h1)
  have h0 := ge_of_tendsto hlim (Eventually.of_forall hlow)
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  exact absurd h0 (not_le.2 (lt_min one_pos (neg_pos.2 hD)))

end AhlbergHoffman.A2.Prescribed
