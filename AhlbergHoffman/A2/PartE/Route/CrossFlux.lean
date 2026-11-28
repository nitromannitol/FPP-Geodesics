/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossGood
public import AhlbergHoffman.A2.PartE.Infra.GapSign
public import AhlbergHoffman.A2.PartB.CornerFlux.Assembly.Means
public import AhlbergHoffman.A2.PartB.CornerFlux.Current
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.Defs
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked
public import AhlbergHoffman.A2.PartB.CornerAux
public import AhlbergHoffman.A2.PartA.Obligations.Families

/-!
# The flux identity of the crossing system

The mean displacement `∫ z_1 dM = |b - a| u_J` of the crossing orbit per step.

* `crossFlux_integral_displacement`: the mean of the cell displacement over the cell current is
  `rotSlope (b - a)` (the last clause of `PartB.CornerFlux.exists_finite_invariantCurrent`, for the
  current itself rather than for an existentially chosen measure);
* `crossFlux_toPlane_zPos_one`: `z_1 = -(displacement of the predecessor)`;
* `crossFlux_integral_zPos_one`: the mean of `z_1` over a finite measure invariant under the translated
  predecessor is `-` the mean displacement;
* `crossFlux_neg_rotSlope_eq_norm_smul`: `-Rot (b - a) = |b - a| u_J` (convex geometry of the
  gap, `gap_sign`);
* `crossFlux_currentMeasure_compl_crossSet`: the reference states `Σ_cross` carry the whole cell current
  (`currentMeasure (Σ_cross)ᶜ = 0`), from `crossGood_ae_levelMeasure` (almost every time is good);
* `integral_zPos_crossMeasure_route`: the flux identity itself.

Invariance of `Σ_cross` modulo the current would not suffice for the flux identity: the flux through a
subset of times is not the total flux, so the full measure of `Σ_cross` is what is used.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour CrossingState Cur
open AhlbergHoffman.A2.PartB

/-! ### The cell current -/

section Current

variable {P : Measure Config} [IsProbabilityMeasure P] {Ga Gb : Config → Vertex → Ray}
  {L : Config → ℝ} {B : Config → ℝ → Cocycle} {τ : Config → ℕ → ℝ} {σ : Config → ℕ → Ray}
  {Ba Bb : Config → Cocycle}

/-- The cell current is a finite measure. -/
theorem crossFlux_isFiniteMeasure_current (hP : AssumptionA2 P)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) :
    IsFiniteMeasure (currentMeasure P L B) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hfin : ∀ i, levelMeasure P L (OutSet L B i) < ⊤ :=
    levelMeasure_outSet_lt_top P hP hfam hpath
  exact ⟨by
    rw [currentMeasure_apply P hd hL MeasurableSet.univ]
    exact ENNReal.sum_lt_top.2 fun i _ =>
      lt_of_le_of_lt (measure_mono (pull_subset i _)) (hfin i)⟩

/-- The mean displacement of the cell current is the flux vector `rotSlope (b - a)`. -/
theorem crossFlux_integral_displacement {a b : Plane →L[ℝ] ℝ} (hP : AssumptionA2 P)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L))
    (hmeans : ∀ z, ∫ ω, Bb ω 0 z - Ba ω 0 z ∂P = (b - a) (toPlane z)) :
    ∫ ξ, crossingDisplacement L B ξ ∂currentMeasure P L B = rotSlope (b - a) := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hfin : ∀ i, levelMeasure P L (OutSet L B i) < ⊤ :=
    levelMeasure_outSet_lt_top P hP hfam hpath
  rw [integral_displacement_eq P hd hL hfin, Fin.sum_univ_four]
  have h0 := toReal_outSet_sub_inSet P hP hfam hpath hmeans 0
  have h1 := toReal_outSet_sub_inSet P hP hfam hpath hmeans 1
  have e0 := levelMeasure_outSet_add_two P hP hfam hpath hshift 0
  have e1 := levelMeasure_outSet_add_two P hP hfam hpath hshift 1
  have c0 : (0 : Fin 4) + 2 = 2 := by decide
  have c1 : (1 : Fin 4) + 2 = 3 := by decide
  have c10 : (0 : Fin 4) + 1 = 1 := by decide
  have c11 : (1 : Fin 4) + 1 = 2 := by decide
  rw [c0] at e0
  rw [c1] at e1
  rw [c10, toPlane_corner_one, toPlane_corner_zero, map_zero] at h0
  rw [c11, toPlane_corner_two, toPlane_corner_one] at h1
  rw [← e0] at h0
  rw [← e1] at h1
  have hl : (b - a) !₂[(1 : ℝ), 1] = (b - a) !₂[(1 : ℝ), 0] + (b - a) !₂[(0 : ℝ), 1] := by
    rw [← map_add]; congr 1; ext j; fin_cases j <;> simp
  rw [toPlane_step_zero, toPlane_step_one, toPlane_step_two, toPlane_step_three]
  simp only [sub_apply] at h0 h1 hl
  ext j
  fin_cases j <;> simp [rotSlope] <;> linarith

/-- The translated profile law at the four neighbour cells holds almost everywhere for the cell current. -/
theorem crossFlux_ae_goodAt_current (hP : AssumptionA2 P)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω)) :
    ∀ᵐ ξ ∂currentMeasure P L B, GoodAt ξ := by
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hproj : Measurable (fun ξ : CrossingState L B => (ξ.ω, ξ.t, ξ.s)) :=
    (CrossingState.coord_measurable (L := L) (B := B)).fst.prodMk
      ((CrossingState.coord_measurable (L := L) (B := B)).snd.fst.prodMk
        (CrossingState.coord_measurable (L := L) (B := B)).snd.snd.fst)
  have h1 : ∀ᵐ p ∂levelMeasure P L, ∀ z : Vertex, TransAt L B z p.1 p.2.1 :=
    ae_all_iff.2 fun z => ae_levelMeasure_transAt P hP hfam hpath z
  filter_upwards [ae_of_ae_map hproj.aemeasurable ((currentMeasure_map_ac P hd hL).ae_le h1)]
    with ξ h z _ using h z

/-- Almost every state of the cell current is a reference state. -/
theorem crossFlux_ae_q_current (hP : AssumptionA2 P)
    (hfam : MeasurablePathFamily P L B τ σ Ba Bb)
    (hpath : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (L ω) (B ω) (τ ω) (σ ω) (Ba ω) (Bb ω))
    (hshift : ∀ z, MeasurePreserving (markedShift L B z) (levelMeasure P L) (levelMeasure P L)) :
    ∀ᵐ ξ ∂currentMeasure P L B, ξ.q = 0 := by
  filter_upwards [mem_ae_iff.2 (currentMeasure_orbitSet_compl P hP hfam hpath hshift)] with ξ h
  exact (h 0).1.1

/-- The reference states `Σ_cross` carry the whole cell current. -/
theorem crossFlux_currentMeasure_compl_crossSet {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hP : AssumptionA2 P) (hD : IsVarParam P Ga Gb D)
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    currentMeasure P D.L D.b (crossSet D Ω)ᶜ = 0 := by
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have hproj : Measurable (fun ξ : CrossState D => (ξ.ω, ξ.t, ξ.s)) :=
    (CrossingState.coord_measurable (L := D.L) (B := D.b)).fst.prodMk
      ((CrossingState.coord_measurable (L := D.L) (B := D.b)).snd.fst.prodMk
        (CrossingState.coord_measurable (L := D.L) (B := D.b)).snd.snd.fst)
  have hq := crossFlux_ae_q_current hP hfam hpath hshift
  have hω : ∀ᵐ ξ ∂currentMeasure P D.L D.b, ξ.ω ∈ Ω :=
    ae_of_ae_map (measurable_crossingEnvironment (L := D.L) (B := D.b)).aemeasurable
      ((currentMeasure_env_ac P hd hL).ae_le (mem_ae_iff.2 hΩ.full))
  have hg := ae_of_ae_map hproj.aemeasurable
    ((currentMeasure_map_ac P hd hL).ae_le (crossGood_ae_levelMeasure hD hΩ))
  rw [← mem_ae_iff]
  filter_upwards [hq, hω, hg] with ξ h1 h2 h3
  exact ⟨h1, h2, h3 h2⟩

end Current

/-! ### The displacement `z_1` -/

section Displacement

variable {D : VarData}

/-- `z_1 = -(the displacement of the predecessor)`. -/
theorem crossFlux_toPlane_zPos_one (ξ : CrossState D) :
    toPlane (zPos D ξ 1) = -crossingDisplacement D.L D.b (crossingPredecessor D.L D.b ξ) := by
  have h := toPlane_predecessor_q ξ
  rw [zPos, crossAt_one, R418.toPlane_sub, h]
  abel

/-- The displacement of the translated predecessor is that of the predecessor. -/
theorem crossFlux_displacement_translatedPredecessor (ξ : CrossState D)
    (h : TransAt D.L D.b (crossingPredecessor D.L D.b ξ).q ξ.ω ξ.t) :
    crossingDisplacement D.L D.b (translatedPredecessor D.L D.b ξ) =
      crossingDisplacement D.L D.b (crossingPredecessor D.L D.b ξ) := by
  rw [translatedPredecessor_of h]
  rfl

theorem crossFlux_measurable_zPos_one
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2)) :
    Measurable (fun ξ : CrossState D => toPlane (zPos D ξ 1)) := by
  have hB : ∀ x, Measurable (fun p : Config × ℝ => Profile D.b p.1 p.2 x) := fun x => hd 0 x
  simp_rw [crossFlux_toPlane_zPos_one]
  exact ((measurable_crossingDisplacement.comp (measurable_crossingPredecessor hB)).neg)

theorem crossFlux_norm_zPos_one_le (ξ : CrossState D) : ‖toPlane (zPos D ξ 1)‖ ≤ 1 := by
  rw [crossFlux_toPlane_zPos_one, norm_neg]
  have := crossingDisplacement_mem (crossingPredecessor D.L D.b ξ)
  simp only [mem_insert_iff, mem_singleton_iff] at this
  rcases this with h | h | h | h <;> rw [h] <;>
    simp [toPlane, EuclideanSpace.norm_eq]

/-- The flux of the cell displacement through a finite measure invariant under the translated
predecessor: `∫ z_1 dM = -∫ d dM`. -/
theorem crossFlux_integral_zPos_one
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2))
    {M : Measure (CrossState D)} [IsFiniteMeasure M]
    (hR : MeasurePreserving (translatedPredecessor D.L D.b) M M)
    (hq : ∀ᵐ ξ ∂M, ξ.q = 0) (hG : ∀ᵐ ξ ∂M, GoodAt ξ) :
    Integrable (fun ξ : CrossState D => toPlane (zPos D ξ 1)) M ∧
      ∫ ξ, toPlane (zPos D ξ 1) ∂M = -∫ ξ, crossingDisplacement D.L D.b ξ ∂M := by
  refine ⟨Integrable.of_bound (crossFlux_measurable_zPos_one hd).aestronglyMeasurable 1
    (Filter.Eventually.of_forall crossFlux_norm_zPos_one_le), ?_⟩
  have hae : ∀ᵐ ξ ∂M, toPlane (zPos D ξ 1) =
      -crossingDisplacement D.L D.b (translatedPredecessor D.L D.b ξ) := by
    filter_upwards [hq, hG] with ξ h1 h2
    rw [crossFlux_toPlane_zPos_one, crossFlux_displacement_translatedPredecessor ξ
      (h2 _ (toPlane_predecessor_q_mem h1))]
  rw [integral_congr_ae hae, integral_neg]
  congr 1
  have := integral_map (μ := M) hR.measurable.aemeasurable
    (f := crossingDisplacement D.L D.b) measurable_crossingDisplacement.aestronglyMeasurable
  rw [hR.map_eq] at this
  exact this.symm

end Displacement

/-! ### The slope arc of a gap -/

theorem crossFlux_grad_apply (ℓ : Plane →L[ℝ] ℝ) (x : Plane) :
    ℓ x = x 0 * Convex.grad ℓ 0 + x 1 * Convex.grad ℓ 1 := by
  rw [← Convex.inner_grad ℓ x, Convex.inner_eq]
  ring

theorem crossFlux_rotSlope_eq_planeRot_grad (ℓ : Plane →L[ℝ] ℝ) :
    rotSlope ℓ = planeRot (Convex.grad ℓ) := by
  have h0 : Convex.grad ℓ 0 = ℓ !₂[(1 : ℝ), 0] := by
    rw [crossFlux_grad_apply ℓ !₂[(1 : ℝ), 0]]; simp
  have h1 : Convex.grad ℓ 1 = ℓ !₂[(0 : ℝ), 1] := by
    rw [crossFlux_grad_apply ℓ !₂[(0 : ℝ), 1]]; simp
  ext i
  fin_cases i
  · simp [rotSlope, planeRot, h1]
  · simp [rotSlope, planeRot, h0]

/-- The flux of the slope arc of a gap: `-Rot (b - a) = |b - a| u_J`. -/
theorem crossFlux_neg_rotSlope_eq_norm_smul {μ : PlaneNorm} {a b : Plane →L[ℝ] ℝ}
    (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hne : a ≠ b) {u : Plane}
    (hu : IsGapDirection μ a b u) : -rotSlope (b - a) = ‖b - a‖ • u := by
  obtain ⟨p, hpμ, hint, rfl⟩ := hu
  have hpos := gap_sign μ ha hb hne hpμ hint
  obtain ⟨hap, hbp⟩ := PartB.endpoints_eq_one_of_arc_eval μ ha hb hne p hint
  have hℓp : (b - a) p = 0 := by rw [sub_apply, hap, hbp]; ring
  have hnorm : ‖b - a‖ = ‖Convex.grad (b - a)‖ := by
    have hg : Convex.grad (b - a) = (InnerProductSpace.toDual ℝ Plane).symm (b - a) := by
      apply ext_inner_right ℝ
      intro x
      rw [Convex.inner_grad, InnerProductSpace.toDual_symm_apply]
    rw [hg]
    exact ((InnerProductSpace.toDual ℝ Plane).symm.norm_map (b - a)).symm
  rw [crossFlux_rotSlope_eq_planeRot_grad, hnorm]
  have e1 := crossFlux_grad_apply (b - a) p
  have e2 : (b - a) (planeRot p) =
      -(p 1) * Convex.grad (b - a) 0 + p 0 * Convex.grad (b - a) 1 := by
    rw [crossFlux_grad_apply (b - a) (planeRot p)]; simp [planeRot]
  generalize Convex.grad (b - a) = w at *
  generalize (b - a) (planeRot p) = c at *
  rw [hℓp] at e1
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hpμ
  have hN : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rw [← Convex.norm_sq_eq]; positivity
  have hw0 : (p 0 ^ 2 + p 1 ^ 2) * w 0 = -(p 1) * c := by
    linear_combination (-(p 0)) * e1 + p 1 * e2
  have hw1 : (p 0 ^ 2 + p 1 ^ 2) * w 1 = p 0 * c := by
    linear_combination (-(p 1)) * e1 - p 0 * e2
  have hwn : ‖w‖ * ‖p‖ = c := by
    have hsq : (‖w‖ * ‖p‖) ^ 2 = c ^ 2 := by
      rw [mul_pow, Convex.norm_sq_eq, Convex.norm_sq_eq]
      nlinarith [e1, e2]
    have : 0 ≤ ‖w‖ * ‖p‖ := by positivity
    nlinarith [sq_nonneg (‖w‖ * ‖p‖ - c), sq_nonneg (‖w‖ * ‖p‖ + c)]
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hnsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Convex.norm_sq_eq p
  have hwe : ‖w‖ = c / ‖p‖ := by field_simp; linarith
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.neg_apply, planeRot, PiLp.smul_apply, smul_eq_mul]
    simp
    rw [hwe]
    field_simp
    rw [hnsq]; linear_combination hw1
  · simp only [Fin.mk_one, PiLp.neg_apply, planeRot, PiLp.smul_apply, smul_eq_mul]
    simp
    rw [hwe]
    field_simp
    rw [hnsq]; linear_combination -hw0

/-! ### The flux identity -/

/-- The flux identity `∫ z_1 dM = |b - a| u_J`, when the reference states `Σ_cross` carry the whole cell
current (`currentMeasure (Σ_cross)ᶜ = 0`). -/
theorem crossFlux_integral_zPos_of_full (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {Ω : Set Config}
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u)
    (hfull : currentMeasure P D.L D.b (crossSet D Ω)ᶜ = 0) :
    Integrable (fun ξ : CrossState D => toPlane (zPos D ξ 1)) (crossMeasure P D Ω) ∧
      ∫ ξ, toPlane (zPos D ξ 1) ∂(crossMeasure P D Ω) = ‖b - a‖ • u := by
  have hM : crossMeasure P D Ω = currentMeasure P D.L D.b :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hfull)
  rw [hM]
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have hmeans := integral_boundary_sub P hP hGa hGb hfam hpath
  have := crossFlux_isFiniteMeasure_current hP hfam hpath
  obtain ⟨hint, hval⟩ := crossFlux_integral_zPos_one hd
    (measurePreserving_translatedPredecessor P hP hfam hpath hshift)
    (crossFlux_ae_q_current hP hfam hpath hshift) (crossFlux_ae_goodAt_current hP hfam hpath)
  refine ⟨hint, ?_⟩
  rw [hval, crossFlux_integral_displacement hP hfam hpath hshift hmeans,
    crossFlux_neg_rotSlope_eq_norm_smul
      (PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGa)
      (PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hGb) hab.2.2.1 hu]

/-- **The flux identity** `∫ z_1 dM = |b - a| u_J` for the displacement `z_1 = zPos D · 1` of the crossing orbit per step. -/
theorem integral_zPos_crossMeasure_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    Integrable (fun ξ : CrossState D => toPlane (zPos D ξ 1)) (crossMeasure P D Ω) ∧
      ∫ ξ, toPlane (zPos D ξ 1) ∂(crossMeasure P D Ω) = ‖b - a‖ • u :=
  crossFlux_integral_zPos_of_full P hP hab hGa hGb hD hμ hu
    (crossFlux_currentMeasure_compl_crossSet hP hD hΩ)

end AhlbergHoffman.A2.PartE
