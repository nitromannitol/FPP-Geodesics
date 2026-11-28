/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.A2.Shape.Atomless
public import AhlbergHoffman.A2.Shape.ShiftZpow
public import AhlbergHoffman.R418.Shield.Cheap

/-! # The common marginal and passage-time bounds needed for the barrier -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_edge_horizontal_or_vertical (e : Edge) :
    ∃ z : Z2, e = hEdge z ∨ e = vEdge z := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hab := Planar.squareLattice_adj_iff.1 (Glue.grid_eq_squareLattice ▸ he)
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals dsimp only at h1 h2
    · refine ⟨a, Or.inl ?_⟩
      apply Subtype.ext
      change (s(a, b) : Sym2 Z2) = s(a, a + (1, 0))
      apply Sym2.eq_iff.2
      exact Or.inl ⟨rfl, Prod.ext (by simp; omega) (by simp; omega)⟩
    · refine ⟨a, Or.inr ?_⟩
      apply Subtype.ext
      change (s(a, b) : Sym2 Z2) = s(a, a + (0, 1))
      apply Sym2.eq_iff.2
      exact Or.inl ⟨rfl, Prod.ext (by simp; omega) (by simp; omega)⟩
    · refine ⟨b, Or.inl ?_⟩
      apply Subtype.ext
      change (s(a, b) : Sym2 Z2) = s(b, b + (1, 0))
      apply Sym2.eq_iff.2
      exact Or.inr ⟨Prod.ext (by simp; omega) (by simp; omega), rfl⟩
    · refine ⟨b, Or.inr ?_⟩
      apply Subtype.ext
      change (s(a, b) : Sym2 Z2) = s(b, b + (0, 1))
      apply Sym2.eq_iff.2
      exact Or.inr ⟨Prod.ext (by simp; omega) (by simp; omega), rfl⟩

/-- Translation invariance and quarter-turn symmetry identify every one-edge marginal. -/
theorem barrier_weight_map_eq {P : Measure Config}
    (hinv : IsTranslationInvariant P) (hrot : MeasurePreserving rotateConfig P P) (e : Edge) :
    P.map (fun ω => ω e) = P.map (fun ω => ω (hEdge 0)) := by
  have hh (z : Z2) : P.map (fun ω => ω (hEdge z)) = P.map (fun ω => ω (hEdge 0)) := by
    have heq : (fun ω : Config => ω (hEdge z)) = (fun ω => (latticeShift z ω) (hEdge 0)) := by
      funext ω
      simp only [latticeShift, edgeTranslate_hEdge, zero_add]
    rw [heq]
    have hh := Measure.map_map (μ := P) (measurable_pi_apply (hEdge 0)) (hinv z).measurable
    rw [(hinv z).map_eq] at hh
    exact hh.symm
  have hv (z : Z2) : P.map (fun ω => ω (vEdge z)) = P.map (fun ω => ω (vEdge 0)) := by
    have heq : (fun ω : Config => ω (vEdge z)) = (fun ω => (latticeShift z ω) (vEdge 0)) := by
      funext ω
      simp only [latticeShift, edgeTranslate_vEdge, zero_add]
    rw [heq]
    have hv := Measure.map_map (μ := P) (measurable_pi_apply (vEdge 0)) (hinv z).measurable
    rw [(hinv z).map_eq] at hv
    exact hv.symm
  have hrotate : P.map (fun ω => ω (vEdge 0)) = P.map (fun ω => ω (hEdge 0)) := by
    have heq : (fun ω : Config => ω (vEdge 0)) = (fun ω => rotateConfig ω (hEdge 0)) := by
      funext ω
      rfl
    rw [heq]
    have hr := Measure.map_map (μ := P) (measurable_pi_apply (hEdge 0)) hrot.measurable
    rw [hrot.map_eq] at hr
    exact hr.symm
  obtain ⟨z, rfl | rfl⟩ := barrier_edge_horizontal_or_vertical e
  · exact hh z
  · exact (hv z).trans hrotate

theorem barrier_shapeNorm_le_integral {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    {z : Z2} (hz : z ≠ 0) :
    μ.1 (toPlane z) ≤ ∫ ω, (passageTime ω 0 z : ℝ) ∂P := by
  have hs : ∀ᵐ ω ∂P, Tendsto
      (fun k : ℕ => (passageTime ω 0 (k • z) : ℝ) / k) atTop (𝓝 (μ.1 (toPlane z))) := by
    filter_upwards [hμ] with ω hω
    exact R418.Exist.tendsto_radial hω hz
  have ht := AhlbergHoffman.A2.ae_tendsto_passageTime_div_timeConstant hP.ergodic hP.moment z
  obtain ⟨ω, hωs, hωt⟩ := (hs.and ht).exists
  have heq := tendsto_nhds_unique hωt hωs
  rw [← heq]
  unfold timeConstant
  have hb : BddBelow (range fun k : ℕ =>
      (∫ ω, (passageTime ω 0 ((k + 1) • z) : ℝ) ∂P) / (k + 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => NNReal.coe_nonneg _) (by positivity)
  have hi := ciInf_le hb 0
  simpa only [Nat.zero_add, one_nsmul, Nat.cast_zero, zero_add, div_one] using hi

theorem barrier_integral_weight_eq {P : Measure Config}
    (hinv : IsTranslationInvariant P) (hrot : MeasurePreserving rotateConfig P P) (e : Edge) :
    (∫ ω, (ω e : ℝ) ∂P) = ∫ ω, (ω (hEdge 0) : ℝ) ∂P := by
  calc
    (∫ ω, (ω e : ℝ) ∂P) = ∫ t : ℝ≥0, (t : ℝ) ∂P.map (fun ω => ω e) :=
      (integral_map (measurable_pi_apply e).aemeasurable (by fun_prop)).symm
    _ = ∫ t : ℝ≥0, (t : ℝ) ∂P.map (fun ω => ω (hEdge 0)) := by
      rw [barrier_weight_map_eq hinv hrot e]
    _ = _ := integral_map (measurable_pi_apply _).aemeasurable (by fun_prop)

/-- The norm is bounded above by the common edge mean times the coordinate length. -/
theorem barrier_shapeNorm_le_mean_l1 {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (w : Plane) :
    μ.1 w ≤ (∫ ω, (ω (hEdge 0) : ℝ) ∂P) * (|w 0| + |w 1|) := by
  have hunit (k : Fin 4) (hk : Planar.unitVec k ≠ 0) :
      μ.1 (toPlane (Planar.unitVec k)) ≤ ∫ ω, (ω (hEdge 0) : ℝ) ∂P := by
    refine (barrier_shapeNorm_le_integral hP hμ hk).trans ?_
    have hle : ∀ ω : Config, (passageTime ω 0 (Planar.unitVec k) : ℝ) ≤
        ω (R418.Exist.nbrEdge 0 k) := fun ω => by
      have hh := R418.Exist.passageTime_le_nbrEdge ω 0 k
      rw [zero_add] at hh
      exact_mod_cast hh
    calc
      (∫ ω, (passageTime ω 0 (Planar.unitVec k) : ℝ) ∂P) ≤
          ∫ ω, (ω (R418.Exist.nbrEdge 0 k) : ℝ) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => NNReal.coe_nonneg _)
          (AhlbergHoffman.A2.integrable_weight hP.moment _) (ae_of_all _ hle)
      _ = _ := barrier_integral_weight_eq hP.ergodic.1 hP.symmetric.1 _
  have h0 := hunit 0 (by decide)
  have h1 := hunit 1 (by decide)
  have e0 : toPlane (Planar.unitVec 0) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [toPlane, Planar.unitVec]
  have e1 : toPlane (Planar.unitVec 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [toPlane, Planar.unitVec]
  rw [e0] at h0
  rw [e1] at h1
  calc
    μ.1 w = μ.1 (w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1) := by
      rw [← Convex.decomp w]
    _ ≤ |w 0| * μ.1 (EuclideanSpace.single 0 1) + |w 1| * μ.1 (EuclideanSpace.single 1 1) := by
      refine (map_add_le_add _ _ _).trans_eq ?_
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ _ := by nlinarith only [h0, h1, abs_nonneg (w 0), abs_nonneg (w 1)]

/-- Passage times from each fixed root are eventually bounded by any rate above the edge mean. -/
theorem barrier_ae_fast {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x : Z2, ∀ c > ∫ ω, (ω (hEdge 0) : ℝ) ∂P, ∀ᶠ z in cofinite,
      (passageTime ω x z : ℝ) ≤ c * ((|z.1 - x.1| + |z.2 - x.2| : ℤ) : ℝ) := by
  filter_upwards [AhlbergHoffman.A2.ae_forall_root_tendsto_of_isShapeNorm hP.ergodic.1 hμ]
    with ω hω x c hc
  let a : ℝ := ∫ ω, (ω (hEdge 0) : ℝ) ∂P
  have hca : 0 < c - a := sub_pos.2 hc
  have hev := ((hω x).eventually (gt_mem_nhds hca)).and
    (Shape.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0))
  have ht : Tendsto (fun z : Z2 => z - x) cofinite cofinite :=
    (Equiv.subRight x).injective.tendsto_cofinite
  filter_upwards [ht.eventually hev] with z ⟨h1, h2⟩
  simp only [add_sub_cancel] at h1
  rw [div_lt_iff₀ h2] at h1
  have hmu := barrier_shapeNorm_le_mean_l1 hP hμ (toPlane (z - x))
  have hnorm := R418.norm_toPlane_le_abs_add_abs (z - x)
  have hcoords : |(toPlane (z - x)) 0| + |(toPlane (z - x)) 1| =
      ((|z.1 - x.1| + |z.2 - x.2| : ℤ) : ℝ) := by simp [toPlane]
  rw [hcoords] at hmu
  have hnorm' : ‖toPlane (z - x)‖ ≤ ((|z.1 - x.1| + |z.2 - x.2| : ℤ) : ℝ) := by
    simpa only [Prod.fst_sub, Prod.snd_sub, Int.cast_add, Int.cast_abs] using hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm' hca.le
  have habs := le_abs_self ((passageTime ω x z : ℝ) - μ.1 (toPlane (z - x)))
  change μ.1 (toPlane (z - x)) ≤ a * _ at hmu
  linarith only [h1, hmu, hmul, habs]

end AhlbergHoffman.A2.PartA
