/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Coordinates
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Probability
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Ergodic
public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Geometry

/-! # Two-sided nonzero speed for a finite successor-invariant measure -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.RowVelocity

def rootedShift (ℓ : ℤ → ℤ × ℤ) (j : ℤ) : ℤ → ℤ × ℤ :=
  fun i => ℓ (j + i) - ℓ j

theorem rootedShift_add (ℓ : ℤ → ℤ × ℤ) (i j : ℤ) :
    rootedShift (rootedShift ℓ i) j = rootedShift ℓ (i + j) := by
  funext k
  dsimp [rootedShift]
  rw [add_assoc]
  abel

theorem rootedShift_zero {ℓ : ℤ → ℤ × ℤ} (h0 : ℓ 0 = 0) : rootedShift ℓ 0 = ℓ := by
  funext i
  simp only [rootedShift, zero_add, h0, sub_zero]

theorem iterate_path {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (ℓ : X → ℤ → ℤ × ℤ)
    (h0 : ∀ w, ℓ w 0 = 0) (hS : ∀ w, ℓ (S w) = rootedShift (ℓ w) 1) (w : X) (n : ℕ) :
    (∀ i, ℓ (S^[n] w) i = ℓ w ((n : ℤ) + i) - ℓ w n) ∧
      (∀ i, ℓ (S.symm^[n] w) i = ℓ w (-(n : ℤ) + i) - ℓ w (-(n : ℤ))) := by
  have hback (w : X) : ℓ (S.symm w) = rootedShift (ℓ w) (-1) := by
    have hh := congrArg (fun k => rootedShift k (-1)) (hS (S.symm w))
    rw [S.apply_symm_apply, rootedShift_add, add_neg_cancel, rootedShift_zero (h0 _)] at hh
    exact hh.symm
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, zero_add,
      h0, sub_zero, forall_const, and_self]
  | succ n ih =>
    constructor
    · intro i
      rw [Function.iterate_succ_apply', hS]
      simp only [rootedShift, ih.1]
      rw [Nat.cast_add, Nat.cast_one]
      abel
    · intro i
      rw [Function.iterate_succ_apply', hback]
      simp only [rootedShift, ih.2]
      rw [Nat.cast_add, Nat.cast_one]
      abel

theorem path_displacement_sums {X : Type*} [MeasurableSpace X] (S : X ≃ᵐ X) (ℓ : X → ℤ → ℤ × ℤ)
    (h0 : ∀ w, ℓ w 0 = 0) (hS : ∀ w, ℓ (S w) = rootedShift (ℓ w) 1) (w : X) (n : ℕ) :
    birkhoffSum S (fun w => toPlane (ℓ w 1)) n w = toPlane (ℓ w n) ∧
      birkhoffSum S.symm (fun w => toPlane (ℓ w 1)) n (S.symm w) =
        -toPlane (ℓ w (-(n : ℤ))) := by
  induction n with
  | zero => simp only [birkhoffSum_zero_apply, Nat.cast_zero, neg_zero, h0,
      R418.toPlane_zero', neg_zero, and_self]
  | succ n ih =>
    constructor
    · rw [birkhoffSum_succ_apply, ih.1, (iterate_path S ℓ h0 hS w n).1,
        R418.toPlane_sub, Nat.cast_add, Nat.cast_one]
      abel
    · rw [birkhoffSum_succ_apply, ih.2, ← Function.iterate_succ_apply,
        (iterate_path S ℓ h0 hS w (n + 1)).2, R418.toPlane_sub]
      have hi : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [hi]
      abel

/-- Birkhoff and the shape estimate give opposite nonzero velocities for a rooted line
whose successor recentering preserves a finite measure with absolutely continuous environment law. -/
theorem ae_nonzero_velocity {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsFiniteMeasure Q]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (S : X ≃ᵐ X) (hS : MeasurePreserving S Q Q)
    (π : X → Config) (hπ : Measurable π) (hac : Q.map π ≪ P)
    (ℓ : X → ℤ → ℤ × ℤ) (hℓm : Measurable ℓ) (h0 : ∀ w, ℓ w 0 = 0)
    (hgeo : ∀ᵐ w ∂Q, IsBigeodesic (π w) (ℓ w))
    (hpath : ∀ w, ℓ (S w) = rootedShift (ℓ w) 1)
    (henv : ∀ w, π (S w) = R418.envAct (ℓ w 1) (π w)) :
    ∀ᵐ w ∂Q, ∃ V : Plane, V ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w n)) atTop (𝓝 V) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w (-(n : ℤ)))) atTop (𝓝 (-V)) := by
  let f : X → Plane := fun w => toPlane (ℓ w 1)
  have hadj : ∀ᵐ w ∂Q, grid.Adj 0 (ℓ w 1) := hgeo.mono fun w hw => by
    simpa only [h0, zero_add] using line_adj hw 0
  have hf : ∀ i : Fin 2, Integrable (fun w => f w i) Q := by
    intro i
    apply Integrable.of_bound
      (((measurable_of_countable (fun z : ℤ × ℤ => toPlane z i)).comp
        ((measurable_pi_apply 1).comp hℓm)).aestronglyMeasurable) 1
    exact hadj.mono fun w hw => Velocity.abs_coord_le_one hw i
  let g : X → ℝ := fun w => min (passageTime (π w) 0 (ℓ w 1) : ℝ) 1
  have hgm : Measurable g := by
    have hm : Measurable (fun p : X × (ℤ × ℤ) => (passageTime (π p.1) 0 p.2 : ℝ)) :=
      measurable_from_prod_countable_left fun z => (Shape.measurable_passageTime_real 0 z).comp hπ
    exact (hm.comp (measurable_id.prodMk ((measurable_pi_apply 1).comp hℓm))).min measurable_const
  have hgn (w : X) : 0 ≤ g w := le_min (NNReal.coe_nonneg _) zero_le_one
  have hgi : Integrable g Q := by
    apply Integrable.of_bound hgm.aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn w)]
      exact min_le_right _ _
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    ae_of_ae_map hπ.aemeasurable (hac.ae_le (ae_isMetricConfig P hP))
  have hgp : ∀ᵐ w ∂Q, 0 < g w := by
    filter_upwards [hmetric, hadj] with w hw ha
    exact lt_min (Velocity.passageTime_pos hw (grid.ne_of_adj ha)) zero_lt_one
  have hH := Velocity.ae_pos_condExp (MeasurableSpace.invariants_le S) hgi hgp
  have hB := ae_tendsto_birkhoffAverage_condExp hS hgi
  have hV := Velocity.ae_two_orbit_averages hS hf
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have hshape := ae_of_ae_map hπ.aemeasurable (hac.ae_le hμ)
  have hiterEnv (w : X) (n : ℕ) : π (S^[n] w) = R418.envAct (ℓ w n) (π w) := by
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, h0, R418.envAct, Shape.shift_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', henv, ih, (iterate_path S ℓ h0 hpath w n).1]
      rw [R418.envAct, R418.envAct, R418.envAct, Shape.shift_shift]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      abel
  filter_upwards [hV, hH, hB, hshape, hgeo] with w hv hHpos hBlim hsh hgeom
  obtain ⟨V, hvf, hvb⟩ := hv
  have hsums := path_displacement_sums S ℓ h0 hpath w
  have hfwd : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w n)) atTop (𝓝 V) :=
    hvf.congr fun n => by dsimp only [f]; rw [birkhoffAverage, (hsums n).1]
  have hbwd : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w (-(n : ℤ)))) atTop (𝓝 (-V)) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • -toPlane (ℓ w (-(n : ℤ))))
        atTop (𝓝 V) := hvb.congr fun n => by
      dsimp only [f]
      rw [birkhoffAverage, (hsums n).2]
    simpa only [smul_neg, neg_neg] using hh.neg
  refine ⟨V, ?_, hfwd, hbwd⟩
  intro hzero
  have htime := Velocity.tendsto_passageTime_div_zero hsh (hzero ▸ hfwd)
  have hle (n : ℕ) : birkhoffAverage ℝ S g n w ≤
      (n : ℝ)⁻¹ * (passageTime (π w) 0 (ℓ w n) : ℝ) := by
    rw [birkhoffAverage, smul_eq_mul, Velocity.passageTime_eq_sum hgeom (h0 w)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
    apply Finset.sum_le_sum
    intro j _
    change min (passageTime (π (S^[j] w)) 0 (ℓ (S^[j] w) 1) : ℝ) 1 ≤ _
    rw [hiterEnv, R418.passageTime_envAct, zero_add,
      (iterate_path S ℓ h0 hpath w j).1, sub_add_cancel]
    exact min_le_left _ _
  exact (not_le_of_gt hHpos)
    (le_of_tendsto_of_tendsto hBlim htime (Eventually.of_forall hle))

/-- The integer mark eliminates the component normal to the invariant translation. -/
theorem ae_parallel_velocity {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsFiniteMeasure Q]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) (S : X ≃ᵐ X) (hS : MeasurePreserving S Q Q)
    (π : X → Config) (hπ : Measurable π) (hac : Q.map π ≪ P)
    (ℓ : X → ℤ → ℤ × ℤ) (hℓm : Measurable ℓ) (h0 : ∀ w, ℓ w 0 = 0)
    (hgeo : ∀ᵐ w ∂Q, IsBigeodesic (π w) (ℓ w))
    (hpath : ∀ w, ℓ (S w) = rootedShift (ℓ w) 1)
    (henv : ∀ w, π (S w) = R418.envAct (ℓ w 1) (π w))
    (A : X → ℤ) (hAm : Measurable A)
    (hA : ∀ w, A (S w) - A w = dotZ ξ (ℓ w 1)) :
    ∀ᵐ w ∂Q, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w n)) atTop (𝓝 (c • toPlane (rotZ ξ))) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (ℓ w (-(n : ℤ)))) atTop
        (𝓝 (-(c • toPlane (rotZ ξ)))) := by
  have htel (w : X) (n : ℕ) : A (S^[n] w) - A w = dotZ ξ (ℓ w n) := by
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq, sub_self, Nat.cast_zero, h0, dotZ,
        Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    | succ n ih =>
      have hh := hA (S^[n] w)
      rw [(iterate_path S ℓ h0 hpath w n).1, dotZ_sub] at hh
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      omega
  filter_upwards [ae_nonzero_velocity P hP S hS π hπ hac ℓ hℓm h0 hgeo hpath henv,
    ae_mark_increment_limit_eq_zero hS hAm] with w hw hm
  obtain ⟨V, hV, hf, hb⟩ := hw
  have heval (i : Fin 2) :
      Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ • toPlane (ℓ w n)) i) atTop (𝓝 (V i)) :=
    ((by fun_prop : Continuous (fun v : Plane => v i)).tendsto V).comp hf
  have hdot : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((A (S^[n] w) : ℝ) - A w)) atTop
      (𝓝 ((ξ.1 : ℝ) * V 0 + (ξ.2 : ℝ) * V 1)) := by
    apply ((tendsto_const_nhds.mul (heval 0)).add
      (tendsto_const_nhds.mul (heval 1))).congr
    intro n
    rw [← Int.cast_sub, htel]
    change (ξ.1 : ℝ) * ((n : ℝ)⁻¹ * (ℓ w n).1) +
      (ξ.2 : ℝ) * ((n : ℝ)⁻¹ * (ℓ w n).2) = (n : ℝ)⁻¹ * (dotZ ξ (ℓ w n) : ℤ)
    simp only [dotZ, Int.cast_add, Int.cast_mul]
    ring
  obtain ⟨c, hc, he⟩ := exists_smul_rotZ hξ hV (hm _ hdot)
  exact ⟨c, hc, he ▸ hf, he ▸ hb⟩

end AhlbergHoffman.A2.PartC.RowVelocity
