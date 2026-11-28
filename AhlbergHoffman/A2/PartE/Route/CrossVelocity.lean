/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.CrossFlux
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction3

/-!
# The velocity of the crossing sequence

Two-sided Birkhoff theorem for the cell current: the translated successor and predecessor are inverse
measure preserving bijections of a finite measure (on an invariant full set), the displacement is a
bounded observable, and the crossing sequence is the orbit of the crossing maps.

* `crossVel_exists_orbitVelocity`: the orbit velocity `V` of the translated maps (Birkhoff averages of the
  displacement), transferred to the crossing maps, invariant under the translated predecessor, with the
  mean of the displacement (the construction of `PartB.CornerFlux.current_forces_singleton_translated`);
* `crossVel_hasCrossVelocity_of_orbitVelocity`: `x̃_n^-(χ) / n → -V(χ)` along the crossing sequence (the crossing
  sequence runs along the predecessor, so its velocity is `-V`);
* `exists_crossVelocity_route`: the existence of the velocity (the reference states `Σ_cross` carry the whole cell current,
  `crossFlux_currentMeasure_compl_crossSet`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour CrossingState Cur
open AhlbergHoffman.A2.PartB

/-- Birkhoff averages along the orbit of `y = S⁻¹ x` and of `x` have the same limit. -/
theorem crossVel_orbitVelocity_fst_eq {X : Type*} (S : X → X) (d : X → Plane) (V : X → Plane)
    {x y : X} (hxy : S y = x)
    (hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, d (S^[k] x)) atTop (𝓝 (V x)))
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, d (S^[k] y)) atTop
      (𝓝 (V y))) : V y = V x := by
  have hy1 := (tendsto_add_atTop_iff_nat 1).2 hy
  have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hn
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • d y +
      ((n : ℝ) / ((n : ℝ) + 1)) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, d (S^[k] x))) atTop
      (𝓝 ((0 : ℝ) • d y + (1 : ℝ) • V x)) :=
    (hn.smul_const (d y)).add (hr.smul hx)
  rw [zero_smul, one_smul, zero_add] at h2
  refine tendsto_nhds_unique hy1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1' : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ∑ k ∈ Finset.range (n + 1), d (S^[k] y) =
      d y + ∑ k ∈ Finset.range n, d (S^[k] x) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.iterate_succ_apply, hxy]
  simp only [hsum, smul_add, smul_smul]
  push_cast
  congr 2
  field_simp

open Classical in
/-- The orbit velocity of the translated maps of an invariant finite measure, transferred to the
crossing maps (the construction of `current_forces_singleton_translated`), with its invariance and
mean. -/
theorem crossVel_exists_orbitVelocity {L : Config → ℝ} {B : Config → ℝ → Cocycle}
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => B p.1 r x y) p.2))
    (hL : Measurable L) {M : Measure (CrossingState L B)} [IsFiniteMeasure M]
    {X : Set (CrossingState L B)} (hXm : MeasurableSet X) (hX0 : M Xᶜ = 0)
    (hXq : ∀ ξ ∈ X, ξ.q = 0)
    (hbS : BijOn (translatedSuccessor L B) X X) (hbR : BijOn (translatedPredecessor L B) X X)
    (hinv : ∀ ξ ∈ X, translatedPredecessor L B (translatedSuccessor L B ξ) = ξ ∧
      translatedSuccessor L B (translatedPredecessor L B ξ) = ξ)
    (hS : MeasurePreserving (translatedSuccessor L B) M M)
    (hR : MeasurePreserving (translatedPredecessor L B) M M)
    (hGae : ∀ᵐ ξ ∂M, GoodAt ξ) :
    ∃ V : CrossingState L B → Plane, Measurable V ∧ Integrable V M ∧
      (∀ᵐ ξ ∂M, ξ.q = 0 ∧ OrbitVelocity (crossingSuccessor L B) (crossingPredecessor L B)
        (crossingDisplacement L B) V ξ) ∧
      (∀ᵐ ξ ∂M, V (translatedPredecessor L B ξ) = V ξ) ∧
      ∫ ξ, V ξ ∂M = ∫ ξ, crossingDisplacement L B ξ ∂M := by
  have hGm := measurableSet_goodAt hd hL (L := L) (B := B)
  have hG0 : M {ζ : CrossingState L B | GoodAt ζ}ᶜ = 0 := ae_iff.1 hGae
  have hSm := measurable_translatedSuccessor hd hL
  have hRm := measurable_translatedPredecessor hd hL
  have hY0 := iterGood_compl_null hS hR hGm hG0
  have hYm := measurableSet_iterGood hSm hRm hGm
  set X' := X ∩ IterGood (translatedSuccessor L B) (translatedPredecessor L B)
    {ζ : CrossingState L B | GoodAt ζ} with hX'
  have hX'm : MeasurableSet X' := hXm.inter hYm
  have hX'0 : M X'ᶜ = 0 := by
    rw [hX', compl_inter]
    exact measure_union_null hX0 hY0
  have hSX' : MapsTo (translatedSuccessor L B) X' X' := fun ξ hξ =>
    ⟨hbS.mapsTo hξ.1, iterGood_succ (fun ξ hξ => (hinv ξ hξ).1) hξ.1 hξ.2⟩
  have hRX' : MapsTo (translatedPredecessor L B) X' X' := fun ξ hξ =>
    ⟨hbR.mapsTo hξ.1, by
      rw [← iterGood_swap]
      exact iterGood_succ (fun ξ hξ => (hinv ξ hξ).2) hξ.1 (by rw [iterGood_swap]; exact hξ.2)⟩
  have hSl : Function.LeftInverse (X'.piecewise (translatedPredecessor L B) id)
      (X'.piecewise (translatedSuccessor L B) id) := by
    intro ξ
    by_cases h : ξ ∈ X'
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ (hSX' h)]
      exact (hinv ξ h.1).1
    · have e : X'.piecewise (translatedSuccessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      have e' : X'.piecewise (translatedPredecessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      show X'.piecewise (translatedPredecessor L B) id (X'.piecewise (translatedSuccessor L B) id ξ) = ξ
      rw [e, e']
  have hSr : Function.RightInverse (X'.piecewise (translatedPredecessor L B) id)
      (X'.piecewise (translatedSuccessor L B) id) := by
    intro ξ
    by_cases h : ξ ∈ X'
    · rw [piecewise_eq_of_mem _ _ _ h, piecewise_eq_of_mem _ _ _ (hRX' h)]
      exact (hinv ξ h.1).2
    · have e : X'.piecewise (translatedSuccessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      have e' : X'.piecewise (translatedPredecessor L B) id ξ = ξ := piecewise_eq_of_notMem _ _ _ h
      show X'.piecewise (translatedSuccessor L B) id (X'.piecewise (translatedPredecessor L B) id ξ) = ξ
      rw [e', e]
  have hae : ∀ᵐ ξ ∂M, ξ ∈ X' := by rw [ae_iff]; exact hX'0
  have hS' : MeasurePreserving (X'.piecewise (translatedSuccessor L B) id) M M := by
    have hm : Measurable (X'.piecewise (translatedSuccessor L B) id) :=
      Measurable.piecewise hX'm hSm measurable_id
    refine ⟨hm, ?_⟩
    have : X'.piecewise (translatedSuccessor L B) id =ᵐ[M] translatedSuccessor L B := by
      filter_upwards [hae] with ξ h using piecewise_eq_of_mem _ _ _ h
    rw [Measure.map_congr this]; exact hS.map_eq
  have hR' : MeasurePreserving (X'.piecewise (translatedPredecessor L B) id) M M := by
    have hm : Measurable (X'.piecewise (translatedPredecessor L B) id) :=
      Measurable.piecewise hX'm hRm measurable_id
    refine ⟨hm, ?_⟩
    have : X'.piecewise (translatedPredecessor L B) id =ᵐ[M] translatedPredecessor L B := by
      filter_upwards [hae] with ξ h using piecewise_eq_of_mem _ _ _ h
    rw [Measure.map_congr this]; exact hR.map_eq
  have hbound : ∃ C, ∀ ξ : CrossingState L B, ‖crossingDisplacement L B ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (({toPlane (0, -1), toPlane (1, 0), toPlane (0, 1), toPlane (-1, 0)} :
      Set Plane).toFinite.image norm).bddAbove
    exact ⟨C, fun ξ => hC ⟨_, crossingDisplacement_mem ξ, rfl⟩⟩
  obtain ⟨V, hVm, hVi, hVae, hVint⟩ := exists_orbitVelocity M _ _ ⟨hSl, hSr⟩ hS' hR'
    (crossingDisplacement L B) measurable_crossingDisplacement hbound
  refine ⟨V, hVm, hVi, ?_, ?_, hVint⟩
  · filter_upwards [hVae, hae] with ξ h2 h3
    exact ⟨hXq ξ h3.1, orbitVelocity_transfer inter_subset_left hXq hbS.mapsTo hbR.mapsTo hSX' hRX'
        (fun ζ hζ => hζ.2 0 |>.1) V h3 h2⟩
  · have hV2 : ∀ᵐ ξ ∂M, OrbitVelocity (X'.piecewise (translatedSuccessor L B) id)
        (X'.piecewise (translatedPredecessor L B) id) (crossingDisplacement L B) V
        (X'.piecewise (translatedPredecessor L B) id ξ) :=
      hR'.quasiMeasurePreserving.ae hVae
    filter_upwards [hVae, hV2, hae] with ξ h1 h2 h3
    have hRξ : X'.piecewise (translatedPredecessor L B) id ξ = translatedPredecessor L B ξ :=
      piecewise_eq_of_mem _ _ _ h3
    have hinvξ : X'.piecewise (translatedSuccessor L B) id
        (X'.piecewise (translatedPredecessor L B) id ξ) = ξ := hSr ξ
    rw [← hRξ]
    exact crossVel_orbitVelocity_fst_eq _ _ V hinvξ h1.1 h2.1

section Orbit

variable {D : VarData}

theorem crossVel_crossAt_natCast (ξ : CrossState D) (n : ℕ) :
    crossAt D ξ (n : ℤ) = (crossingPredecessor D.L D.b)^[n] ξ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, crossAt_add, crossAt_one, ih, Function.iterate_succ_apply']

theorem crossVel_crossAt_neg_natCast (ξ : CrossState D) (n : ℕ) :
    crossAt D ξ (-(n : ℤ)) = (crossingSuccessor D.L D.b)^[n] ξ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, neg_add, add_comm, crossAt_add, crossAt_neg_one, ih,
      Function.iterate_succ_apply']

theorem crossVel_toPlane_iterate_successor_q (ξ : CrossState D) (n : ℕ) :
    toPlane ((crossingSuccessor D.L D.b)^[n] ξ).q = toPlane ξ.q +
      ∑ k ∈ Finset.range n, crossingDisplacement D.L D.b ((crossingSuccessor D.L D.b)^[k] ξ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', toPlane_successor_q, ih, Finset.sum_range_succ]
    abel

theorem crossVel_toPlane_iterate_predecessor_q (ξ : CrossState D) (n : ℕ) :
    toPlane ((crossingPredecessor D.L D.b)^[n] ξ).q = toPlane ξ.q -
      ∑ k ∈ Finset.range n,
        crossingDisplacement D.L D.b ((crossingPredecessor D.L D.b)^[k + 1] ξ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e := Function.iterate_succ_apply' (crossingPredecessor D.L D.b) k ξ
    have h := toPlane_predecessor_q ((crossingPredecessor D.L D.b)^[k] ξ)
    rw [Finset.sum_range_succ, e, eq_sub_of_add_eq h.symm, ih]
    abel

theorem crossVel_norm_toPlane_corner_sub_le (q : Vertex) (i : Fin 4) :
    ‖toPlane (corner q i) - toPlane q‖ ≤ 2 := by
  rw [← R418.toPlane_sub]
  refine (R418.norm_toPlane_le_abs_add_abs _).trans ?_
  have : corner q i - q = ![(0, 0), (1, 0), (1, 1), (0, 1)] i := by
    simp [corner]
  rw [this]
  fin_cases i <;> norm_num

theorem crossVel_tendsto_of_bounded {a b : ℕ → Plane} {w : Plane}
    (ha : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a n) atTop (𝓝 w)) (hb : ∀ n, ‖b n - a n‖ ≤ 2) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • b n) atTop (𝓝 w) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (b n - a n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hn.const_mul 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb n) (by positivity)
  have := ha.add h0
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [smul_sub]
  abel

/-- The velocity of the translated maps, in the form of `HasCrossVelocity` for the crossing sequence. -/
theorem crossVel_hasCrossVelocity_of_orbitVelocity {ξ : CrossState D} (hq : ξ.q = 0)
    {V : CrossState D → Plane}
    (h : OrbitVelocity (crossingSuccessor D.L D.b) (crossingPredecessor D.L D.b)
      (crossingDisplacement D.L D.b) V ξ) : HasCrossVelocity D ξ (-V ξ) := by
  have hz : toPlane ξ.q = 0 := by
    rw [hq]; ext i; fin_cases i <;> simp [toPlane]
  refine ⟨?_, ?_⟩
  · refine crossVel_tendsto_of_bounded (a := fun n => toPlane (crossAt D ξ n).q) ?_ fun n => ?_
    · have := h.2
      refine this.congr fun n => ?_
      rw [crossVel_crossAt_natCast, crossVel_toPlane_iterate_predecessor_q, hz, zero_sub]
    · exact crossVel_norm_toPlane_corner_sub_le _ _
  · rw [neg_neg]
    refine crossVel_tendsto_of_bounded (a := fun n => toPlane (crossAt D ξ (-(n : ℤ))).q) ?_
      fun n => ?_
    · have := h.1
      refine this.congr fun n => ?_
      rw [crossVel_crossAt_neg_natCast, crossVel_toPlane_iterate_successor_q, hz, zero_add]
    · exact crossVel_norm_toPlane_corner_sub_le _ _

end Orbit

/-! ### The velocity -/

/-- The velocity of the crossing sequence, when the reference states `Σ_cross` carry the whole cell
current (`currentMeasure (Σ_cross)ᶜ = 0`). -/
theorem crossVel_exists_of_full (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {Ω : Set Config}
    (hfull : currentMeasure P D.L D.b (crossSet D Ω)ᶜ = 0) :
    ∃ V : CrossState D → Plane, Measurable V ∧ Integrable V (crossMeasure P D Ω) ∧
      (∀ᵐ ξ ∂(crossMeasure P D Ω), HasCrossVelocity D ξ (V ξ)) ∧
      (∀ᵐ ξ ∂(crossMeasure P D Ω), V (crossStep D ξ) = V ξ) ∧
      ∫ ξ, V ξ ∂(crossMeasure P D Ω) = ∫ ξ, toPlane (zPos D ξ 1) ∂(crossMeasure P D Ω) := by
  have hM : crossMeasure P D Ω = currentMeasure P D.L D.b :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hfull)
  rw [hM]
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have := crossFlux_isFiniteMeasure_current hP hfam hpath
  have hS := measurePreserving_translatedSuccessor P hP hfam hpath hshift
  have hR := measurePreserving_translatedPredecessor P hP hfam hpath hshift
  have hq := crossFlux_ae_q_current hP hfam hpath hshift
  have hG := crossFlux_ae_goodAt_current hP hfam hpath
  obtain ⟨V, hVm, hVi, hVae, hVinv, hVint⟩ := crossVel_exists_orbitVelocity hd hL
    (M := currentMeasure P D.L D.b) (X := OrbitSet D.L D.b) (measurableSet_orbitSet hd hL)
    (currentMeasure_orbitSet_compl P hP hfam hpath hshift) (fun ξ h => (h 0).1.1)
    bijOn_orbitSet bijOn_orbitSet_pred (fun ξ h => ⟨(h 0).1.2.1, (h 0).1.2.2⟩) hS hR hG
  refine ⟨fun ξ => -V ξ, hVm.neg, hVi.neg, ?_, ?_, ?_⟩
  · filter_upwards [hVae] with ξ h
    exact crossVel_hasCrossVelocity_of_orbitVelocity h.1 h.2
  · filter_upwards [hVinv] with ξ h
    show -V (translatedPredecessor D.L D.b ξ) = -V ξ
    rw [h]
  · rw [integral_neg, hVint, (crossFlux_integral_zPos_one hd hR hq hG).2]

/-- **Two-sided Birkhoff
velocity of the crossing sequence.** -/
theorem exists_crossVelocity_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    ∃ V : CrossState D → Plane, Measurable V ∧ Integrable V (crossMeasure P D Ω) ∧
      (∀ᵐ ξ ∂(crossMeasure P D Ω), HasCrossVelocity D ξ (V ξ)) ∧
      (∀ᵐ ξ ∂(crossMeasure P D Ω), V (crossStep D ξ) = V ξ) ∧
      ∫ ξ, V ξ ∂(crossMeasure P D Ω) = ∫ ξ, toPlane (zPos D ξ 1) ∂(crossMeasure P D Ω) :=
  crossVel_exists_of_full P hP hD (crossFlux_currentMeasure_compl_crossSet hP hD hΩ)

end AhlbergHoffman.A2.PartE
