/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.CornerFlux.Direction.LevelAe
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Measurable
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Speed

/-!
# Measurability of the crossing system

`Σ_cross` and `Σ_cross^+` are Borel, and `z_n`, `x̃_n^∓` are Borel functions of the state `χ`.

The set of good times is not obviously Borel: it asks for differentiability of countably many edge values and the
`HasDerivAt` property of every reparametrization `r_z`. At every `ω ∈ Ω_**` these functions of the parameter are
continuous on `[0, 𝔏(ω)]` (Lipschitz edge values, `r_z` the primitive of a bounded speed), so for `t ∈ (0, 𝔏(ω))`
`HasDerivAt` is equivalent to the rational difference-quotient condition `RatDiff`, which is a countable
combination of Borel conditions on the jointly measurable pairs `(F, D)`. The crossing sequence is the iteration of
the Borel maps `crossingPredecessor`, `crossingSuccessor`, and `Σ_cross^+` is the set where the Borel sequences
`n⁻¹ x̃_{±n}^-` converge to `±V` with `V · u > 0` (`V` the Borel `limUnder`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

theorem crossMeas_continuousOn_rParam {ω : Config} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hVP : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)))
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2)) (z : Vertex) :
    ContinuousOn (fun r => rParam D.L D.b ω z r) (Icc 0 (D.L ω)) := by
  have hL := hVP.length_pos.le
  have hmeas : ∀ e, Measurable (Marked.speedE (D.b ω) e) := fun e =>
    continuous_abs.measurable.comp ((hd e.1 (edgeHead e)).comp measurable_prodMk_left)
  have hm : Measurable (fun r => mShift D.b ω z r) :=
    (Marked.measurable_mShift hd z).comp measurable_prodMk_left
  have hint : IntervalIntegrable (fun r => mShift D.b ω z r) volume 0 (D.L ω) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
    refine Measure.integrableOn_of_bounded (M := Marked.shiftConst z) (by simp)
      hm.aestronglyMeasurable ?_
    filter_upwards [Marked.speed_bounds hVP hmeas z] with t ht
    have h0 : 0 ≤ mShift D.b ω z t :=
      le_trans (inv_nonneg.2 (Marked.shiftConst_pos z).le) ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact ht.2
  have := intervalIntegral.continuousOn_primitive_interval' hint (a := 0)
    (by rw [uIcc_of_le hL]; exact ⟨le_rfl, hL⟩)
  rwa [uIcc_of_le hL] at this

/-- The rational-quantifier form of the good-time conditions at `(ω, t)`. -/
def crossMeasCond (D : VarData) (p : Config × ℝ) : Prop :=
  (0 < p.2 ∧ p.2 < D.L p.1) ∧
    (∀ e : EdgeIndex, RatDiff (fun q => edgeValue (D.b q.1 q.2) e)
      (fun q => deriv (fun r => edgeValue (D.b q.1 r) e) q.2) p) ∧
    ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (D.b p.1 r) e) p.2| = 1 ∧
    ∀ z : Vertex, RatDiff (fun q => rParam D.L D.b q.1 z q.2) (fun q => mShift D.b q.1 z q.2) p

theorem crossMeas_goodTimes_iff {ω : Config} {Ga Gb : Config → Vertex → Ray} {D : VarData}
    (hVP : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)))
    (hd : ∀ x y, Measurable (fun p : Config × ℝ => deriv (fun r => D.b p.1 r x y) p.2)) (t : ℝ) :
    t ∈ D.goodTimes ω ↔ crossMeasCond D (ω, t) := by
  constructor
  · rintro ⟨ht, hdiff, hsum, hrp⟩
    exact ⟨⟨ht.1, ht.2⟩, fun e => ratDiff_of_hasDerivAt (hdiff e).hasDerivAt, hsum,
      fun z => ratDiff_of_hasDerivAt (hrp z)⟩
  · rintro ⟨ht, hdiff, hsum, hrp⟩
    have ht' : t ∈ Ioo 0 (D.L ω) := ht
    exact ⟨ht', fun e => (hasDerivAt_of_ratDiff (hVP.continuousOn_coordinate e.1 (edgeHead e))
      ht' (hdiff e)).differentiableAt, hsum,
      fun z => hasDerivAt_of_ratDiff (crossMeas_continuousOn_rParam hVP hd z) ht' (hrp z)⟩

theorem crossMeas_measurableSet_cond {P : Measure Config} {D : VarData}
    (hfam : MeasurablePathFamily P D.L D.b D.τ D.σ (fun ω => D.b ω 0) (fun ω => D.b ω (D.L ω))) :
    MeasurableSet {p : Config × ℝ | crossMeasCond D p} := by
  have hd := hfam.deriv_measurable
  have h1 : MeasurableSet {p : Config × ℝ | 0 < p.2 ∧ p.2 < D.L p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hfam.length_measurable.comp measurable_fst))
  have h2 : MeasurableSet {p : Config × ℝ | ∀ e : EdgeIndex,
      RatDiff (fun q => edgeValue (D.b q.1 q.2) e)
        (fun q => deriv (fun r => edgeValue (D.b q.1 r) e) q.2) p} := by
    have : {p : Config × ℝ | ∀ e : EdgeIndex,
        RatDiff (fun q => edgeValue (D.b q.1 q.2) e)
          (fun q => deriv (fun r => edgeValue (D.b q.1 r) e) q.2) p} =
        ⋂ e : EdgeIndex, {p : Config × ℝ | RatDiff (fun q => edgeValue (D.b q.1 q.2) e)
          (fun q => deriv (fun r => edgeValue (D.b q.1 r) e) q.2) p} := by
      ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun e =>
      measurableSet_ratDiff (hfam.coordinate_measurable e.1 (edgeHead e)) (hd e.1 (edgeHead e))
  have h3 : MeasurableSet {p : Config × ℝ |
      ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (D.b p.1 r) e) p.2| = 1} := by
    have hm : Measurable (fun p : Config × ℝ =>
        ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (D.b p.1 r) e) p.2|) :=
      Marked.measurable_tsum_nonneg
        (fun e => (continuous_abs.measurable.comp (Marked.measurable_deriv_edge hd e)).const_mul _)
        (fun e a => mul_nonneg (edgeCoeff_pos _).le (abs_nonneg _))
    exact measurableSet_eq_fun hm measurable_const
  have h4 : MeasurableSet {p : Config × ℝ | ∀ z : Vertex,
      RatDiff (fun q => rParam D.L D.b q.1 z q.2) (fun q => mShift D.b q.1 z q.2) p} := by
    have : {p : Config × ℝ | ∀ z : Vertex,
        RatDiff (fun q => rParam D.L D.b q.1 z q.2) (fun q => mShift D.b q.1 z q.2) p} =
        ⋂ z : Vertex, {p : Config × ℝ |
          RatDiff (fun q => rParam D.L D.b q.1 z q.2) (fun q => mShift D.b q.1 z q.2) p} := by
      ext p; simp
    rw [this]
    exact MeasurableSet.iInter fun z =>
      measurableSet_ratDiff (Marked.measurable_rParam hd D.L z) (Marked.measurable_mShift hd z)
  exact h1.inter (h2.inter (h3.inter h4))

theorem crossMeas_measurable_ω (D : VarData) : Measurable (fun ξ : CrossState D => ξ.ω) :=
  CrossingState.coord_measurable.fst

theorem crossMeas_measurable_t (D : VarData) : Measurable (fun ξ : CrossState D => ξ.t) :=
  CrossingState.coord_measurable.snd.fst

theorem crossMeas_measurable_q (D : VarData) : Measurable (fun ξ : CrossState D => ξ.q) :=
  CrossingState.coord_measurable.snd.snd.snd.fst

theorem crossMeas_measurable_i (D : VarData) : Measurable (fun ξ : CrossState D => ξ.i) :=
  CrossingState.coord_measurable.snd.snd.snd.snd

theorem crossMeas_measurableSet_crossSet {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) : MeasurableSet (crossSet D Ω) := by
  have hG : MeasurableSet {p : Config × ℝ | p.1 ∈ Ω ∧ crossMeasCond D p} :=
    (hΩ.measurableSet.preimage measurable_fst).inter (crossMeas_measurableSet_cond hD.family)
  have hq : MeasurableSet {ξ : CrossState D | ξ.q = 0} :=
    (crossMeas_measurable_q D) (measurableSet_singleton 0)
  have hc : Measurable (fun ξ : CrossState D => (ξ.ω, ξ.t)) :=
    (crossMeas_measurable_ω D).prodMk (crossMeas_measurable_t D)
  have : crossSet D Ω = {ξ : CrossState D | ξ.q = 0} ∩
      (fun ξ : CrossState D => (ξ.ω, ξ.t)) ⁻¹' {p : Config × ℝ | p.1 ∈ Ω ∧ crossMeasCond D p} := by
    ext ξ
    simp only [crossSet, mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine and_congr_right fun _ => and_congr_right fun hω => ?_
    exact crossMeas_goodTimes_iff (hΩ.path ξ.ω hω) hD.family.deriv_measurable ξ.t
  rw [this]
  exact hq.inter (hc hG)

theorem crossMeas_measurable_crossAt {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (n : ℤ) :
    Measurable (fun ξ : CrossState D => crossAt D ξ n) := by
  have hB : ∀ x, Measurable (fun p : Config × ℝ => Profile D.b p.1 p.2 x) := fun x =>
    hD.family.deriv_measurable 0 x
  have hP : Measurable (crossingPredecessor D.L D.b) := measurable_crossingPredecessor hB
  have hS : Measurable (crossingSuccessor D.L D.b) := measurable_crossingSuccessor hB
  induction n using Int.induction_on with
  | zero => simp only [crossAt_zero]; exact measurable_id
  | succ k ih =>
    have : (fun ξ : CrossState D => crossAt D ξ (k + 1)) =
        fun ξ => crossingPredecessor D.L D.b (crossAt D ξ k) := by
      funext ξ; rw [add_comm, crossAt_add, crossAt_one]
    rw [this]; exact hP.comp ih
  | pred k ih =>
    have : (fun ξ : CrossState D => crossAt D ξ (-(k : ℤ) - 1)) =
        fun ξ => crossingSuccessor D.L D.b (crossAt D ξ (-(k : ℤ))) := by
      funext ξ; rw [sub_eq_add_neg, add_comm, crossAt_add, crossAt_neg_one]
    rw [this]; exact hS.comp ih

theorem crossMeas_measurable_xMinus {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (n : ℤ) :
    Measurable (fun ξ : CrossState D => xMinus D ξ n) := by
  have h := crossMeas_measurable_crossAt hD n
  exact (measurable_of_countable (fun p : Vertex × Fin 4 => corner p.1 p.2)).comp
    (((crossMeas_measurable_q D).comp h).prodMk ((crossMeas_measurable_i D).comp h))

theorem crossMeas_measurable_xPlus {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (n : ℤ) :
    Measurable (fun ξ : CrossState D => xPlus D ξ n) := by
  have h := crossMeas_measurable_crossAt hD n
  exact (measurable_of_countable (fun p : Vertex × Fin 4 => corner p.1 (p.2 + 1))).comp
    (((crossMeas_measurable_q D).comp h).prodMk ((crossMeas_measurable_i D).comp h))

theorem crossMeas_measurable_zPos {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (n : ℤ) :
    Measurable (fun ξ : CrossState D => zPos D ξ n) := by
  have h := crossMeas_measurable_crossAt hD n
  exact (measurable_of_countable (fun p : Vertex × Vertex => p.1 - p.2)).comp
    (((crossMeas_measurable_q D).comp h).prodMk (crossMeas_measurable_q D))

theorem crossMeas_measurableSet_plusSet {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField} {Ω : Set Config}
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) : MeasurableSet (plusSet D Ω u) := by
  have hmeas : ∀ n : ℕ,
      Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) := fun n =>
    (show Measurable (fun ξ : CrossState D => toPlane (xMinus D ξ n)) from
      (measurable_of_countable toPlane).comp (crossMeas_measurable_xMinus hD n)).const_smul ((n : ℝ)⁻¹)
  have hmeas' : ∀ n : ℕ,
      Measurable (fun ξ : CrossState D => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) := fun n =>
    (show Measurable (fun ξ : CrossState D => toPlane (xMinus D ξ (-(n : ℤ)))) from
      (measurable_of_countable toPlane).comp
        (crossMeas_measurable_xMinus hD (-(n : ℤ)))).const_smul ((n : ℝ)⁻¹)
  set V : CrossState D → Plane := fun ξ =>
    limUnder atTop (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) with hV
  have hVm : Measurable V :=
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (hmeas n).stronglyMeasurable)).measurable
  have h1 := measurableSet_tendsto_fun (l := atTop) hmeas hVm
  have h2 := measurableSet_tendsto_fun (l := atTop) hmeas' hVm.neg
  have h3 : MeasurableSet {ξ : CrossState D | 0 < inner ℝ (V ξ) u} :=
    measurableSet_lt measurable_const
      ((continuous_id.inner continuous_const).measurable.comp hVm)
  have : plusSet D Ω u = crossSet D Ω ∩ ({ξ | Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) •
        toPlane (xMinus D ξ n)) atTop (𝓝 (V ξ))} ∩
      ({ξ | Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop
        (𝓝 (-V ξ))} ∩ {ξ | 0 < inner ℝ (V ξ) u})) := by
    ext ξ
    constructor
    · rintro ⟨hξ, v, ⟨ha, hb⟩, hpos⟩
      have hv : V ξ = v := ha.limUnder_eq
      refine ⟨hξ, ?_, ?_, ?_⟩
      · show Tendsto _ atTop (𝓝 (V ξ))
        rw [hv]; exact ha
      · show Tendsto _ atTop (𝓝 (-V ξ))
        rw [hv]; exact hb
      · show 0 < inner ℝ (V ξ) u
        rw [hv]; exact hpos
    · rintro ⟨hξ, ha, hb, hpos⟩
      exact ⟨hξ, V ξ, ⟨ha, hb⟩, hpos⟩
  rw [this]
  exact (crossMeas_measurableSet_crossSet hD hΩ).inter (h1.inter (h2.inter h3))

/-- Measurability of the crossing system (`measurableSet_crossSet_plusSet`). -/
theorem measurableSet_crossSet_plusSet_route {P : Measure Config} [IsProbabilityMeasure P]
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) :
    MeasurableSet (crossSet D Ω) ∧ MeasurableSet (plusSet D Ω u) ∧
      ∀ n : ℤ, Measurable (fun ξ : CrossState D => zPos D ξ n) ∧
        Measurable (fun ξ : CrossState D => xMinus D ξ n) ∧
        Measurable (fun ξ : CrossState D => xPlus D ξ n) :=
  ⟨crossMeas_measurableSet_crossSet hD hΩ, crossMeas_measurableSet_plusSet hD hΩ u,
    fun n => ⟨crossMeas_measurable_zPos hD n, crossMeas_measurable_xMinus hD n,
      crossMeas_measurable_xPlus hD n⟩⟩

end AhlbergHoffman.A2.PartE
