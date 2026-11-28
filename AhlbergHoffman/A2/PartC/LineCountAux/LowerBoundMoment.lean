/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Moments
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Uniform second moments of passage times under A2(ii)

The second moment of an edge weight follows from A2(ii). Translation invariance gives a uniform
second-moment bound for the horizontal and vertical edge costs used by coordinate paths, and
Cauchy–Schwarz then bounds the second moment of a passage time by a constant times the squared
Euclidean displacement.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.PartC

/-- A2(ii) implies a finite second moment for every edge weight. -/
theorem lowerBound_lintegral_sq_weight_lt_top {P : Measure Config} [IsProbabilityMeasure P]
    (hm : HasMomentTwoPlus P) (e : Edge) :
    ∫⁻ ω, (ω e : ℝ≥0∞) ^ 2 ∂P < ∞ := by
  obtain ⟨ε, hε, hm⟩ := hm
  have hq : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + ε) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hqLp := AhlbergHoffman.A2.memLp_weight hε hm e
  have hLp : MemLp (fun ω : Config => (ω e : ℝ)) 2 P := hqLp.mono_exponent hq
  have hi : Integrable (fun ω : Config => (ω e : ℝ) ^ 2) P := hLp.integrable_sq
  have htop := hi.lintegral_lt_top
  have hconvert : (fun ω : Config => ENNReal.ofReal ((ω e : ℝ) ^ 2)) =
      fun ω => (ω e : ℝ≥0∞) ^ 2 := by
    funext ω
    rw [ENNReal.ofReal_pow (by positivity) 2, ENNReal.ofReal_coe_nnreal]
  simpa only [← hconvert] using htop

theorem lowerBound_hCost_le_hEdge (ω : Config) (z : ℤ × ℤ) :
    AhlbergHoffman.Shape.hCost ω z ≤ ω (hEdge z) := by
  unfold AhlbergHoffman.Shape.hCost AhlbergHoffman.Shape.minCost4
  calc
    min (min (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.hBypass 0))
        (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.hBypass 1)))
        (min (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.hBypass 2))
        (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.hBypass 3))) ≤
      walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.hBypass 0) :=
      (min_le_left _ _).trans (min_le_left _ _)
    _ = ω (hEdge z) := by
      change walkCost (AhlbergHoffman.Shape.shift z ω)
        (SimpleGraph.Walk.cons AhlbergHoffman.Shape.adj SimpleGraph.Walk.nil) = _
      rw [AhlbergHoffman.Shape.walkCost_cons, AhlbergHoffman.Shape.walkCost_nil,
        add_zero, AhlbergHoffman.Shape.shift_apply_apply]
      congr 1
      apply Subtype.ext
      rw [Bridge.coe_edgeShift]
      change Sym2.map (fun x : ℤ × ℤ => x + z) s((0, 0), (1, 0)) = s(z, z + (1, 0))
      rw [Sym2.map_mk]
      congr 1
      · ext <;> simp [add_comm]
      · ext <;> simp [add_comm]

theorem lowerBound_vCost_le_vEdge (ω : Config) (z : ℤ × ℤ) :
    AhlbergHoffman.Shape.vCost ω z ≤ ω (vEdge z) := by
  unfold AhlbergHoffman.Shape.vCost AhlbergHoffman.Shape.minCost4
  calc
    min (min (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.vBypass 0))
        (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.vBypass 1)))
        (min (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.vBypass 2))
        (walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.vBypass 3))) ≤
      walkCost (AhlbergHoffman.Shape.shift z ω) (AhlbergHoffman.Shape.vBypass 0) :=
      (min_le_left _ _).trans (min_le_left _ _)
    _ = ω (vEdge z) := by
      change walkCost (AhlbergHoffman.Shape.shift z ω)
        (SimpleGraph.Walk.cons AhlbergHoffman.Shape.adj SimpleGraph.Walk.nil) = _
      rw [AhlbergHoffman.Shape.walkCost_cons, AhlbergHoffman.Shape.walkCost_nil,
        add_zero, AhlbergHoffman.Shape.shift_apply_apply]
      congr 1
      apply Subtype.ext
      rw [Bridge.coe_edgeShift]
      change Sym2.map (fun x : ℤ × ℤ => x + z) s((0, 0), (0, 1)) = s(z, z + (0, 1))
      rw [Sym2.map_mk]
      congr 1
      · ext <;> simp [add_comm]
      · ext <;> simp [add_comm]

theorem lowerBound_lintegral_sq_hCost_lt_top {P : Measure Config} [IsProbabilityMeasure P]
    (hm : HasMomentTwoPlus P) :
    ∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P < ∞ := by
  refine (lintegral_mono fun ω => ?_).trans_lt (lowerBound_lintegral_sq_weight_lt_top hm (hEdge 0))
  gcongr
  exact_mod_cast lowerBound_hCost_le_hEdge ω 0

theorem lowerBound_lintegral_sq_vCost_lt_top {P : Measure Config} [IsProbabilityMeasure P]
    (hm : HasMomentTwoPlus P) :
    ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P < ∞ := by
  refine (lintegral_mono fun ω => ?_).trans_lt (lowerBound_lintegral_sq_weight_lt_top hm (vEdge 0))
  gcongr
  exact_mod_cast lowerBound_vCost_le_vEdge ω 0

theorem lowerBound_lintegral_sq_hCost_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (z : ℤ × ℤ) :
    ∫⁻ ω, (AhlbergHoffman.Shape.hCost ω z : ℝ≥0∞) ^ 2 ∂P ≤
      ∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P := by
  have hmeas : Measurable (fun ω : Config =>
      (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2) :=
    (AhlbergHoffman.Shape.measurable_hCost 0).coe_nnreal_ennreal.pow_const 2
  have heq : (fun ω : Config =>
      (AhlbergHoffman.Shape.hCost ω z : ℝ≥0∞) ^ 2) =
      fun ω => ((AhlbergHoffman.Shape.hCost ((AhlbergHoffman.Shape.shift z) ω) 0 :
        ℝ≥0∞) ^ 2) := by
    funext ω
    rw [AhlbergHoffman.Shape.hCost_shift z ω 0]
    simp
  rw [heq]
  exact (hP.ergodic.1.measurePreserving_shift z).lintegral_comp hmeas |>.le

theorem lowerBound_lintegral_sq_vCost_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (z : ℤ × ℤ) :
    ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω z : ℝ≥0∞) ^ 2 ∂P ≤
      ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P := by
  have hmeas : Measurable (fun ω : Config =>
      (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2) :=
    (AhlbergHoffman.Shape.measurable_vCost 0).coe_nnreal_ennreal.pow_const 2
  have heq : (fun ω : Config =>
      (AhlbergHoffman.Shape.vCost ω z : ℝ≥0∞) ^ 2) =
      fun ω => ((AhlbergHoffman.Shape.vCost ((AhlbergHoffman.Shape.shift z) ω) 0 :
        ℝ≥0∞) ^ 2) := by
    funext ω
    rw [AhlbergHoffman.Shape.vCost_shift z ω 0]
    simp
  rw [heq]
  exact (hP.ergodic.1.measurePreserving_shift z).lintegral_comp hmeas |>.le

/-- Cauchy–Schwarz for a finite sum of nonnegative random variables. -/
theorem lowerBound_lintegral_sq_sum_le {P : Measure Config} {X : ℕ → Config → ℝ≥0}
    (hX : ∀ k, Measurable (X k)) {K : ℝ≥0∞}
    (hK : ∀ k, ∫⁻ ω, (X k ω : ℝ≥0∞) ^ 2 ∂P ≤ K) (N : ℕ) :
    ∫⁻ ω, ((∑ k ∈ Finset.range N, X k ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤
      (N : ℝ≥0∞) ^ 2 * K := by
  calc
    ∫⁻ ω, ((∑ k ∈ Finset.range N, X k ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P
        ≤ ∫⁻ ω, (N : ℝ≥0∞) * ∑ k ∈ Finset.range N,
            (X k ω : ℝ≥0∞) ^ 2 ∂P := by
          refine lintegral_mono fun ω => ?_
          have h := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun k => X k ω)
          rw [Finset.card_range] at h
          have h' := ENNReal.coe_le_coe.2 h
          push_cast at h' ⊢
          exact h'
    _ = (N : ℝ≥0∞) * ∑ k ∈ Finset.range N,
          ∫⁻ ω, (X k ω : ℝ≥0∞) ^ 2 ∂P := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N),
            lintegral_finsetSum _ fun k _ => (hX k).coe_nnreal_ennreal.pow_const 2]
    _ ≤ (N : ℝ≥0∞) * ∑ _k ∈ Finset.range N, K := by
          gcongr with k
          exact hK k
    _ = (N : ℝ≥0∞) ^ 2 * K := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-- A2(ii) gives a quadratic bound on the passage-time moment in terms of Euclidean displacement. -/
theorem lowerBound_lintegral_sq_passageTime_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (z : ℤ × ℤ) :
    ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ^ 2 ∂P ≤
      4 * (∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P +
        ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P) *
          (ENNReal.ofReal ‖toPlane z‖) ^ 2 := by
  set H : Config → ℝ≥0 := fun ω =>
    if 0 ≤ z.1 then AhlbergHoffman.Shape.hSum ω 0 z.1.toNat
    else AhlbergHoffman.Shape.hSum' ω 0 (-z.1).toNat with hH
  set V : Config → ℝ≥0 := fun ω =>
    if 0 ≤ z.2 then AhlbergHoffman.Shape.vSum ω (z.1, 0) z.2.toNat
    else AhlbergHoffman.Shape.vSum' ω (z.1, 0) (-z.2).toNat with hV
  have hpt : ∀ ω, passageTime ω 0 z ≤ H ω + V ω := by
    intro ω
    have h1 := AhlbergHoffman.Shape.passageTime_le_hSum_int ω 0 z.1
    have h2 := AhlbergHoffman.Shape.passageTime_le_vSum_int ω (z.1, 0) z.2
    rw [zero_add] at h1
    have hz : ((z.1, 0) : ℤ × ℤ) + (0, z.2) = z := by ext <;> simp
    rw [hz] at h2
    exact (Shape.passageTime_triangle ω 0 (z.1, 0) z).trans (add_le_add h1 h2)
  have hHm : Measurable fun ω => (H ω : ℝ≥0∞) := by
    refine Measurable.coe_nnreal_ennreal ?_
    simp only [hH, AhlbergHoffman.Shape.hSum, AhlbergHoffman.Shape.hSum']
    split_ifs <;> exact Finset.measurable_sum _ fun k _ =>
      AhlbergHoffman.Shape.measurable_hCost _
  have hVm : Measurable fun ω => (V ω : ℝ≥0∞) := by
    refine Measurable.coe_nnreal_ennreal ?_
    simp only [hV, AhlbergHoffman.Shape.vSum, AhlbergHoffman.Shape.vSum']
    split_ifs <;> exact Finset.measurable_sum _ fun k _ =>
      AhlbergHoffman.Shape.measurable_vCost _
  have hHsq : ∫⁻ ω, (H ω : ℝ≥0∞) ^ 2 ∂P ≤
      (z.1.natAbs : ℝ≥0∞) ^ 2 *
        ∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P := by
    by_cases h : 0 ≤ z.1
    · have hN : z.1.toNat = z.1.natAbs := by omega
      simp only [hH, ite_eq_left h]
      rw [← hN]
      exact lowerBound_lintegral_sq_sum_le
        (X := fun k ω => AhlbergHoffman.Shape.hCost ω (0 + ((k : ℤ), 0)))
        (fun k => AhlbergHoffman.Shape.measurable_hCost _) (fun k =>
          lowerBound_lintegral_sq_hCost_le P hP _) _
    · have hN : (-z.1).toNat = z.1.natAbs := by omega
      simp only [hH, ite_eq_right h]
      rw [← hN]
      exact lowerBound_lintegral_sq_sum_le
        (X := fun k ω => AhlbergHoffman.Shape.hCost ω (0 - ((k : ℤ) + 1, 0)))
        (fun k => AhlbergHoffman.Shape.measurable_hCost _) (fun k =>
          lowerBound_lintegral_sq_hCost_le P hP _) _
  have hVsq : ∫⁻ ω, (V ω : ℝ≥0∞) ^ 2 ∂P ≤
      (z.2.natAbs : ℝ≥0∞) ^ 2 *
        ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P := by
    by_cases h : 0 ≤ z.2
    · have hN : z.2.toNat = z.2.natAbs := by omega
      simp only [hV, ite_eq_left h]
      rw [← hN]
      exact lowerBound_lintegral_sq_sum_le
        (X := fun k ω => AhlbergHoffman.Shape.vCost ω ((z.1, 0) + (0, (k : ℤ))))
        (fun k => AhlbergHoffman.Shape.measurable_vCost _) (fun k =>
          lowerBound_lintegral_sq_vCost_le P hP _) _
    · have hN : (-z.2).toNat = z.2.natAbs := by omega
      simp only [hV, ite_eq_right h]
      rw [← hN]
      exact lowerBound_lintegral_sq_sum_le
        (X := fun k ω => AhlbergHoffman.Shape.vCost ω ((z.1, 0) - (0, (k : ℤ) + 1)))
        (fun k => AhlbergHoffman.Shape.measurable_vCost _) (fun k =>
          lowerBound_lintegral_sq_vCost_le P hP _) _
  have hcoord1 : (z.1.natAbs : ℝ) ≤ ‖toPlane z‖ := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using Shape.abs_fst_le_norm_toPlane z
  have hcoord2 : (z.2.natAbs : ℝ) ≤ ‖toPlane z‖ := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using Shape.abs_snd_le_norm_toPlane z
  have hcoord1' : (z.1.natAbs : ℝ≥0∞) ^ 2 ≤ (ENNReal.ofReal ‖toPlane z‖) ^ 2 := by
    have hbase : (z.1.natAbs : ℝ≥0∞) ≤ ENNReal.ofReal ‖toPlane z‖ := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcoord1
    exact pow_le_pow_left' hbase 2
  have hcoord2' : (z.2.natAbs : ℝ≥0∞) ^ 2 ≤ (ENNReal.ofReal ‖toPlane z‖) ^ 2 := by
    have hbase : (z.2.natAbs : ℝ≥0∞) ≤ ENNReal.ofReal ‖toPlane z‖ := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcoord2
    exact pow_le_pow_left' hbase 2
  calc
    ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ^ 2 ∂P ≤
        ∫⁻ ω, ((H ω : ℝ≥0∞) + V ω) ^ 2 ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.coe_add]
          gcongr
          exact_mod_cast hpt ω
    _ ≤ ∫⁻ ω, 4 * ((H ω : ℝ≥0∞) ^ 2 + (V ω : ℝ≥0∞) ^ 2) ∂P :=
          lintegral_mono fun ω => Shape.add_sq_le_four_mul _ _
    _ = 4 * (∫⁻ ω, (H ω : ℝ≥0∞) ^ 2 ∂P +
          ∫⁻ ω, (V ω : ℝ≥0∞) ^ 2 ∂P) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hHm.pow_const 2)]
    _ ≤ 4 * ((z.1.natAbs : ℝ≥0∞) ^ 2 *
          ∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P +
        (z.2.natAbs : ℝ≥0∞) ^ 2 *
          ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P) := by
          gcongr
    _ ≤ 4 * ((ENNReal.ofReal ‖toPlane z‖) ^ 2 *
          (∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P +
            ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P)) := by
          calc
            _ ≤ 4 * ((ENNReal.ofReal ‖toPlane z‖) ^ 2 *
                ∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P +
              (ENNReal.ofReal ‖toPlane z‖) ^ 2 *
                ∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P) := by
                  have hinner := add_le_add
                    (_root_.mul_le_mul_left hcoord1'
                      (∫⁻ ω, (AhlbergHoffman.Shape.hCost ω 0 : ℝ≥0∞) ^ 2 ∂P))
                    (_root_.mul_le_mul_left hcoord2'
                      (∫⁻ ω, (AhlbergHoffman.Shape.vCost ω 0 : ℝ≥0∞) ^ 2 ∂P))
                  simpa [mul_comm] using _root_.mul_le_mul_left hinner (4 : ℝ≥0∞)
            _ = _ := by rw [← mul_add]
    _ = _ := by ring

end AhlbergHoffman.A2.PartC
