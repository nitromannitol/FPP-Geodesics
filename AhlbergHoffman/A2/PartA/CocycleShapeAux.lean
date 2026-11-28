/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Cshape.Main
public import AhlbergHoffman.A2.Statements.Main.MovingRoots
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Statements.Main.IsShapeNormUnique
public import AhlbergHoffman.A2.Shape.Moments

/-!
# A2 inputs for the stationary cocycle shape argument

The uniform rooted-pair estimate is obtained from the moving-roots theorem.  The remaining
conditional-expectation argument follows the stationary-extension proof of `R418.cshape`, with
the A2 passage-time moment supplying integrability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartA

/-- A2 moving-root shape control implies the uniform rooted-pair estimate used by the cocycle
argument. -/
theorem ae_uniformShape_of_assumptionA2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, R418.UniformShape μ ω := by
  obtain ⟨ν, hν, hνtc⟩ := exists_isShapeNorm_eq_timeConstant P hP.toShapeHypotheses
  have hμν : μ = ν := isShapeNorm_unique P hμ hν
  filter_upwards [ae_moving_roots_of_assumptionA2 P hP] with ω hm ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm 1 ε hε)
  refine ⟨ε * N, mul_nonneg hε.le (Nat.cast_nonneg _), fun x y => ?_⟩
  let n : ℕ := max N (max (Shape.supNorm x) (Shape.supNorm y))
  have hNn : N ≤ n := Nat.le_max_left _ _
  have hxn : Shape.supNorm x ≤ n :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hyn : Shape.supNorm y ≤ n :=
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have hxc : |(x.1 : ℝ)| ≤ (Shape.supNorm x : ℝ) := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have hxd : |(x.2 : ℝ)| ≤ (Shape.supNorm x : ℝ) := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs (x.2)]
    exact_mod_cast le_max_right _ _
  have hyc : |(y.1 : ℝ)| ≤ (Shape.supNorm y : ℝ) := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have hyd : |(y.2 : ℝ)| ≤ (Shape.supNorm y : ℝ) := by
    rw [Shape.supNorm, Nat.cast_max, Nat.cast_natAbs (y.2)]
    exact_mod_cast le_max_right _ _
  have hxR : (|(x.1 : ℝ)| ≤ 1 * n ∧ |(x.2 : ℝ)| ≤ 1 * n) := by
    constructor
    · rw [one_mul]
      exact (hxc.trans (by exact_mod_cast hxn))
    · rw [one_mul]
      exact (hxd.trans (by exact_mod_cast hxn))
  have hyR : (|(y.1 : ℝ)| ≤ 1 * n ∧ |(y.2 : ℝ)| ≤ 1 * n) := by
    constructor
    · rw [one_mul]
      exact (hyc.trans (by exact_mod_cast hyn))
    · rw [one_mul]
      exact (hyd.trans (by exact_mod_cast hyn))
  have htime := hNn
  have hbound := hN n htime x y hxR hyR
  have hnorm : μ.1 (toPlane y - toPlane x) = timeConstant P (y - x) := by
    rw [← R418.toPlane_sub, hμν]
    exact hνtc (y - x)
  have hmax : (n : ℝ) ≤ (N : ℝ) + ‖toPlane x‖ + ‖toPlane y‖ := by
    dsimp [n]
    rw [Nat.cast_max, Nat.cast_max]
    apply max_le
    · linarith [norm_nonneg (toPlane x), norm_nonneg (toPlane y)]
    · apply max_le
      · exact (Shape.supNorm_le_norm_toPlane x).trans
          (by linarith [norm_nonneg (toPlane y)])
      · exact (Shape.supNorm_le_norm_toPlane y).trans
          (by linarith [norm_nonneg (toPlane x)])
  have hbound' : |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * n := by
    rw [hnorm]
    exact hbound
  calc
    |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * n := hbound'
    _ ≤ ε * ((N : ℝ) + ‖toPlane x‖ + ‖toPlane y‖) :=
      mul_le_mul_of_nonneg_left hmax hε.le
    _ = ε * (‖toPlane x‖ + ‖toPlane y‖) + ε * N := by ring

/-! ### Conditional expectations for a.e.-covariant A2 cocycles -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ}
  {μ : PlaneNorm}

namespace StationaryCocycleA2

theorem integrable [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hE : R418.IsStationaryExtension P Q τ π)
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hdom : ∀ᵐ w ∂Q, ∀ x y, |b w x y| ≤ (passageTime (π w) x y : ℝ))
    (x y : ℤ × ℤ) : Integrable (fun w => b w x y) Q := by
  have hT : Integrable ((fun ω' : Config => (passageTime ω' x y : ℝ)) ∘ π) Q :=
    hE.measurePreserving_factor.integrable_comp_of_integrable
      (integrable_passageTime_of_moment hP.moment x y)
  refine hT.mono' (hb x y).aestronglyMeasurable ?_
  filter_upwards [hdom] with w hw
  rw [Real.norm_eq_abs]
  exact hw x y

theorem ae_eq_birkhoffSum (hE : R418.IsStationaryExtension P Q τ π)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, ∀ x y z, b w x z = b w x y + b w y z) (q : ℤ × ℤ) :
    ∀ᵐ w ∂Q, ∀ n : ℕ,
      b w 0 (n • q) = birkhoffSum (τ q) (fun w => b w 0 q) n w := by
  filter_upwards [hcoc, hcov] with w hadd hcovw n
  induction n with
  | zero =>
    have hself := hadd 0 0 0
    simp only [zero_smul, birkhoffSum_zero_apply]
    linarith
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ← ih, hE.iterate_act, hcovw (n • q) 0 q,
      zero_add]
    rw [show q + n • q = n • q + q by abel, succ_nsmul]
    rw [hadd 0 (n • q) (n • q + q)]

theorem ae_tendsto_div_condExp_invariants [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hE : R418.IsStationaryExtension P Q τ π)
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, ∀ x y z, b w x z = b w x y + b w y z)
    (hdom : ∀ᵐ w ∂Q, ∀ x y, |b w x y| ≤ (passageTime (π w) x y : ℝ)) (q : ℤ × ℤ) :
    ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => b w 0 (n • q) / n) atTop
      (𝓝 (Q[fun w => b w 0 q | MeasurableSpace.invariants (τ q)] w)) := by
  have := hE.isProbabilityMeasure
  filter_upwards [ae_tendsto_birkhoffAverage_condExp (hE.measurePreserving_act q)
    (integrable hP hE hb hdom 0 q), ae_eq_birkhoffSum hE hcov hcoc q] with w h1 h2
  refine h1.congr fun n => ?_
  simp only [birkhoffAverage, smul_eq_mul]
  rw [h2 n, div_eq_inv_mul]

theorem ae_condExp_invariants_act [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hμ : IsShapeNorm P μ)
    (hE : R418.IsStationaryExtension P Q τ π)
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, ∀ x y z, b w x z = b w x y + b w y z)
    (hdom : ∀ᵐ w ∂Q, ∀ x y, |b w x y| ≤ (passageTime (π w) x y : ℝ))
    (q x : ℤ × ℤ) :
    ∀ᵐ w ∂Q, Q[fun w => b w 0 q | MeasurableSpace.invariants (τ q)] (τ x w) =
      Q[fun w => b w 0 q | MeasurableSpace.invariants (τ q)] w := by
  have hlim := ae_tendsto_div_condExp_invariants hP hE hb hcov hcoc hdom q
  filter_upwards [hlim, hE.ae_act x hlim, hcoc, hdom, hcov,
    hE.ae_factor (ae_uniformShape_of_assumptionA2 P hP hμ)] with w h0 hx hadd habs hcovw hU
  have h1 : Tendsto (fun n : ℕ => b w x 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => b w (n • q) (n • q + x) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (R418.tendsto_passageTime_div_of_uniformShape hU q x)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (habs _ _) (Nat.cast_nonneg n)
  have h3 := h0.add (h1.add h2)
  rw [add_zero, add_zero] at h3
  refine tendsto_nhds_unique hx (h3.congr fun n => ?_)
  rw [hcovw x 0 (n • q), zero_add, hadd x 0 (n • q + x), hadd 0 (n • q) (n • q + x)]
  ring

theorem ae_tendsto_div_condExp [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hμ : IsShapeNorm P μ)
    (hE : R418.IsStationaryExtension P Q τ π)
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, ∀ x y z, b w x z = b w x y + b w y z)
    (hdom : ∀ᵐ w ∂Q, ∀ x y, |b w x y| ≤ (passageTime (π w) x y : ℝ))
    (q : ℤ × ℤ) :
    ∀ᵐ w ∂Q, Tendsto (fun n : ℕ => b w 0 (n • q) / n) atTop
      (𝓝 (Q[fun w => b w 0 q | R418.invariantSigma τ] w)) := by
  have := hE.isProbabilityMeasure
  set L := Q[fun w => b w 0 q | MeasurableSpace.invariants (τ q)] with hL
  have hLm : Measurable L :=
    stronglyMeasurable_condExp.measurable.mono (MeasurableSpace.invariants_le _) le_rfl
  obtain ⟨g, hgI, hLg⟩ := hE.exists_invariant_modification hLm
    (fun z => ae_condExp_invariants_act hP hμ hE hb hcov hcoc hdom q z)
  have hgi : Integrable g Q := integrable_condExp.congr hLg
  have e1 : Q[L | R418.invariantSigma τ] =ᵐ[Q]
      Q[fun w => b w 0 q | R418.invariantSigma τ] :=
    condExp_condExp_of_le (R418.invariantSigma_le_invariants q)
      (MeasurableSpace.invariants_le _)
  have e2 : Q[L | R418.invariantSigma τ] =ᵐ[Q] g := by
    refine (condExp_congr_ae hLg).trans ?_
    rw [condExp_of_stronglyMeasurable R418.invariantSigma_le hgI hgi]
  have e3 : L =ᵐ[Q] Q[fun w => b w 0 q | R418.invariantSigma τ] :=
    hLg.trans (e2.symm.trans e1)
  filter_upwards [ae_tendsto_div_condExp_invariants hP hE hb hcov hcoc hdom q, e3] with w h h'
  rwa [← h']

theorem ae_condExp_add [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hE : R418.IsStationaryExtension P Q τ π)
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, ∀ x y z, b w x z = b w x y + b w y z)
    (hdom : ∀ᵐ w ∂Q, ∀ x y, |b w x y| ≤ (passageTime (π w) x y : ℝ))
    (p q : ℤ × ℤ) :
    ∀ᵐ w ∂Q, Q[fun w => b w 0 (p + q) | R418.invariantSigma τ] w =
      Q[fun w => b w 0 p | R418.invariantSigma τ] w +
        Q[fun w => b w 0 q | R418.invariantSigma τ] w := by
  have := hE.isProbabilityMeasure
  have hq := integrable hP hE hb hdom 0 q
  have hsplit : (fun w => b w 0 (p + q)) =ᵐ[Q]
      (fun w => b w 0 p) + (fun w => b w 0 q) ∘ τ p := by
    filter_upwards [hcoc, hcov] with w hadd hcovw
    simp only [Pi.add_apply, Function.comp_apply]
    rw [hadd 0 p (p + q), hcovw p 0 q, zero_add, add_comm q]
  filter_upwards [condExp_congr_ae (m := R418.invariantSigma τ) hsplit,
    condExp_add (integrable hP hE hb hdom 0 p)
      ((hE.measurePreserving_act p).integrable_comp_of_integrable hq) (R418.invariantSigma τ),
    hE.condExp_comp_act hq p] with w h1 h2 h3
  rw [h1, h2, Pi.add_apply, h3]

end StationaryCocycleA2

/-! ### Construction of the random linear functional -/

theorem cshape_of_assumptionA2 [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hμ : IsShapeNorm P μ) (hE : R418.IsStationaryExtension P Q τ π)
    (hb : ∀ x y, Measurable fun w => b w x y)
    (hcov : ∀ᵐ w ∂Q, ∀ z x y, b (τ z w) x y = b w (x + z) (y + z))
    (hcoc : ∀ᵐ w ∂Q, ∀ x y z, b w x z = b w x y + b w y z)
    (hdom : ∀ᵐ w ∂Q, ∀ x y, |b w x y| ≤ (passageTime (π w) x y : ℝ)) :
    ∃ R : Ω → Plane →L[ℝ] ℝ, (∀ v, Measurable fun w => R w v) ∧
      (∀ z ω, R (τ z ω) = R ω) ∧
      (∀ᵐ w ∂Q, R418.AsympLinearTo (b w 0) (R w)) ∧
      (∀ᵐ w ∂Q, ∀ v, |R w v| ≤ μ.1 v) ∧
      ∀ q : ℤ × ℤ, Integrable (fun w => R w (toPlane q)) Q ∧
        ∫ w, R w (toPlane q) ∂Q = ∫ w, b w 0 q ∂Q := by
  have := hE.isProbabilityMeasure
  set A : ℤ × ℤ → Ω → ℝ := fun q => Q[fun w => b w 0 q | R418.invariantSigma τ] with hA
  have hAm : ∀ q, Measurable (A q) := fun q =>
    stronglyMeasurable_condExp.measurable.mono R418.invariantSigma_le le_rfl
  have hAinv : ∀ q z w, A q (τ z w) = A q w := fun q z w =>
    congrFun (R418.comp_eq_of_measurable_invariantSigma
      (stronglyMeasurable_condExp (m := R418.invariantSigma τ)).measurable z) w
  set R : Ω → Plane →L[ℝ] ℝ :=
    fun w => R418.linearOfPair (A (1, 0) w) (A (0, 1) w) with hR
  have hlin : ∀ᵐ w ∂Q, ∀ q, A q w = R w (toPlane q) := by
    have h : ∀ᵐ w ∂Q, ∀ p q,
        A (p + q) w = A p w + A q w :=
      ae_all_iff.2 fun p => ae_all_iff.2 fun q =>
        StationaryCocycleA2.ae_condExp_add hP hE hb hcov hcoc hdom p q
    filter_upwards [h] with w hadd q
    rw [hR, R418.linearOfPair_toPlane, R418.eq_of_additive
      (A := fun q => A q w) hadd q]
  have hrad : ∀ᵐ w ∂Q, ∀ q, Tendsto (fun n : ℕ => b w 0 (n • q) / n) atTop
      (𝓝 (A q w)) := by
    exact ae_all_iff.2 fun q =>
      StationaryCocycleA2.ae_tendsto_div_condExp hP hμ hE hb hcov hcoc hdom q
  have hU := hE.ae_factor (ae_uniformShape_of_assumptionA2 P hP hμ)
  have hbound : ∀ᵐ w ∂Q, ∀ v, |R w v| ≤ μ.1 v := by
    filter_upwards [hlin, hrad, hdom, hU] with w hl hr habs hu
    have hlat : ∀ q, |R w (toPlane q)| ≤ μ.1 (toPlane q) := by
      intro q
      rw [← hl q]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨K, hK0, hK⟩ := hu (ε / (‖toPlane q‖ + 1)) (by positivity)
      have hεq : ε / (‖toPlane q‖ + 1) * ‖toPlane q‖ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have hle : ∀ n : ℕ, 1 ≤ n →
          |b w 0 (n • q) / n| ≤ (μ.1 (toPlane q) + ε) + K / n := by
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 := habs 0 (n • q)
        have h2 := hK 0 (n • q)
        rw [Shape.toPlane_nsmul, R418.toPlane_zero', sub_zero, norm_zero,
          zero_add, norm_smul, Real.norm_natCast, map_smul_eq_mul,
          Real.norm_natCast] at h2
        rw [abs_le] at h2
        have h3 : ε / (‖toPlane q‖ + 1) * (n * ‖toPlane q‖) ≤ n * ε := by
          have := mul_le_mul_of_nonneg_left hεq hn0.le
          linarith
        rw [abs_div, Nat.abs_cast, div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
        nlinarith
      have hlim : Tendsto (fun n : ℕ => (μ.1 (toPlane q) + ε) + K / n) atTop
          (𝓝 ((μ.1 (toPlane q) + ε) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hlim
      exact le_of_tendsto_of_tendsto (hr q).abs hlim
        (eventually_atTop.2 ⟨1, fun n hn => hle n hn⟩)
    intro v
    have h1 : R w v ≤ μ.1 v := R418.le_of_lattice_asymptotics μ (R w) (fun ε hε =>
      Eventually.of_forall fun z => (le_abs_self _).trans ((hlat z).trans
        (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))))) v
    have h2 : (-R w) v ≤ μ.1 v := R418.le_of_lattice_asymptotics μ (-R w) (fun ε hε =>
      Eventually.of_forall fun z => by
        show -(R w (toPlane z)) ≤ _
        exact (neg_le_abs _).trans ((hlat z).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))))) v
    change -(R w v) ≤ μ.1 v at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have hasym : ∀ᵐ w ∂Q, R418.AsympLinearTo (b w 0) (R w) := by
    obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
    filter_upwards [hlin, hrad, hcoc, hdom, hU, hbound] with w hl hr hadd habs hu hbd
    refine R418.asympLinearTo_of_radial hC0 (fun v => (hbd v).trans (hC v))
      (fun q => ?_) (fun ε hε => ?_)
    · rw [← hl q]
      exact hr q
    · obtain ⟨K, hK0, hK⟩ := hu ε hε
      refine ⟨K, fun x y => ?_⟩
      have h1 : b w 0 y - b w 0 x = b w x y := by
        rw [hadd 0 x y]
        ring
      rw [h1]
      have h2 := habs x y
      have h3 := hK x y
      have h4 := hC (toPlane y - toPlane x)
      rw [abs_le] at h3
      linarith
  have hRm : ∀ v, Measurable fun w => R w v := fun v => by
    simp only [hR, R418.linearOfPair_apply]
    exact ((hAm _).mul_const _).add ((hAm _).mul_const _)
  refine ⟨R, hRm, fun z w => by simp only [hR, hAinv], hasym, hbound,
    fun q => ⟨?_, ?_⟩⟩
  · refine Integrable.of_bound (C := μ.1 (toPlane q)) (hRm _).aestronglyMeasurable ?_
    filter_upwards [hbound] with w h
    rw [Real.norm_eq_abs]
    exact h _
  · rw [← integral_condExp (m := R418.invariantSigma τ)
      (f := fun w => b w 0 q) R418.invariantSigma_le]
    refine integral_congr_ae ?_
    filter_upwards [hlin] with w h
    rw [← h q]

end AhlbergHoffman.A2.PartA
