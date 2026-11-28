/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Cshape.Net
public import AhlbergHoffman.R418.Cshape.Invariant
public import AhlbergHoffman.R418.Metric.Box
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# The cocycle-shape lemma `cshape`

On a stationary extension `(Ω, Q, τ, π)` of the A1 environment, let `b` be a dominated additive
covariant cocycle. With `I` the σ-algebra of translation-invariant events and
`A q = E[b(0, q) | I]`:

* `ae_tendsto_div_condExp`: `b(0, n q) / n → A q` almost surely (Birkhoff for `τ q`, then the
  shift invariance of the radial limits and the conditional identity
  `E[b(0,q) | I_q] = E[b(0,q) | I]`);
* `ae_condExp_add`: `A (p + q) = A p + A q`, so `A` extends to a random linear functional `R`;
* `cshape`: `R` is translation invariant, `|R| ≤ μ`, `E R(q) = E b(0, q)` and
  `b(0, z) = R(z) + o(|z|)` uniformly (via the finite-net uniformity and `asympLinearTo_of_radial`);
* `cshape_env`: on the environment itself `R` is deterministic.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config} {b : Ω → ℤ × ℤ → ℤ × ℤ → ℝ} {μ : PlaneNorm}

/-- The uniform shape estimate of a configuration. -/
def UniformShape (μ : PlaneNorm) (ω : Config) : Prop :=
  ∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ x y : ℤ × ℤ,
    |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * (‖toPlane x‖ + ‖toPlane y‖) + K

theorem ae_uniformShape_of_assumptionA1 [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) : ∀ᵐ ω ∂P, UniformShape μ ω := by
  obtain ⟨F, hF, hiid, -, -⟩ := hP
  exact ae_abs_passageTime_sub_le hiid hμ

/-- With the uniform shape estimate, `T(n q, n q + x) / n → 0`. -/
theorem tendsto_passageTime_div_of_uniformShape {ω : Config} (h : UniformShape μ ω)
    (q x : ℤ × ℤ) :
    Tendsto (fun n : ℕ => (passageTime ω (n • q) (n • q + x) : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := δ / (4 * (‖toPlane q‖ + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεq : ε * ‖toPlane q‖ ≤ δ / 4 := by
    have h1 : ε * (‖toPlane q‖ + 1) = δ / 4 := by rw [hεdef]; field_simp
    nlinarith
  obtain ⟨K, hK0, hK⟩ := h ε hε0
  set c := μ.1 (toPlane x) + ε * ‖toPlane x‖ + K with hc
  have hc0 : 0 ≤ c := by
    have := apply_nonneg μ.1 (toPlane x)
    have := mul_nonneg hε0.le (norm_nonneg (toPlane x))
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * c / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos N).trans_le hn
  have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h1 := hK (n • q) (n • q + x)
  rw [toPlane_add, add_sub_cancel_left, Shape.toPlane_nsmul] at h1
  have hnq : ‖(n : ℝ) • toPlane q‖ = n * ‖toPlane q‖ := by
    rw [norm_smul, Real.norm_natCast]
  have h2 : ‖(n : ℝ) • toPlane q + toPlane x‖ ≤ n * ‖toPlane q‖ + ‖toPlane x‖ := by
    rw [← hnq]; exact norm_add_le _ _
  have h3 : ε * (‖(n : ℝ) • toPlane q‖ + ‖(n : ℝ) • toPlane q + toPlane x‖) ≤
      2 * n * (ε * ‖toPlane q‖) + ε * ‖toPlane x‖ := by
    have := mul_le_mul_of_nonneg_left (add_le_add hnq.le h2) hε0.le
    linarith
  have h4 : 2 * n * (ε * ‖toPlane q‖) ≤ 2 * n * (δ / 4) :=
    mul_le_mul_of_nonneg_left hεq (by positivity)
  have hT : (passageTime ω (n • q) (n • q + x) : ℝ) ≤ δ / 2 * n + c := by
    rw [abs_le] at h1
    linarith
  have hT0 : (0 : ℝ) ≤ passageTime ω (n • q) (n • q + x) := NNReal.coe_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hT0 hn0.le), div_lt_iff₀ hn0]
  have : 2 * c < δ * n := by
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  linarith

namespace IsDominatedCocycle

theorem integrable [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b) (x y : ℤ × ℤ) :
    Integrable (fun ω => b ω x y) Q := by
  have hT : Integrable ((fun ω' : Config => (passageTime ω' x y : ℝ)) ∘ π) Q :=
    hE.measurePreserving_factor.integrable_comp_of_integrable
      (integrable_passageTime_of_assumptionA1 hP x y)
  refine hT.mono' (hb.measurable x y).aestronglyMeasurable ?_
  filter_upwards [hb.ae_abs_le] with ω hω
  rw [Real.norm_eq_abs]
  exact hω x y

/-- Along `n q`, the cocycle is a Birkhoff sum for `τ q`. -/
theorem ae_eq_birkhoffSum (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b)
    (q : ℤ × ℤ) :
    ∀ᵐ ω ∂Q, ∀ n : ℕ, b ω 0 (n • q) = birkhoffSum (τ q) (fun ω => b ω 0 q) n ω := by
  filter_upwards [hb.ae_additive] with ω hω n
  induction n with
  | zero =>
    have := hω 0 0 0
    simp only [zero_smul, birkhoffSum_zero_apply]
    linarith
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ← ih, hE.iterate_act, hb.covariant, succ_nsmul,
      hω 0 (n • q) (n • q + q), zero_add, add_comm q]

/-- Along `n q`, `b(0, n q) / n` converges to the conditional expectation of `b(0, q)` on the
`τ q`-invariant σ-algebra. -/
theorem ae_tendsto_div_condExp_invariants [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b) (q : ℤ × ℤ) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => b ω 0 (n • q) / n) atTop
      (𝓝 (Q[fun ω => b ω 0 q | MeasurableSpace.invariants (τ q)] ω)) := by
  have := hE.isProbabilityMeasure
  filter_upwards [ae_tendsto_birkhoffAverage_condExp (hE.measurePreserving_act q)
    (hb.integrable hP hE 0 q), hb.ae_eq_birkhoffSum hE q] with ω h1 h2
  refine h1.congr fun n => ?_
  simp only [birkhoffAverage, smul_eq_mul]
  rw [h2 n, div_eq_inv_mul]

/-- The radial limits are invariant under every translation. -/
theorem ae_condExp_invariants_act [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b)
    (q x : ℤ × ℤ) :
    ∀ᵐ ω ∂Q, Q[fun ω => b ω 0 q | MeasurableSpace.invariants (τ q)] (τ x ω) =
      Q[fun ω => b ω 0 q | MeasurableSpace.invariants (τ q)] ω := by
  have hlim := hb.ae_tendsto_div_condExp_invariants hP hE q
  filter_upwards [hlim, hE.ae_act x hlim, hb.ae_additive, hb.ae_abs_le,
    hE.ae_factor (ae_uniformShape_of_assumptionA1 hP hμ)] with ω h0 hx hadd habs hU
  have h1 : Tendsto (fun n : ℕ => b ω x 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => b ω (n • q) (n • q + x) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_passageTime_div_of_uniformShape hU q x)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (habs _ _) (Nat.cast_nonneg n)
  have h3 := h0.add (h1.add h2)
  rw [add_zero, add_zero] at h3
  refine tendsto_nhds_unique hx (h3.congr fun n => ?_)
  rw [hb.covariant, zero_add, hadd x 0 (n • q + x), hadd 0 (n • q) (n • q + x)]
  ring

/-- The radial limit is the conditional expectation of `b(0, q)`
on the σ-algebra of events invariant under every translation. -/
theorem ae_tendsto_div_condExp [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hμ : IsShapeNorm P μ) (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b)
    (q : ℤ × ℤ) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => b ω 0 (n • q) / n) atTop
      (𝓝 (Q[fun ω => b ω 0 q | invariantSigma τ] ω)) := by
  have := hE.isProbabilityMeasure
  set L := Q[fun ω => b ω 0 q | MeasurableSpace.invariants (τ q)] with hL
  have hLm : Measurable L :=
    stronglyMeasurable_condExp.measurable.mono (MeasurableSpace.invariants_le _) le_rfl
  obtain ⟨g, hgI, hLg⟩ :=
    hE.exists_invariant_modification hLm (hb.ae_condExp_invariants_act hP hμ hE q)
  have hgi : Integrable g Q := integrable_condExp.congr hLg
  have e1 : Q[L | invariantSigma τ] =ᵐ[Q] Q[fun ω => b ω 0 q | invariantSigma τ] :=
    condExp_condExp_of_le (invariantSigma_le_invariants q) (MeasurableSpace.invariants_le _)
  have e2 : Q[L | invariantSigma τ] =ᵐ[Q] g := by
    refine (condExp_congr_ae hLg).trans ?_
    rw [condExp_of_stronglyMeasurable invariantSigma_le hgI hgi]
  have e3 : L =ᵐ[Q] Q[fun ω => b ω 0 q | invariantSigma τ] := hLg.trans (e2.symm.trans e1)
  filter_upwards [hb.ae_tendsto_div_condExp_invariants hP hE q, e3] with ω h h'
  rwa [← h']

/-- The conditional expectations `E[b(0, q) | I]` are additive in `q`. -/
theorem ae_condExp_add [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b) (p q : ℤ × ℤ) :
    ∀ᵐ ω ∂Q, Q[fun ω => b ω 0 (p + q) | invariantSigma τ] ω =
      Q[fun ω => b ω 0 p | invariantSigma τ] ω + Q[fun ω => b ω 0 q | invariantSigma τ] ω := by
  have := hE.isProbabilityMeasure
  have hq := hb.integrable hP hE 0 q
  have hsplit : (fun ω => b ω 0 (p + q)) =ᵐ[Q] (fun ω => b ω 0 p) + (fun ω => b ω 0 q) ∘ τ p := by
    filter_upwards [hb.ae_additive] with ω h
    simp only [Pi.add_apply, Function.comp_apply]
    rw [h 0 p (p + q), hb.covariant, zero_add, add_comm q]
  filter_upwards [condExp_congr_ae (m := invariantSigma τ) hsplit,
    condExp_add (hb.integrable hP hE 0 p)
      ((hE.measurePreserving_act p).integrable_comp_of_integrable hq) (invariantSigma τ),
    hE.condExp_comp_act hq p] with ω h1 h2 h3
  rw [h1, h2, Pi.add_apply, h3]

end IsDominatedCocycle

/-! ### Linear functionals from their values on the lattice -/

/-- The linear functional `v ↦ a v₁ + c v₂`. -/
noncomputable def linearOfPair (a c : ℝ) : Plane →L[ℝ] ℝ :=
  a • EuclideanSpace.proj (0 : Fin 2) + c • EuclideanSpace.proj (1 : Fin 2)

theorem linearOfPair_apply (a c : ℝ) (v : Plane) : linearOfPair a c v = a * v 0 + c * v 1 := by
  simp [linearOfPair]

theorem linearOfPair_toPlane (a c : ℝ) (q : ℤ × ℤ) :
    linearOfPair a c (toPlane q) = a * q.1 + c * q.2 := by
  rw [linearOfPair_apply, Shape.toPlane_apply_zero, Shape.toPlane_apply_one]

theorem eq_linearOfPair (ρ : Plane →L[ℝ] ℝ) : ρ = linearOfPair (ρ Convex.e0) (ρ Convex.e1) := by
  ext v
  conv_lhs => rw [Convex.decomp v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, linearOfPair_apply]
  ring

/-- An additive function on `ℤ²` is determined by its values on the unit vectors. -/
theorem eq_of_additive {A : ℤ × ℤ → ℝ} (h : ∀ p q, A (p + q) = A p + A q) (q : ℤ × ℤ) :
    A q = A (1, 0) * q.1 + A (0, 1) * q.2 := by
  let φ : ℤ × ℤ →+ ℝ := AddMonoidHom.mk' A h
  have hq : q = q.1 • ((1 : ℤ), (0 : ℤ)) + q.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
  have h1 : φ q = q.1 • φ (1, 0) + q.2 • φ (0, 1) := by
    conv_lhs => rw [hq]
    rw [map_add, map_zsmul, map_zsmul]
  simp only [φ, AddMonoidHom.mk'_apply, zsmul_eq_mul] at h1
  rw [h1]
  ring

/-! ### Lemma `cshape` -/

/-- **The cocycle-shape lemma.** On a stationary extension of the A1 environment, a dominated additive
covariant cocycle `b` has a translation-invariant random linear functional `R` with
`b(0, z) = R(z) + o(|z|)` uniformly, `|R| ≤ μ` and `E R(q) = E b(0, q)`. -/
theorem cshape [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    (hE : IsStationaryExtension P Q τ π) (hb : IsDominatedCocycle Q τ π b) :
    ∃ R : Ω → Plane →L[ℝ] ℝ, (∀ v, Measurable fun ω => R ω v) ∧ (∀ z ω, R (τ z ω) = R ω) ∧
      (∀ᵐ ω ∂Q, AsympLinearTo (b ω 0) (R ω)) ∧ (∀ᵐ ω ∂Q, ∀ v, |R ω v| ≤ μ.1 v) ∧
      ∀ q : ℤ × ℤ, Integrable (fun ω => R ω (toPlane q)) Q ∧
        ∫ ω, R ω (toPlane q) ∂Q = ∫ ω, b ω 0 q ∂Q := by
  have := hE.isProbabilityMeasure
  set A : ℤ × ℤ → Ω → ℝ := fun q => Q[fun ω => b ω 0 q | invariantSigma τ] with hA
  have hAm : ∀ q, Measurable (A q) := fun q =>
    stronglyMeasurable_condExp.measurable.mono invariantSigma_le le_rfl
  have hAinv : ∀ q z ω, A q (τ z ω) = A q ω := fun q z ω =>
    congrFun (comp_eq_of_measurable_invariantSigma
      (stronglyMeasurable_condExp (m := invariantSigma τ)).measurable z) ω
  set R : Ω → Plane →L[ℝ] ℝ := fun ω => linearOfPair (A (1, 0) ω) (A (0, 1) ω) with hR
  have hlin : ∀ᵐ ω ∂Q, ∀ q, A q ω = R ω (toPlane q) := by
    have h : ∀ᵐ ω ∂Q, ∀ p q, A (p + q) ω = A p ω + A q ω :=
      ae_all_iff.2 fun p => ae_all_iff.2 fun q => hb.ae_condExp_add hP hE p q
    filter_upwards [h] with ω h q
    rw [hR, linearOfPair_toPlane, eq_of_additive (A := fun q => A q ω) h q]
  have hrad : ∀ᵐ ω ∂Q, ∀ q, Tendsto (fun n : ℕ => b ω 0 (n • q) / n) atTop (𝓝 (A q ω)) :=
    ae_all_iff.2 fun q => hb.ae_tendsto_div_condExp hP hμ hE q
  have hU := hE.ae_factor (ae_uniformShape_of_assumptionA1 hP hμ)
  have hbound : ∀ᵐ ω ∂Q, ∀ v, |R ω v| ≤ μ.1 v := by
    filter_upwards [hlin, hrad, hb.ae_abs_le, hU] with ω hl hr habs hu
    have hlat : ∀ q, |R ω (toPlane q)| ≤ μ.1 (toPlane q) := by
      intro q
      rw [← hl q]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨K, hK0, hK⟩ := hu (ε / (‖toPlane q‖ + 1)) (by positivity)
      have hεq : ε / (‖toPlane q‖ + 1) * ‖toPlane q‖ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (toPlane q)]
      have hle : ∀ n : ℕ, 1 ≤ n → |b ω 0 (n • q) / n| ≤ (μ.1 (toPlane q) + ε) + K / n := by
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 := habs 0 (n • q)
        have h2 := hK 0 (n • q)
        rw [Shape.toPlane_nsmul, toPlane_zero', sub_zero, norm_zero, zero_add, norm_smul,
          Real.norm_natCast, map_smul_eq_mul, Real.norm_natCast] at h2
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
    have h1 : R ω v ≤ μ.1 v := le_of_lattice_asymptotics μ (R ω) (fun ε hε =>
      Eventually.of_forall fun z => (le_abs_self _).trans ((hlat z).trans
        (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))))) v
    have h2 : (-R ω) v ≤ μ.1 v := le_of_lattice_asymptotics μ (-R ω) (fun ε hε =>
      Eventually.of_forall fun z => by
        show -(R ω (toPlane z)) ≤ _
        exact (neg_le_abs _).trans ((hlat z).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))))) v
    change -(R ω v) ≤ μ.1 v at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have hasym : ∀ᵐ ω ∂Q, AsympLinearTo (b ω 0) (R ω) := by
    obtain ⟨C, hC0, hC⟩ := Convex.exists_le_mul_norm μ.1
    filter_upwards [hlin, hrad, hb.ae_additive, hb.ae_abs_le, hU, hbound] with
      ω hl hr hadd habs hu hbd
    refine asympLinearTo_of_radial hC0 (fun v => (hbd v).trans (hC v)) (fun q => ?_)
      (fun ε hε => ?_)
    · rw [← hl q]; exact hr q
    · obtain ⟨K, hK0, hK⟩ := hu ε hε
      refine ⟨K, fun x y => ?_⟩
      have h1 : b ω 0 y - b ω 0 x = b ω x y := by rw [hadd 0 x y]; ring
      rw [h1]
      have h2 := habs x y
      have h3 := hK x y
      have h4 := hC (toPlane y - toPlane x)
      rw [abs_le] at h3
      linarith
  have hRm : ∀ v, Measurable fun ω => R ω v := fun v => by
    simp only [hR, linearOfPair_apply]
    exact ((hAm _).mul_const _).add ((hAm _).mul_const _)
  refine ⟨R, hRm, fun z ω => by simp only [hR, hAinv], hasym, hbound, fun q => ⟨?_, ?_⟩⟩
  · refine Integrable.of_bound (C := μ.1 (toPlane q)) (hRm _).aestronglyMeasurable ?_
    filter_upwards [hbound] with ω h
    rw [Real.norm_eq_abs]
    exact h _
  · rw [← integral_condExp (m := invariantSigma τ) (f := fun ω => b ω 0 q) invariantSigma_le]
    refine integral_congr_ae ?_
    filter_upwards [hlin] with ω h
    rw [← h q]

/-- **The cocycle-shape lemma, environment case**: for a cocycle that
is a measurable function of the environment, the functional is deterministic. -/
theorem cshape_env [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    {b : Config → ℤ × ℤ → ℤ × ℤ → ℝ} (hb : IsDominatedCocycle P envAct id b) :
    ∃ ρ : Plane →L[ℝ] ℝ, (∀ v, |ρ v| ≤ μ.1 v) ∧ (∀ᵐ ω ∂P, AsympLinearTo (b ω 0) ρ) ∧
      ∀ q : ℤ × ℤ, ρ (toPlane q) = ∫ ω, b ω 0 q ∂P := by
  obtain ⟨F, hF, hiid, -, -⟩ := id hP
  have hE := isStationaryExtension_self hiid
  obtain ⟨R, hRm, hRinv, hasym, hbd, hint⟩ := cshape hP hμ hE hb
  have hconst : ∀ v, ∃ c, ∀ᵐ ω ∂P, R ω v = c := fun v =>
    ae_eq_const_of_comp_ae_eq hiid (hRm v).aestronglyMeasurable (v := (1, 0)) (by decide)
      (ae_of_all _ fun ω => by rw [hRinv])
  obtain ⟨c₀, h₀⟩ := hconst Convex.e0
  obtain ⟨c₁, h₁⟩ := hconst Convex.e1
  set ρ := linearOfPair c₀ c₁ with hρ
  have hRρ : ∀ᵐ ω ∂P, R ω = ρ := by
    filter_upwards [h₀, h₁] with ω e0 e1
    rw [eq_linearOfPair (R ω), e0, e1]
  have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  refine ⟨ρ, fun v => ?_, ?_, fun q => ?_⟩
  · obtain ⟨ω, h1, h2⟩ := (hbd.and hRρ).exists
    rw [← h2]; exact h1 v
  · filter_upwards [hasym, hRρ] with ω h1 h2
    rwa [← h2]
  · rw [← (hint q).2, integral_congr_ae (g := fun _ => ρ (toPlane q))
      (by filter_upwards [hRρ] with ω h using by rw [h])]
    simp

end AhlbergHoffman.R418
