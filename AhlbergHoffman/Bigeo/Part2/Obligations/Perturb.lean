/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Bigeo.Part2.TripleLawAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.Bigeo.Part2.BigeoShiftAux
public import AhlbergHoffman.Bigeo.Part2.TripleShiftAux
public import AhlbergHoffman.Bigeo.Part2.SelectedAux
public import AhlbergHoffman.Bigeo.Part2.UnionAux
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux11
public import AhlbergHoffman.Bigeo.Part2.DivGainAux10
public import AhlbergHoffman.Bigeo.Part2.PosteriorAux4
public import AhlbergHoffman.Bigeo.Part2.Obligations.Budget
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part2.DistinctAux2
public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Bigeo.Part2.OrderExtAux4
public import AhlbergHoffman.Bigeo.Part2.SelectorAux13

/-!
# Shared-sample widening perturbations

The product law of the shared triples, the horizontal shift `τ_v` and its identities, the uniform change of
law, the conditional Bernoulli posterior, the measurable bigeodesic selector, the selected bigeodesic, the
divergent posterior gain and near raise, preservation in the union metric, and distinct labels at distinct
marked sites.

The fixed data are a `PertSetup` (`Core/Perturb`); their conditions (the data `D` of `Core/Omega` with
`IsCanonicalData` and the chart `J ∈ D.C`, so that `B(k)` and `E_{k,R}` are the events with `Ω₀ = D.Ω₀`;
`H₀ ≥ 1`, the usable thresholds, `η > 0` with `δ₀ ≤ p_a/2`, `n₀ ≥ 1`, the measurable selector) are
hypotheses here.
Marks and sites: the grid `Λ = {(m l, 0)}` is indexed by `m ∈ ℤ` (site `J.site (m * l)`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- **P2-08** (line 1448): for usable thresholds, the product law `P̃` of the shared triples exists. -/
theorem exists_tripleLaw (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA1 P)
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) :
    ∃ Q : Measure TripleConfig, IsProbabilityMeasure Q ∧ IsTripleLaw P b₀ Q :=
  ⟨Measure.infinitePi fun _ : Edge => tripleFactor P b₀,
    have := isProbabilityMeasure_tripleFactor hab; inferInstance,
    isTripleLaw_infinitePi hab⟩

/-- **Shift identities on the triple space**: for a horizontal lattice vector
`v = (v₁, 0)` of the chart, `ξ_e ∘ τ_v = ξ_{e+v}`, `X ∘ τ_v = θ_v X`, `Y^{k,R} ∘ τ_v = θ_v Y^{k+v,R}`,
`Y^{k,y,R} ∘ τ_v = θ_v Y^{k+v,y+v,R}`, `τ_v^{-1} E_{k,R} = E_{k+v,R}`, `p_k ∘ τ_v = p_{k+v} - v` and
`ρ_k ∘ τ_v = ρ_{k+v}` (pointwise). -/
theorem tripleShift_identities {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀)
    (P : Measure Config) (hS : IsCanonicalData P μ D₀ S.D) (v₁ k₁ y₁ : ℤ) (R : ℕ) (ω : TripleConfig) :
    (∀ e : Edge, S.ξ P e (tripleShift (S.J.site v₁) ω) ↔
      S.ξ P (Bridge.edgeShift (S.J.site v₁) e) ω) ∧
    baseEnv (tripleShift (S.J.site v₁) ω) = R418.envAct (S.J.site v₁) (baseEnv ω) ∧
    S.env P k₁ R (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.env P (k₁ + v₁) R ω) ∧
    S.unionEnv P k₁ y₁ R (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.unionEnv P (k₁ + v₁) (y₁ + v₁) R ω) ∧
    (tripleShift (S.J.site v₁) ω ∈ S.goodEvent P k₁ R ↔ ω ∈ S.goodEvent P (k₁ + v₁) R) ∧
    S.path P k₁ R (tripleShift (S.J.site v₁) ω) = (fun n => S.path P (k₁ + v₁) R ω n - S.J.site v₁) ∧
    S.label P k₁ R (tripleShift (S.J.site v₁) ω) = S.label P (k₁ + v₁) R ω := by
  have h01 := Bigeo.Part1.isBigeodesic_envAct_iff
  have h03 := Bigeo.Part1.busemannLinearTo_envAct_iff
  have hξ : ∀ e : Edge, S.ξ P e (tripleShift (S.J.site v₁) ω) ↔
      S.ξ P (Bridge.edgeShift (S.J.site v₁) e) ω := fun e => by
    unfold PertSetup.ξ baseEnv unifVar tripleShift
    rw [height_edgeShift]
  have hbase : baseEnv (tripleShift (S.J.site v₁) ω) = R418.envAct (S.J.site v₁) (baseEnv ω) := by
    funext e; rw [envAct_apply]; rfl
  have hX : S.Xhat P (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.Xhat P ω) := by
    funext e
    rw [envAct_apply]
    unfold PertSetup.Xhat
    by_cases h : S.ξ P e (tripleShift (S.J.site v₁) ω)
    · rw [ite_eq_left h, ite_eq_left ((hξ e).1 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hξ e).2 h'))]; rfl
  have henv : S.env P k₁ R (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.env P (k₁ + v₁) R ω) := by
    funext e
    rw [envAct_apply]
    unfold PertSetup.env
    by_cases h : e ∈ S.region k₁ R
    · rw [ite_eq_left h, ite_eq_left ((mem_region_edgeShift S v₁ k₁ R e).2 h), hX, envAct_apply]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((mem_region_edgeShift S v₁ k₁ R e).1 h')), hbase,
        envAct_apply]
  have hunion : S.unionEnv P k₁ y₁ R (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.unionEnv P (k₁ + v₁) (y₁ + v₁) R ω) := by
    funext e
    rw [envAct_apply]
    unfold PertSetup.unionEnv
    have hm : (Bridge.edgeShift (S.J.site v₁) e ∈ S.region (k₁ + v₁) R ∪ S.region (y₁ + v₁) R) ↔
        e ∈ S.region k₁ R ∪ S.region y₁ R := by
      simp only [mem_union, mem_region_edgeShift]
    by_cases h : e ∈ S.region k₁ R ∪ S.region y₁ R
    · rw [ite_eq_left h, ite_eq_left (hm.2 h), hX, envAct_apply]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hm.1 h')), hbase, envAct_apply]
  have hB := bigeoEvent_shift_eq h01 h03 hS.preimage_envAct_Ω₀ S.J S.DJ S.H₀
  have hsite : ∀ z : ℤ, S.J.site (z + v₁) = S.J.site z + S.J.site v₁ := fun z => S.J.site_add z v₁
  have hshift : ∀ (z : ℤ × ℤ) (η : Config), R418.envAct (S.J.site v₁) η ∈
      bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ z ↔ η ∈ bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (z + S.J.site v₁) := by
    intro z η
    rw [hB (z + S.J.site v₁), hB z]
    simp only [mem_preimage, envAct_envAct, add_comm]
  have hgood : tripleShift (S.J.site v₁) ω ∈ S.goodEvent P k₁ R ↔ ω ∈ S.goodEvent P (k₁ + v₁) R := by
    show S.env P k₁ R (tripleShift (S.J.site v₁) ω) ∈
        bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site k₁) ∩ usableFrom S.b₀ S.n₀ (S.J.site k₁) ↔
      S.env P (k₁ + v₁) R ω ∈
        bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site (k₁ + v₁)) ∩ usableFrom S.b₀ S.n₀ (S.J.site (k₁ + v₁))
    rw [henv, mem_inter_iff, mem_inter_iff, hshift, mem_usableFrom_envAct_iff, hsite]
  have hpath : S.path P k₁ R (tripleShift (S.J.site v₁) ω) =
      (fun n => S.path P (k₁ + v₁) R ω n - S.J.site v₁) := by
    funext n
    unfold PertSetup.path PertSetup.selAt
    rw [henv, hsite, envAct_envAct, add_comm (S.J.site v₁) (S.J.site k₁)]
    abel
  refine ⟨hξ, hbase, henv, hunion, hgood, hpath, ?_⟩
  unfold PertSetup.label PertSetup.labAt
  rw [henv, envAct_envAct, hsite, add_comm (S.J.site v₁) (S.J.site k₁)]

/-- **Covariant marks have equal marginals**: `τ_v` preserves `P̃`; consequently marks
on the grid `{(m l, 0)}` that are covariant (`m(k) ∘ τ_v = m(k + v)` almost surely) have equal marginals. -/
theorem tripleShift_measurePreserving (P : Measure Config) [IsProbabilityMeasure P]
    (_hP : AssumptionA1 P) {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (b₀ : ℝ≥0)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P b₀ Q) :
    (∀ v : ℤ × ℤ, MeasurePreserving (tripleShift v) Q Q) ∧
      ∀ (l : ℕ) (mark : ℤ → Set TripleConfig),
        (∀ m d : ℤ, tripleShift (J.site (d * l)) ⁻¹' mark m =ᵐ[Q] mark (m + d)) →
          ∀ m m' : ℤ, Q (mark m) = Q (mark m') :=
  ⟨fun v => measurePreserving_tripleShift hQ v, fun l mark hmark m m' => by
    have key : ∀ m d : ℤ, Q (mark (m + d)) = Q (mark m) := fun m d => by
      rw [← measure_congr (hmark m d), measure_preimage_tripleShift hQ]
    have h1 := key m (m' - m)
    rw [add_sub_cancel] at h1
    exact h1.symm⟩

/-- **A uniform change of law**: there is `C_TV`, depending only on the
chart, `H₀`, `p_a` and `p_b`, such that for every `η > 0` with `δ₀ ≤ p_a/2`, uniformly in `k` and `R`, the law
of `Y^{k,R}` is absolutely continuous with respect to `P` with density `L_{k,R}` satisfying
`E_P[L_{k,R}²] ≤ exp(C_TV η²)`, so that `|P̃(Y^{k,R} ∈ A) - P(A)| ≤ ½ √(exp(C_TV η²) - 1)` for every Borel `A`;
and every union environment `Y^{k,y,R}` has law absolutely continuous with respect to `P`. -/
theorem tv_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (H₀ : ℕ) (_hH₀ : 1 ≤ H₀)
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P b₀ Q) :
    ∃ C : ℝ, ∀ S : PertSetup μ D₀, S.J = J → S.H₀ = H₀ → S.a₀ = a₀ → S.b₀ = b₀ → 0 < S.η →
      S.δ 0 ≤ S.pa P / 2 →
      (∀ (k : ℤ) (R : ℕ), Q.map (S.env P k R) ≪ P ∧
        ∫⁻ ω, (Q.map (S.env P k R)).rnDeriv P ω ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp (C * S.η ^ 2)) ∧
        ∀ A : Set Config, MeasurableSet A →
          |(Q (S.env P k R ⁻¹' A)).toReal - (P A).toReal| ≤
            Real.sqrt (Real.exp (C * S.η ^ 2) - 1) / 2) ∧
      ∀ (k y : ℤ) (R : ℕ), Q.map (S.unionEnv P k y R) ≪ P := by
  exact tv_bound_main P hP J H₀ a₀ b₀ hab Q hQ

/-- **The conditional Bernoulli posterior**: conditionally on `Y^{k,R}`, the raise
indicators `ξ_e`, `e ∈ A_k(R)`, are independent Bernoulli variables with success probabilities
`θ_e(Y^{k,R}_e)`: for disjoint finite `I, O ⊆ A_k(R)` and Borel `A`,
`P̃(Y^{k,R} ∈ A, ξ = 1 on I, ξ = 0 on O) = E[1_{Y^{k,R} ∈ A} ∏_I θ_e ∏_O (1 - θ_e)]`. -/
theorem posterior (P : Measure Config) [IsProbabilityMeasure P] (_hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η) (hδ : S.δ 0 ≤ S.pa P / 2)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q) (k : ℤ) (R : ℕ) (I O : Finset Edge)
    (hI : ∀ e ∈ I, e ∈ S.region k R) (hO : ∀ e ∈ O, e ∈ S.region k R) (hIO : Disjoint I O)
    (A : Set Config) (hA : MeasurableSet A) :
    Q {ω | S.env P k R ω ∈ A ∧ (∀ e ∈ I, S.ξ P e ω) ∧ ∀ e ∈ O, ¬ S.ξ P e ω} =
      ∫⁻ ω in S.env P k R ⁻¹' A,
        (∏ e ∈ I, ENNReal.ofReal (S.postProb P e (S.env P k R ω e))) *
          ∏ e ∈ O, ENNReal.ofReal (1 - S.postProb P e (S.env P k R ω e)) ∂Q := by
  exact posterior_main P S hab hη hδ Q hQ k R I O hI hO hIO A hA

/-- **A measurable bigeodesic selector**: for the canonical data `S`, a
measurable bigeodesic selector on the event `B(0)` (`ω ∈ Ω₀`, a chart `J` of the family) with its upper
label exists. -/
theorem exists_selector (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (_hJ : J ∈ S.C) (H₀ : ℕ) :
    ∃ (sel : Config → ℤ → ℤ × ℤ) (lab : Config → Plane →L[ℝ] ℝ),
      IsSelector P S.Ω₀ J (S.DJ J) H₀ sel lab := by
  have h29 : ∀ J' : Chart μ D₀, ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y,
      ∀ ρp ∈ J'.arc, ∀ ρq ∈ J'.arc, BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq →
        J'.r ρp < J'.r ρq → DisjointTails p q ∧ ∀ᶠ N in Filter.atTop, J'.ArrivesLeft p q N :=
    fun J' => (Part1.disjointTails_of_r_lt P hP μ hμ D₀ J').mono fun ω h x y p hp q hq ρp hρp ρq hρq l1 l2 hlt =>
      h.1 x y p hp q hq ρp hρp ρq hρq l1 l2 hlt
  refine exists_selector_core hP hS J H₀ ?_ ?_ (Part1.injOn_r_upperDual μ J.F) (h29 J) ?_
    (ae_order_ext_of P hS.chartBase (fun p hp => Part1.existsUnique_isSupporting P hP μ hμ p hp) h29 J)
  · intro F hF
    obtain ⟨ξ, hm, hx⟩ := (Part1.exists_measurable_lexLeast hF).1
    exact ⟨ξ, hm, fun x hx' => (hx x hx').1⟩
  · refine Part1.ae_no_bigeodesic_end_in P hP μ hμ _ (hS.chartBase.1.union (S.DJ J).all_countable) ?_
    intro ρ hρ
    rcases hρ with hρ | hρ
    · exact hS.chartBase.2.1 ρ hρ
    · exact J.isSupporting_of_mem_arc ((S.DJ J).all_subset_arc hρ)
  · exact (Part1.ae_confined_sublinear P hP μ hμ D₀ J).mono fun ω h z => by
      obtain ⟨H, hH⟩ := h.1 z
      exact ⟨H, hH⟩

/-- **Shift covariance of `B(k)`**: `θ_k` carries the confined
bigeodesics through `0` of `θ_k ω` to the confined bigeodesics through `k` of `ω` (translation by `k`), so
`B(k) = θ_k^{-1} B(0)`, and `P(B(k)) = P(B(0))`. -/
theorem bigeoEvent_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : CanonicalData μ D₀) (hS : IsCanonicalData P μ D₀ S)
    (J : Chart μ D₀) (_hJ : J ∈ S.C) (H₀ : ℕ) (k : ℤ × ℤ) :
    (∀ (ω : Config) (g : ℤ → ℤ × ℤ), g ∈ confinedBigeodesics J (S.DJ J) H₀ (R418.envAct k ω) 0 ↔
      (fun n => g n + k) ∈ confinedBigeodesics J (S.DJ J) H₀ ω k) ∧
    bigeoEvent S.Ω₀ J (S.DJ J) H₀ k = R418.envAct k ⁻¹' bigeoEvent S.Ω₀ J (S.DJ J) H₀ 0 ∧
    P (bigeoEvent S.Ω₀ J (S.DJ J) H₀ k) = P (bigeoEvent S.Ω₀ J (S.DJ J) H₀ 0) := by
  have h01 := Bigeo.Part1.isBigeodesic_envAct_iff
  have h03 := Bigeo.Part1.busemannLinearTo_envAct_iff
  have h2 := bigeoEvent_shift_eq h01 h03 (hS.preimage_envAct_Ω₀) J (S.DJ J) H₀ k
  exact ⟨fun ω g => confinedBigeodesics_shift h01 h03 J (S.DJ J) H₀ k ω g, h2,
    h2 ▸ measure_envAct_preimage P hP k _⟩

/-- **The translated selection**: for a measurable selector on
`B(0)`, almost surely on `B(k)` the translated selection `𝗽_k(ω) = k + 𝗽₀(θ_k ω)` is a confined bigeodesic of
`ω` through `k` and `𝛒_k(ω) = 𝛒₀(θ_k ω)` is its upper label. -/
theorem selAt_mem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀) (hS : IsCanonicalData P μ D₀ S.D)
    (hJ : S.J ∈ S.D.C) (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab) (k : ℤ × ℤ) :
    ∀ᵐ ω ∂P, ω ∈ bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ k →
      S.selAt k ω ∈ confinedBigeodesics S.J S.DJ S.H₀ ω k ∧
        BusemannLinearTo ω (upperArm (S.selAt k ω)) (S.labAt k ω) := by
  have h01 := Bigeo.Part1.isBigeodesic_envAct_iff
  have h03 := Bigeo.Part1.busemannLinearTo_envAct_iff
  obtain ⟨F, hF, hiid, -, -⟩ := id hP
  have hae := (Shape.measurePreserving_shift hiid k).quasiMeasurePreserving.ae hsel.2.2
  filter_upwards [hae] with ω hω hB
  have hB0 : R418.envAct k ω ∈ bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ 0 := by
    have := (bigeoEvent_shift P hP S.D hS S.J hJ S.H₀ k).2.1
    have hB' : ω ∈ bigeoEvent S.D.Ω₀ S.J (S.D.DJ S.J) S.H₀ k := hB
    rw [this] at hB'
    exact hB'
  obtain ⟨h1, h2⟩ := hω hB0
  have hfun : S.selAt k ω = fun n => S.sel (R418.envAct k ω) n + k := by
    funext n; exact add_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact (confinedBigeodesics_shift h01 h03 S.J S.DJ S.H₀ k ω _).1 h1
  · have : upperArm (S.selAt k ω) = fun n => upperArm (S.sel (R418.envAct k ω)) n + k := by
      rw [hfun]; rfl
    rw [this]; exact (h03 ω k _ _).1 h2

/-- **The selected bigeodesic in the raised environment**: almost surely, for every site `k = (k₁, 0)` and
`R ≥ 1`, on `E_{k,R}`: `p_k` is a confined bigeodesic of `Y^{k,R}` through `k` with upper label
`ρ_k ∈ J \ D_J`; every edge of `p_k` with `h(e) ≤ R` lies in `A_k(R)`; the first `R` upper-arm edges are
distinct, the `(n+1)`-st has height at most `n + 1`, and they lie in `A_k(R)`; and for `n₀ ≤ d ≤ R` at least
`d/2` of the first `d` upper-arm edges are weight-usable in `Y^{k,R}`. -/
theorem selected_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀) (hS : IsCanonicalData P μ D₀ S.D)
    (hJ : S.J ∈ S.D.C) (hH₀ : 1 ≤ S.H₀) (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q) :
    ∀ᵐ ω ∂Q, ∀ (k : ℤ) (R : ℕ), 1 ≤ R → ω ∈ S.goodEvent P k R →
      S.path P k R ω ∈ confinedBigeodesics S.J S.DJ S.H₀ (S.env P k R ω) (S.J.site k) ∧
      BusemannLinearTo (S.env P k R ω) (upperArm (S.path P k R ω)) (S.label P k R ω) ∧
      S.label P k R ω ∈ S.J.arc \ S.DJ.all ∧
      (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(S.path P k R ω n, S.path P k R ω (n + 1)) →
        S.height e ≤ R → e ∈ S.region k R) ∧
      (segEdges (upperArm (S.path P k R ω)) R).ncard = R ∧
      (∀ (n : ℕ) (e : Edge), n < R →
        (e : Sym2 (ℤ × ℤ)) = s(upperArm (S.path P k R ω) n, upperArm (S.path P k R ω) (n + 1)) →
          S.height e ≤ n + 1 ∧ e ∈ S.region k R) ∧
      ∀ d : ℕ, S.n₀ ≤ d → d ≤ R →
        d ≤ 2 * {e | e ∈ segEdges (upperArm (S.path P k R ω)) d ∧ S.b₀ ≤ S.env P k R ω e}.ncard := by
  obtain ⟨C, hC⟩ := tv_bound P hP S.J S.H₀ hH₀ S.a₀ S.b₀ hab Q hQ
  have hac : ∀ (k : ℤ) (R : ℕ), Q.map (S.env P k R) ≪ P := fun k R =>
    ((hC S rfl rfl rfl rfl hη hδ).1 k R).1
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro R
  have hq : ∀ᵐ ω ∂Q, S.env P k R ω ∈ bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site k) →
      S.selAt (S.J.site k) (S.env P k R ω) ∈ confinedBigeodesics S.J S.DJ S.H₀ (S.env P k R ω)
        (S.J.site k) ∧
      BusemannLinearTo (S.env P k R ω) (upperArm (S.selAt (S.J.site k) (S.env P k R ω)))
        (S.labAt (S.J.site k) (S.env P k R ω)) :=
    ae_of_ae_map (S.measurable_env P k R).aemeasurable
      ((hac k R).ae_le (selAt_mem P hP S hS hJ hsel (S.J.site k)))
  filter_upwards [hq] with ω hω hR hgood
  obtain ⟨hB, hU⟩ := hgood
  obtain ⟨hCB, hBL⟩ := hω hB
  have hCB' := hCB
  obtain ⟨hinj, hbg, hg0, -, -, ρ', hρ', hBL'⟩ := hCB'
  have hlab : S.labAt (S.J.site k) (S.env P k R ω) = ρ' := busemannLinearTo_unique hBL hBL'
  have hadj := adj_upperArm hbg
  have hinj' : Function.Injective (upperArm (S.selAt (S.J.site k) (S.env P k R ω))) := by
    intro a b h
    exact_mod_cast hinj h
  have hx0 : S.J.x2 (upperArm (S.selAt (S.J.site k) (S.env P k R ω)) 0) = 0 := by
    have : upperArm (S.selAt (S.J.site k) (S.env P k R ω)) 0 = S.J.site k := by
      simpa [upperArm] using hg0
    rw [this, S.J.x2_site]
  refine ⟨hCB, hBL, ?_, ?_, ?_, ?_, ?_⟩
  · show S.labAt (S.J.site k) (S.env P k R ω) ∈ S.J.arc \ S.DJ.all
    rw [hlab]; exact hρ'
  · intro n e he hh
    exact mem_region_of_cone S he (cone_bound S.J S.DJ S.H₀ hCB n) (cone_bound S.J S.DJ S.H₀ hCB (n + 1)) hh
  · exact ncard_segEdges hinj' hadj R
  · intro n e hn he
    have h1 := abs_x2_le S.J hadj hx0 n
    have h2 := abs_x2_le S.J hadj hx0 (n + 1)
    have hh : S.height e ≤ n + 1 :=
      height_le_of_abs_x2_le S he (h1.trans (by push_cast; omega)) h2
    exact ⟨hh, mem_region_of_cone S he (cone_bound S.J S.DJ S.H₀ hCB n)
      (cone_bound S.J S.DJ S.H₀ hCB ((n + 1 : ℕ) : ℤ)) (hh.trans hn)⟩
  · intro d hd _
    have : upperArm (S.selAt (S.J.site k) (S.env P k R ω)) 0 = S.J.site k := by
      simpa [upperArm] using hg0
    rw [← this] at hU
    exact usable_arm hinj' hadj hU hd

/-- **Divergent posterior gain and a near raise**: there is a deterministic `R₀ ≥ n₀` (independent of `M`)
such that for every integer `M ≥ 1` there is `R(M) ≥ R₀` for which, on `E_{k,R(M)}` and conditionally on
`Y^{k,R(M)}`, with probability at least `3/4` the selected upper arm has `ξ_e = 1` on one of its first `R₀`
edges and total gain at least `M` along its first `R(M)` edges: for every site and every Borel `A`,
`P̃(Y^{k,R} ∈ A, J_M(k) = 1) ≥ (3/4) P̃(Y^{k,R} ∈ A, E_{k,R})`. -/
theorem div_gain (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀) (hS : IsCanonicalData P μ D₀ S.D)
    (hJ : S.J ∈ S.D.C) (hH₀ : 1 ≤ S.H₀) (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (hn₀ : 1 ≤ S.n₀) (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab)
    (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q) :
    ∃ R₀ : ℕ, S.n₀ ≤ R₀ ∧ ∀ M : ℕ, 1 ≤ M → ∃ R : ℕ, R₀ ≤ R ∧
      ∀ (k : ℤ) (A : Set Config), MeasurableSet A →
        (3 / 4 : ℝ≥0∞) * Q (S.env P k R ⁻¹' A ∩ S.goodEvent P k R) ≤
          Q (S.env P k R ⁻¹' A ∩ {ω | S.gainMark P R₀ R M k ω}) := by
  have := isProbabilityMeasure_of_isTripleLaw hab hQ
  exact div_gain_assembly S P hη hab.1 hn₀ hS.measurableSet_Ω₀ Q
    (fun k R I O hI hO hIO A hA => posterior P hP S hab hη hδ Q hQ k R I O hI hO hIO A hA)
    hsel.1 (ae_le_raiseVar P S.b₀ Q hQ) (selected_bigeodesic P hP S hS hJ hH₀ hab hη hδ hsel Q hQ)

/-- **Preservation in the union environment**: let `l > R₀ + 1 + (R₀ + H₀)/s_J`.
Almost surely, for all `R ≥ R₀`, `M` and distinct grid sites `k = (m l, 0)`, `y = (m' l, 0)` with
`J_M(k) = J_M(y) = 1`: in the union environment `Y^{k,y,R}` both `p_k` and `p_y` remain bigeodesics, with the
edge weights of `Y^{k,R}` (resp. `Y^{y,R}`) on their edges and the labels `ρ_k`, `ρ_y`; and every raised edge
among the first `R₀` upper-arm edges of `p_y` lies outside `A_k(R)`, so that its weight in `Y^{k,y,R}` exceeds
its weight in `Y^{k,R}` by at least `b₀ - a₀`. -/
theorem union_preserves (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀) (hS : IsCanonicalData P μ D₀ S.D)
    (hJ : S.J ∈ S.D.C) (hH₀ : 1 ≤ S.H₀) (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η)
    (hδ : S.δ 0 ≤ S.pa P / 2) (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q) (R₀ l : ℕ) (hl : (R₀ : ℝ) + 1 + (R₀ + S.H₀) / S.J.s < l) :
    ∀ᵐ ω ∂Q, ∀ (R M : ℕ) (m m' : ℤ), m ≠ m' → R₀ ≤ R →
      S.gainMark P R₀ R M (m * l) ω → S.gainMark P R₀ R M (m' * l) ω →
      IsBigeodesic (S.unionEnv P (m * l) (m' * l) R ω) (S.path P (m * l) R ω) ∧
      IsBigeodesic (S.unionEnv P (m * l) (m' * l) R ω) (S.path P (m' * l) R ω) ∧
      (∀ (n : ℤ) (e : Edge),
        (e : Sym2 (ℤ × ℤ)) = s(S.path P (m * l) R ω n, S.path P (m * l) R ω (n + 1)) →
          S.unionEnv P (m * l) (m' * l) R ω e = S.env P (m * l) R ω e) ∧
      (∀ (n : ℤ) (e : Edge),
        (e : Sym2 (ℤ × ℤ)) = s(S.path P (m' * l) R ω n, S.path P (m' * l) R ω (n + 1)) →
          S.unionEnv P (m * l) (m' * l) R ω e = S.env P (m' * l) R ω e) ∧
      BusemannLinearTo (S.unionEnv P (m * l) (m' * l) R ω) (upperArm (S.path P (m * l) R ω))
        (S.label P (m * l) R ω) ∧
      BusemannLinearTo (S.unionEnv P (m * l) (m' * l) R ω) (upperArm (S.path P (m' * l) R ω))
        (S.label P (m' * l) R ω) ∧
      ∀ e ∈ segEdges (upperArm (S.path P (m' * l) R ω)) R₀, S.ξ P e ω →
        e ∉ S.region (m * l) R ∧
          ((S.b₀ : ℝ) - S.a₀ ≤ (S.unionEnv P (m * l) (m' * l) R ω e : ℝ) - S.env P (m * l) R ω e) := by
  have h16 := selected_bigeodesic P hP S hS hJ hH₀ hab hη hδ hsel Q hQ
  have h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e| :=
    fun ω ω' F hF x y => Part1.abs_passageTime_sub_le_of_finite ω ω' F hF x y
  have h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℤ → ℤ × ℤ, IsBigeodesic ω g →
      (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) →
        IsBigeodesic ω' g :=
    fun ω ω' hle g hg hed => (Part1.isGeodesic_of_le_of_eq_on ω ω' hle).2.2 g hg hed
  filter_upwards [h16, ae_le_raiseVar P S.b₀ Q hQ] with ω hω hz
  intro R M m m' hne hR hmk hmy
  have hbase : ∀ e, baseEnv ω e ≤ S.Xhat P ω e := by
    intro e
    classical
    by_cases hξ : S.ξ P e ω
    · have : S.Xhat P ω e = raiseVar ω e := by simp [PertSetup.Xhat, hξ]
      rw [this]
      exact (hξ.1.trans hab.1.le).trans (hz e)
    · have : S.Xhat P ω e = baseEnv ω e := by simp [PertSetup.Xhat, hξ]
      rw [this]
  have hR1 : 1 ≤ R := by
    obtain ⟨e, ⟨n, hn, -⟩, -⟩ := hmk.2.1
    omega
  obtain ⟨hCBk, hBLk, -, hregk, -, hstk, -⟩ := hω (m * l) R hR1 hmk.1
  obtain ⟨hCBy, hBLy, -, hregy, -, hsty, -⟩ := hω (m' * l) R hR1 hmy.1
  obtain ⟨e1, b1, l1⟩ := union_survive h05 h07 S P ω hbase (m * l) (m' * l) R hCBk.2.1 hregk hBLk
  obtain ⟨e2, b2, l2⟩ := union_survive h05 h07 S P ω hbase (m' * l) (m * l) R hCBy.2.1 hregy hBLy
  rw [unionEnv_comm S P (m' * l) (m * l) R ω] at e2 b2 l2
  refine ⟨b1, b2, e1, e2, l1, l2, ?_⟩
  intro e ⟨n, hn, he⟩ hξ
  have hnR : n < R := by omega
  obtain ⟨hh, hreg⟩ := hsty n e hnR he
  have hadj := adj_upperArm hCBy.2.1 
  have hx0 : S.J.x1 (upperArm (S.path P (m' * l) R ω) 0) = m' * l := by
    have : upperArm (S.path P (m' * l) R ω) 0 = S.J.site (m' * l) := by
      simpa [upperArm] using hCBy.2.2.1
    rw [this, S.J.x1_site]
  have hxn := abs_x1_le S.J hadj hx0 n
  have hnot : e ∉ S.region (m * l) R := by
    intro hk
    have hw : upperArm (S.path P (m' * l) R ω) n ∈ (e : Sym2 (ℤ × ℤ)) := by
      rw [he]; exact Sym2.mem_mk_left _ _
    have h1 := hk.2 _ hw
    have hs := S.J.s_pos
    have hd : (1 : ℤ) ≤ |m' - m| := Int.one_le_abs (sub_ne_zero.2 hne.symm)
    have hd' : (1 : ℝ) ≤ |((m' : ℝ) - m)| := by exact_mod_cast hd
    have hlow : (l : ℝ) ≤ |((m' * l : ℤ) : ℝ) - ((m * l : ℤ) : ℝ)| := by
      have : ((m' * l : ℤ) : ℝ) - ((m * l : ℤ) : ℝ) = ((m' : ℝ) - m) * l := by push_cast; ring
      rw [this, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (l : ℝ) from Nat.cast_nonneg l)]
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    have hxn' : |((S.J.x1 (upperArm (S.path P (m' * l) R ω) n) : ℤ) : ℝ) - ((m' * l : ℤ) : ℝ)| ≤ n := by
      exact_mod_cast hxn
    have htri := abs_sub_le (((m' * l : ℤ)) : ℝ)
      (((S.J.x1 (upperArm (S.path P (m' * l) R ω) n) : ℤ)) : ℝ) ((m * l : ℤ) : ℝ)
    rw [abs_sub_comm (((m' * l : ℤ)) : ℝ) (((S.J.x1 (upperArm (S.path P (m' * l) R ω) n) : ℤ)) : ℝ)] at htri
    have hhR : (S.height e : ℝ) ≤ R₀ := by exact_mod_cast hh.trans (by omega)
    have : (S.height e + S.H₀ : ℝ) / S.J.s ≤ (R₀ + S.H₀) / S.J.s := by gcongr
    have hnR₀ : (n : ℝ) ≤ R₀ := by exact_mod_cast hn.le
    linarith
  refine ⟨hnot, ?_⟩
  have hU : S.unionEnv P (m * l) (m' * l) R ω e = S.Xhat P ω e := by
    classical
    simp [PertSetup.unionEnv, hreg]
  have hX : S.Xhat P ω e = raiseVar ω e := by
    classical
    simp [PertSetup.Xhat, hξ]
  have hE : S.env P (m * l) R ω e = baseEnv ω e := S.env_of_not_mem P hnot
  rw [hU, hX, hE]
  have h1 : S.b₀ ≤ raiseVar ω e := hz e
  have h2 : baseEnv ω e ≤ S.a₀ := hξ.1
  have h1' : (S.b₀ : ℝ) ≤ raiseVar ω e := by exact_mod_cast h1
  have h2' : (baseEnv ω e : ℝ) ≤ S.a₀ := by exact_mod_cast h2
  linarith

/-- **Distinct labels at distinct marked sites**: with `l > R₀ + 1 + (R₀ + H₀)/s_J`, almost surely, for all
`R ≥ R₀`, `M` and distinct grid sites `k, y` with `J_M(k) = J_M(y) = 1`, the labels differ: `ρ_k ≠ ρ_y`. -/
theorem distinct_labels (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : PertSetup μ D₀)
    (hS : IsCanonicalData P μ D₀ S.D) (hJ : S.J ∈ S.D.C) (hH₀ : 1 ≤ S.H₀)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀) (hη : 0 < S.η) (hδ : S.δ 0 ≤ S.pa P / 2)
    (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab)
    (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q) (R₀ l : ℕ)
    (hl : (R₀ : ℝ) + 1 + (R₀ + S.H₀) / S.J.s < l) :
    ∀ᵐ ω ∂Q, ∀ (R M : ℕ) (m m' : ℤ), m ≠ m' → R₀ ≤ R →
      S.gainMark P R₀ R M (m * l) ω → S.gainMark P R₀ R M (m' * l) ω →
        S.label P (m * l) R ω ≠ S.label P (m' * l) R ω := by
  have h18 := union_preserves P hP S hS hJ hH₀ hab hη hδ hsel Q hQ R₀ l hl
  have h16 := selected_bigeodesic P hP S hS hJ hH₀ hab hη hδ hsel Q hQ
  obtain ⟨C, hC⟩ := tv_bound P hP S.J S.H₀ hH₀ S.a₀ S.b₀ hab Q hQ
  have hac : ∀ (k y : ℤ) (R : ℕ), Q.map (S.unionEnv P k y R) ≪ P := fun k y R =>
    (hC S rfl rfl rfl rfl hη hδ).2 k y R
  have h07 := ae_common_busemann P hP μ hμ D₀ hS.chartBase S.J
  have h07Q : ∀ᵐ ω ∂Q, ∀ (k y : ℤ) (R : ℕ),
      ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic (S.unionEnv P k y R ω) p →
        Function.Injective q → IsBigeodesic (S.unionEnv P k y R ω) q → ∀ ρ ∈ S.J.arc,
        BusemannLinearTo (S.unionEnv P k y R ω) (upperArm p) ρ →
        BusemannLinearTo (S.unionEnv P k y R ω) (upperArm q) ρ →
        (∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann (S.unionEnv P k y R ω) (upperArm p) B →
          IsBusemann (S.unionEnv P k y R ω) (upperArm q) B' → B = B') ∧
        ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann (S.unionEnv P k y R ω) (lowerArm p) B →
          IsBusemann (S.unionEnv P k y R ω) (lowerArm q) B' → B = B' := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro y
    rw [ae_all_iff]; intro R
    exact ae_of_ae_map (S.measurable_unionEnv P k y R).aemeasurable ((hac k y R).ae_le h07)
  filter_upwards [h18, h16, h07Q, ae_le_raiseVar P S.b₀ Q hQ] with ω h18 h16 h07 hz
  intro R M m m' hne hR hmk hmy hlab
  have hbase : ∀ e, baseEnv ω e ≤ S.Xhat P ω e := by
    intro e
    classical
    by_cases hξ : S.ξ P e ω
    · have : S.Xhat P ω e = raiseVar ω e := by simp [PertSetup.Xhat, hξ]
      rw [this]
      exact (hξ.1.trans hab.1.le).trans (hz e)
    · have : S.Xhat P ω e = baseEnv ω e := by simp [PertSetup.Xhat, hξ]
      rw [this]
  have hR1 : 1 ≤ R := by
    obtain ⟨e, ⟨n, hn, -⟩, -⟩ := hmk.2.1
    omega
  obtain ⟨b1, b2, e1, e2, l1, l2, hrz⟩ := h18 R M m m' hne hR hmk hmy
  obtain ⟨hCBk, hBLk, hlk, -⟩ := h16 (m * l) R hR1 hmk.1
  obtain ⟨hCBy, hBLy, hly, -⟩ := h16 (m' * l) R hR1 hmy.1
  obtain ⟨hinjk, hbk, -⟩ := hCBk
  obtain ⟨hinjy, hby, -⟩ := hCBy
  have hcom := h07 (m * l) (m' * l) R (S.path P (m * l) R ω) (S.path P (m' * l) R ω) hinjk b1 hinjy b2
    (S.label P (m * l) R ω) hlk.1 l1 (by rw [hlab]; exact l2)
  obtain ⟨e, hes, hξ⟩ := hmy.2.1
  obtain ⟨hnot, hdiff⟩ := hrz e hes hξ
  obtain ⟨n, -, hen⟩ := hes
  have hab0 : (0 : ℝ) < (S.b₀ : ℝ) - S.a₀ := by
    have := hab.1
    have h' : (S.a₀ : ℝ) < S.b₀ := by exact_mod_cast this
    linarith
  refine distinct_core (fun ω g hg Bp Bm hBp hBm w => Part1.busemann_add_le_zero ω g hg Bp Bm hBp hBm w)
    (fun ω g hg => (Part1.label_neg_and_basepoint ω g hg).2) (S.unionEnv P (m * l) (m' * l) R ω)
    (S.env P (m * l) R ω) (env_le_unionEnv S P ω hbase (m * l) (m' * l) R) hbk b1 b2
    (fun n e he => e1 n e he) hcom.1 hcom.2 n e (by simpa [upperArm] using hen) _ hab0 ?_
  linarith

end AhlbergHoffman.Bigeo.Part2
