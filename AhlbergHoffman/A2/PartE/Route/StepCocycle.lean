/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.PartE.Route.HitCovariant
public import AhlbergHoffman.A2.PartE.Route.HitLineUnique
public import AhlbergHoffman.A2.PartE.Route.LineCore
public import AhlbergHoffman.A2.PartE.Route.RecordY0
public import AhlbergHoffman.A2.PartE.Route.SigmaMeasure
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# The exact cocycle of the step cocycle and the record returns

* `stepCoc_dist_add`: the deterministic core of the cocycle identity; along one injective oriented line the signed step distances
  add, and a translate of the line by `-z` has the same step distances;
* `stepCocycle_add_route_of_h172`: `K_U^{(i+j)}(χ) = K_U^{(i)}(χ) + K_U^{(j)}(S_U^i χ)` at `P_σ`-almost every
  `χ ∈ U`; the input is the cocycle `n_{i+j}(χ) = n_i(χ) + n_j(S_U^i χ)` of the return times (`h172`);
* `stepCoc_exists_last_min`, `stepCoc_exists_record_right`, `stepCoc_exists_record_left`: a function `f : ℤ → ℤ`
  with `f(m) → ±∞` as `m → ±∞` has arbitrarily late and arbitrarily early record indices (`f n < f k` for `k > n`),
  and `stepCoc_frequently_mem_of_cocycle` is the pure logic of the record-return lemma at one point;
* `stepCoc_measurableSet_crossSection`, `stepCoc_measure_crossSection_pos`: `U` is Borel and has positive
  measure (Poincaré recurrence of `S` and `S⁻¹` for the invariant probability measure `P_σ`);
* `recordSet_recurrent_route_of_h172_h171_h178_hback`: the `S_U`-orbit and the `S_U⁻¹`-orbit of almost every
  `χ ∈ U` visit `Ũ` infinitely often, and `P_σ(Ũ) > 0`; the inputs are the two-sided return times, the properties of the first-return map `S_U`, the divergence of `K_U^{(m)}` and the
  backward iterate formula `(S_U⁻¹)^m χ = S^{n_{-m}(χ)} χ`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The deterministic core of the cocycle identity: if `ℓ` is an injective oriented line of `ξ` through `ℓ a₀`, `ℓ b`, `ℓ c`, and
`ξ'` has the translated arrows (`lineField ξ' (ℓ k - z) = lineField ξ (ℓ k)`), then the step distance from `ℓ a₀`
to `ℓ c` along `ξ` is the step distance from `ℓ a₀` to `ℓ b` along `ξ` plus that from `ℓ b - z` to `ℓ c - z`
along `ξ'`. -/
theorem stepCoc_dist_add (D : VarData) (G : ContourField) (σ : Bool) (ξ ξ' : CrossState D) (z : Vertex)
    {ℓ : ℤ → Vertex} (hℓ : Function.Injective ℓ) (hs : ∀ k : ℤ, ℓ (k + 1) = lineSucc D G ξ σ (ℓ k))
    (hcov : ∀ k : ℤ, lineField D G σ ξ' (ℓ k - z) = lineField D G σ ξ (ℓ k)) (a₀ b c : ℤ) :
    stepDist (lineField D G σ ξ) (ℓ a₀) (ℓ c) =
      stepDist (lineField D G σ ξ) (ℓ a₀) (ℓ b) +
        stepDist (lineField D G σ ξ') (ℓ b - z) (ℓ c - z) := by
  rw [stepDist_lineField_translate D G σ ξ ξ' z hℓ hs hcov b c,
    stepDist_lineField_eq_route D G σ ξ hℓ hs a₀ c, stepDist_lineField_eq_route D G σ ξ hℓ hs a₀ b,
    stepDist_lineField_eq_route D G σ ξ hℓ hs b c]
  ring

/-- The exact cocycle identity for the step cocycle (`stepCocycle_add`), with the cocycle
`n_{i+j}(χ) = n_i(χ) + n_j(S_U^i χ)` of the return times as the hypothesis `h172`. -/
theorem stepCocycle_add_route_of_h172 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ)
    (h172 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
        (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
        (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
        (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
        ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
          returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j) :
    ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∀ i j : ℤ,
      stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (i + j) = stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ i + stepCocycle D G Gm Ga Gb Ω u σ R₀ (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j := by
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have hac : sigmaMeasure D G P Gm Ga Gb Ω u σ ≪ plusMeasure P D Ω u :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hsig : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ :=
    (measure_eq_zero_iff_ae_notMem.1 hprob.2.1).mono fun ξ h => by simpa using h
  obtain ⟨-, -, h169⟩ := measurable_y0_wPos_route P hP hab hGa hGb hD hG hΩ hμ hu σ
  have hL := lineField_crossIter_route P hP hD hΩ u σ
  filter_upwards [hsig, hac.ae_le h169, hac.ae_le hL, h172] with ξ hξ h1 h2 h3 hU i j
  obtain ⟨ℓ, hinj, hs, hrange⟩ :=
    exists_line_of_mem_sigmaSet_route P hΩ hu σ hξ
  have hmem : ∀ k : ℤ, ℓ k ∈ hitSet D G ξ σ := fun k => hrange ▸ ⟨k, rfl⟩
  have hw : ∀ n : ℤ, ∃ c : ℤ, ℓ c = wPos D G σ ξ n := fun n => by
    have h := (h1 hξ n 0).1
    rw [← hrange] at h
    exact h
  have hcoc := (h3 hU).2.2.2.2.2 i j
  obtain ⟨a₀, ha₀⟩ := hw 0
  obtain ⟨b, hb⟩ := hw (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i)
  obtain ⟨c, hc⟩ := hw (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j))
  have e1 := (h1 hξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) 0).2
  have e2 := (h1 hξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i)
    (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)
      (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j)).2
  rw [← hcoc] at e2
  rw [add_zero] at e1
  have hw0 : wPos D G σ (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) 0 =
      ℓ b - zPos D ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) := by
    rw [hb, e1]; abel
  have hwj : wPos D G σ (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ)
      (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)
        (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j) =
      ℓ c - zPos D ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) := by
    rw [hc, e2]; abel
  have hcov := h2 (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i)
  simp only [stepCocycle]
  rw [hw0, hwj, ← ha₀, ← hb, ← hc]
  exact stepCoc_dist_add D G σ ξ _ _ hinj hs (fun k => hcov (ℓ k) (hmem k)) a₀ b c

/-- For every `N`, a function `f : ℤ → ℤ` tending to `+∞` along `ℕ` has a last minimizer `n ≥ N` over `[N, ∞)`:
`f n ≤ f k` for `k ≥ N` and `f n < f k` for `k > n`. -/
theorem stepCoc_exists_last_min (f : ℤ → ℤ) (hf : Tendsto (fun m : ℕ => f m) atTop atTop) (N : ℤ) :
    ∃ n : ℤ, N ≤ n ∧ ∀ k : ℤ, N ≤ k → f n ≤ f k ∧ (n < k → f n < f k) := by
  classical
  obtain ⟨K, hNK, hK⟩ : ∃ K : ℤ, N ≤ K ∧ ∀ k : ℤ, K ≤ k → f N < f k := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hf.eventually_gt_atTop (f N))
    refine ⟨max N M, le_max_left _ _, fun k hk => ?_⟩
    have hk0 : (0 : ℤ) ≤ k := by omega
    have h := hM k.toNat (by omega)
    rwa [Int.toNat_of_nonneg hk0] at h
  obtain ⟨m₀, hm₀mem, hm₀⟩ :=
    (Finset.Icc N K).exists_min_image f ⟨N, Finset.mem_Icc.2 ⟨le_rfl, hNK⟩⟩
  have hmin : ∀ k : ℤ, N ≤ k → f m₀ ≤ f k := by
    intro k hk
    by_cases hkK : k ≤ K
    · exact hm₀ k (Finset.mem_Icc.2 ⟨hk, hkK⟩)
    · have h1 := hK k (by omega)
      have h2 := hm₀ N (Finset.mem_Icc.2 ⟨le_rfl, hNK⟩)
      omega
  obtain ⟨n, ⟨hnN, hnmin⟩, hnmax⟩ := Int.exists_greatest_of_bdd
    (P := fun m : ℤ => N ≤ m ∧ ∀ k : ℤ, N ≤ k → f m ≤ f k)
    ⟨K, fun m hm => by
      by_contra hlt
      have h1 := hK m (by omega)
      have h2 := hm.2 N le_rfl
      omega⟩
    ⟨m₀, (Finset.mem_Icc.1 hm₀mem).1, hmin⟩
  refine ⟨n, hnN, fun k hk => ⟨hnmin k hk, fun hlt => ?_⟩⟩
  refine lt_of_le_of_ne (hnmin k hk) fun heq => ?_
  have hkn : k ≤ n := hnmax k ⟨hk, fun j hj => heq ▸ hnmin j hj⟩
  omega

/-- A function `f : ℤ → ℤ` with `f(m) → +∞` has record indices `m ≥ M`: `f m < f k` for every `k > m`. -/
theorem stepCoc_exists_record_right (f : ℤ → ℤ) (hf : Tendsto (fun m : ℕ => f m) atTop atTop) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ ∀ k : ℤ, (m : ℤ) < k → f m < f k := by
  obtain ⟨n, hn, h⟩ := stepCoc_exists_last_min f hf M
  have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  refine ⟨n.toNat, by omega, fun k hk => ?_⟩
  rw [hn'] at hk ⊢
  exact (h k (by omega)).2 hk

/-- A function `f : ℤ → ℤ` with `f(m) → +∞` as `m → +∞` and `f(-m) → -∞` as `m → +∞` has record indices `-m` with
`m ≥ M`: `f (-m) < f k` for every `k > -m`. -/
theorem stepCoc_exists_record_left (f : ℤ → ℤ) (hf : Tendsto (fun m : ℕ => f m) atTop atTop)
    (hf' : Tendsto (fun m : ℕ => f (-(m : ℤ))) atTop atBot) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ ∀ k : ℤ, -(m : ℤ) < k → f (-(m : ℤ)) < f k := by
  obtain ⟨n₀, hn₀, h₀⟩ := stepCoc_exists_last_min f hf (-(M : ℤ))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hf'.eventually_lt_atBot (f n₀))
  obtain ⟨n, hn, h⟩ := stepCoc_exists_last_min f hf (-((max N₁ M : ℕ) : ℤ))
  have hlt : f (-((max N₁ M : ℕ) : ℤ)) < f n₀ := hN₁ (max N₁ M) (le_max_left _ _)
  have hnM : n < -(M : ℤ) := by
    by_contra hge
    have h1 := (h₀ n (by omega)).1
    have h2 := (h (-((max N₁ M : ℕ) : ℤ)) le_rfl).1
    omega
  have hn' : -(((-n).toNat : ℕ) : ℤ) = n := by
    have : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    omega
  refine ⟨(-n).toNat, by omega, fun k hk => ?_⟩
  rw [hn'] at hk ⊢
  exact (h k (by omega)).2 hk

/-- The pure logic of the record-return lemma at one point: if `f(i + j) = f(i) + K(F i, j)` with `f → ±∞` at `±∞`, `F n ∈ V` for all
`n`, and `W = {x ∈ V | ∀ m ≥ 1, 1 ≤ K(x, m)}`, then `F m ∈ W` for arbitrarily large `m` and `F (-m) ∈ W` for
arbitrarily large `m`. -/
theorem stepCoc_frequently_mem_of_cocycle {X : Type*} (f : ℤ → ℤ) (F : ℤ → X) (K : X → ℤ → ℤ) (V W : Set X)
    (hW : ∀ x, x ∈ W ↔ x ∈ V ∧ ∀ m : ℕ, 1 ≤ m → 1 ≤ K x m) (hV : ∀ n : ℤ, F n ∈ V)
    (hcoc : ∀ i j : ℤ, f (i + j) = f i + K (F i) j)
    (hf : Tendsto (fun m : ℕ => f m) atTop atTop)
    (hf' : Tendsto (fun m : ℕ => f (-(m : ℤ))) atTop atBot) :
    (∃ᶠ m : ℕ in atTop, F m ∈ W) ∧ ∃ᶠ m : ℕ in atTop, F (-(m : ℤ)) ∈ W := by
  have hrec : ∀ n : ℤ, (∀ k : ℤ, n < k → f n < f k) → F n ∈ W := fun n hn =>
    (hW _).2 ⟨hV n, fun m hm => by
      have h1 := hcoc n m
      have h2 := hn (n + m) (by omega)
      omega⟩
  refine ⟨frequently_atTop.2 fun M => ?_, frequently_atTop.2 fun M => ?_⟩
  · obtain ⟨m, hm, h⟩ := stepCoc_exists_record_right f hf M
    exact ⟨m, hm, hrec m h⟩
  · obtain ⟨m, hm, h⟩ := stepCoc_exists_record_left f hf hf' M
    exact ⟨m, hm, hrec (-(m : ℤ)) h⟩

/-- The set of points whose `T`-orbit visits the measurable set `A` infinitely often is measurable. -/
theorem stepCoc_measurableSet_frequently {X : Type*} [MeasurableSpace X] {T : X → X} (hT : Measurable T)
    {A : Set X} (hA : MeasurableSet A) : MeasurableSet {x | ∃ᶠ n in atTop, T^[n] x ∈ A} := by
  have h : {x | ∃ᶠ n in atTop, T^[n] x ∈ A} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), T^[n] ⁻¹' A := by
    ext x
    simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion, mem_preimage, exists_prop]
  rw [h]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    hT.iterate n hA

/-- The base set `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}` is Borel. -/
theorem stepCoc_measurableSet_baseSet (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (R₀ : ℕ) :
    MeasurableSet (baseSet D G Gm Ga Gb Ω u σ R₀) := by
  have hsig := (sigmaSet_measurable_ae_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ).1
  have hy : MeasurableSet {ξ : CrossState D | (y0 D G σ ξ).1.natAbs + (y0 D G σ ξ).2.natAbs ≤ R₀} :=
    recordY0_measurable_y0 P hD hG σ
      (MeasurableSet.of_discrete (s := {v : Vertex | v.1.natAbs + v.2.natAbs ≤ R₀}))
  exact hsig.inter hy

/-- The cross-section `U` is Borel. -/
theorem stepCoc_measurableSet_crossSection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (R₀ : ℕ) :
    MeasurableSet (crossSection D G Gm Ga Gb Ω u σ R₀) := by
  obtain ⟨hS, hR⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have hB := stepCoc_measurableSet_baseSet P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  exact hB.inter ((stepCoc_measurableSet_frequently hS.measurable hB).inter
    (stepCoc_measurableSet_frequently hR.measurable hB))

/-- The cross-section `U` has positive `P_σ`-measure: by Poincaré recurrence for the invariant probability measure
`P_σ` under `S` and under `S⁻¹`, almost every point of the base set of positive measure lies in `U`. -/
theorem stepCoc_measure_crossSection_pos (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀)) :
    0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (crossSection D G Gm Ga Gb Ω u σ R₀) := by
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob.1
  have hB := stepCoc_measurableSet_baseSet P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  have h1 := hprob.2.2.1.conservative.ae_mem_imp_frequently_image_mem hB.nullMeasurableSet
  have h2 := hprob.2.2.2.1.conservative.ae_mem_imp_frequently_image_mem hB.nullMeasurableSet
  have hae : ∀ᵐ x ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ),
      x ∈ baseSet D G Gm Ga Gb Ω u σ R₀ → x ∈ crossSection D G Gm Ga Gb Ω u σ R₀ := by
    filter_upwards [h1, h2] with x hx1 hx2 hxb
    exact ⟨hxb, hx1 hxb, hx2 hxb⟩
  exact lt_of_lt_of_le hR₀ (measure_mono_ae hae)

/-- **Record returns** (`recordSet_recurrent`), with the
conclusions of the two-sided return times, the first-return map `S_U`, the divergence of `K_U^{(m)}` and the backward iterate formula as the hypotheses `h172`, `h171`, `h178`, `hback`. -/
theorem recordSet_recurrent_route_of_h172_h171_h178_hback (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGm : IsCanonicalFamily P Gm (-a)) (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u (sigmaSet D G Gm Ga Gb Ω u σ))
    (R₀ : ℕ) (hR₀ : 0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (baseSet D G Gm Ga Gb Ω u σ R₀))
    (h172 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        (∀ m : ℤ, crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
        StrictMono (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) ∧
        (∀ m : ℕ, (m : ℤ) ≤ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m ∧ returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ)) ≤ -(m : ℤ)) ∧
        (∀ n : ℤ, crossIter D n ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ↔ ∃ m : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m = n) ∧
        (∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ = crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m) ξ) ∧
        ∀ i j : ℤ, returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (i + j) =
          returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i + returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ i) ξ) j)
    (h171 : Measurable (returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧ Measurable (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧
        Measurable (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ∧
        MeasurePreserving (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ∧
        MeasurePreserving (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀)) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) ∧
        ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
          (1 ≤ returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ ∧ inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ∧
            ∀ j : ℕ, 1 ≤ j → j < returnTime (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ → (crossStep D)^[j] ξ ∉ crossSection D G Gm Ga Gb Ω u σ R₀) ∧
          inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) = ξ ∧
          inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀) (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ) = ξ)
    (h178 : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (m : ℤ)) atTop atTop ∧
          Tendsto (fun m : ℕ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (-(m : ℤ))) atTop atBot)
    (hback : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ → ∀ m : ℕ,
      (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ =
        crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ (-(m : ℤ))) ξ) :
    (∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      (∃ᶠ m : ℕ in atTop, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        ∃ᶠ m : ℕ in atTop, (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
      0 < sigmaMeasure D G P Gm Ga Gb Ω u σ (recordSet D G Gm Ga Gb Ω u σ R₀) := by
  have hcoc := stepCocycle_add_route_of_h172 P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ h172
  have hmain : ∀ᵐ ξ ∂(sigmaMeasure D G P Gm Ga Gb Ω u σ), ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
      (∃ᶠ m : ℕ in atTop, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀) ∧
        ∃ᶠ m : ℕ in atTop, (inducedBack (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ξ ∈ recordSet D G Gm Ga Gb Ω u σ R₀ := by
    filter_upwards [h172, hcoc, h178, hback] with ξ h1 h2 h3 h4 hU
    obtain ⟨h1U, -, -, -, h1it, -⟩ := h1 hU
    obtain ⟨hf, hf'⟩ := h3 hU
    obtain ⟨hr, hl⟩ := stepCoc_frequently_mem_of_cocycle
      (fun n : ℤ => stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ n)
      (fun n : ℤ => crossIter D (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ n) ξ)
      (fun x m => stepCocycle D G Gm Ga Gb Ω u σ R₀ x m) (crossSection D G Gm Ga Gb Ω u σ R₀)
      (recordSet D G Gm Ga Gb Ω u σ R₀) (fun x => Iff.rfl) h1U (h2 hU) hf hf'
    refine ⟨hr.mono fun m hm => ?_, hl.mono fun m hm => ?_⟩
    · rw [h1it m]; exact hm
    · rw [h4 hU m]; exact hm
  refine ⟨hmain, ?_⟩
  have hmeasU := stepCoc_measurableSet_crossSection P hP hab hGm hGa hGb hD hG hΩ hμ hu σ R₀
  have hposU := stepCoc_measure_crossSection_pos P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos R₀ hR₀
  have hprob := sigmaMeasure_invariant_route P hP hab hGm hGa hGb hD hG hΩ hμ hu σ hpos
  have := hprob.1
  by_contra hcon
  have h0 : sigmaMeasure D G P Gm Ga Gb Ω u σ (recordSet D G Gm Ga Gb Ω u σ R₀) = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hcon)
  obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null h0
  have : IsProbabilityMeasure ((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hposU.ne'
  have hmp := h171.2.2.2.1
  have hc0 : (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀] t = 0 :=
    ProbabilityTheory.cond_absolutelyContinuous ht0
  have hpre : ∀ m : ℕ, (sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]
      ((inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] ⁻¹' t) = 0 := fun m => by
    rw [(hmp.iterate m).measure_preimage htm.nullMeasurableSet]
    exact hc0
  have hae1 : ∀ᵐ x ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]),
      ∀ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] x ∉ t :=
    ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (hpre m)
  have hae2 : ∀ᵐ x ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]),
      x ∈ crossSection D G Gm Ga Gb Ω u σ R₀ := ProbabilityTheory.ae_cond_mem hmeasU
  have hae3 : ∀ᵐ x ∂((sigmaMeasure D G P Gm Ga Gb Ω u σ)[|crossSection D G Gm Ga Gb Ω u σ R₀]),
      x ∈ crossSection D G Gm Ga Gb Ω u σ R₀ →
        ∃ m : ℕ, (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))^[m] x ∈ recordSet D G Gm Ga Gb Ω u σ R₀ :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (hmain.mono fun x hx hxU => (hx hxU).1.exists)
  obtain ⟨x, hx1, hx2, hx3⟩ := (hae1.and (hae2.and hae3)).exists
  obtain ⟨m, hm⟩ := hx3 hx2
  exact hx1 m (hsub hm)

end AhlbergHoffman.A2.PartE
