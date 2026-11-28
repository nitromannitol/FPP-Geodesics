/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.EmpiricalMixture
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Weak limits of the empirical cocycle mixtures

Tightness of the mixtures `Q_{L_m}^#`: the `Ω`-marginal is dominated by `q_*⁻¹ P` (stationarity),
the cocycle coordinates by the passage times, and the arrows lie in `{±e₁, ±e₂}`; Prokhorov then gives
a weakly convergent subsequence.
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2

section Limit

variable {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}

theorem emp_prod_shift (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) (N : ℕ) (k : ℤ × ℤ) {E : Set Config} (hE : MeasurableSet E) :
    (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) | latticeShift (p.2 + k) p.1 ∈ E} = P E := by
  have hs : MeasurableSet {p : Config × (ℤ × ℤ) | latticeShift (p.2 + k) p.1 ∈ E} :=
    emp_measurable_shift k hE
  rw [Measure.prod_apply_symm hs]
  have : ∀ y : ℤ × ℤ, P ((fun x => (x, y)) ⁻¹' {p : Config × (ℤ × ℤ) |
      latticeShift (p.2 + k) p.1 ∈ E}) = P E := fun y =>
    (hP (y + k)).measure_preimage hE.nullMeasurableSet
  simp_rw [this]
  simp

theorem emp_le_of_forall (P : Measure Config) [IsProbabilityMeasure P]
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) {N : ℕ} {qs : ℝ} (hqs : 0 < qs)
    (hq : ENNReal.ofReal qs ≤ (P.prod (uniformBox N)) S) {A : Set (Config × CocycleSpace)}
    (hA : MeasurableSet A) {δ : ℝ≥0∞}
    (hδ : ∀ k ∈ boxFinset N, (P.prod (uniformBox N))
      ((fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹' A) ≤ δ) :
    empMixture P H hHm B hBm S hS N ((ENNReal.ofReal_pos.2 hqs).trans_le hq) A ≤ (ENNReal.ofReal qs)⁻¹ * δ := by
  rw [emp_apply P hHm hBm hS N ((ENNReal.ofReal_pos.2 hqs).trans_le hq) hA]
  have hc0 : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  have hct : ((boxFinset N).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h1 : ((P.prod (uniformBox N)) S)⁻¹ ≤ (ENNReal.ofReal qs)⁻¹ := ENNReal.inv_le_inv.mpr hq
  have h2 : ∑ k ∈ boxFinset N, (P.prod (uniformBox N))
      (S ∩ (fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k)) ⁻¹' A) ≤
      ∑ _k ∈ boxFinset N, δ :=
    Finset.sum_le_sum fun k hk => (measure_mono Set.inter_subset_right).trans (hδ k hk)
  calc _ ≤ (ENNReal.ofReal qs)⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ * ∑ _k ∈ boxFinset N, δ) :=
        mul_le_mul' h1 (mul_le_mul' le_rfl h2)
    _ = (ENNReal.ofReal qs)⁻¹ * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc ((boxFinset N).card : ℝ≥0∞)⁻¹,
          ENNReal.inv_mul_cancel hc0 hct, one_mul]

theorem emp_isTight_of_coords {ν : ℕ → Measure (Config × CocycleSpace)} {Fs : Set (ℤ × ℤ)}
    (hF : Fs.Finite)
    (h1 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Config, IsCompact K ∧ ∀ m, ν m (Prod.fst ⁻¹' Kᶜ) ≤ ε)
    (h2 : ∀ x y : ℤ × ℤ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set ℝ, IsCompact K ∧ ∀ m, ν m {p | p.2.1 x y ∉ K} ≤ ε)
    (h3 : ∀ m z, ν m {p | p.2.2 z ∉ Fs} = 0) :
    IsTightMeasureSet (Set.range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K1, hK1, hK1ν⟩ := h1 (ε / 2) hε2
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε2.ne' ((ℤ × ℤ) × (ℤ × ℤ))
  choose K2 hK2 hK2ν using fun i : (ℤ × ℤ) × (ℤ × ℤ) =>
    h2 i.1 i.2 (δ i) (by exact_mod_cast hδ0 i)
  refine ⟨K1 ×ˢ ((Set.pi univ fun x => Set.pi univ fun y => K2 (x, y)) ×ˢ
    Set.pi univ fun _ : ℤ × ℤ => Fs), ?_, ?_⟩
  · exact hK1.prod ((isCompact_univ_pi fun x => isCompact_univ_pi fun y => hK2 (x, y)).prod
      (isCompact_univ_pi fun _ => hF.isCompact))
  · rintro _ ⟨m, rfl⟩
    have hsub : (K1 ×ˢ ((Set.pi univ fun x => Set.pi univ fun y => K2 (x, y)) ×ˢ
        Set.pi univ fun _ : ℤ × ℤ => Fs))ᶜ ⊆ (Prod.fst ⁻¹' K1ᶜ ∪
        ⋃ i : (ℤ × ℤ) × (ℤ × ℤ), {p : Config × CocycleSpace | p.2.1 i.1 i.2 ∉ K2 i}) ∪
        ⋃ z : ℤ × ℤ, {p : Config × CocycleSpace | p.2.2 z ∉ Fs} := by
      intro p hp
      simp only [mem_compl_iff, Set.mem_prod, Set.mem_pi, mem_univ, true_implies, not_and_or] at hp
      simp only [mem_union, mem_preimage, mem_iUnion, mem_ofPred_eq, mem_compl_iff]
      rcases hp with h | h | h
      · exact Or.inl (Or.inl h)
      · push Not at h
        obtain ⟨x, y, hxy⟩ := h
        exact Or.inl (Or.inr ⟨(x, y), hxy⟩)
      · push Not at h
        obtain ⟨z, hz⟩ := h
        exact Or.inr ⟨z, hz⟩
    have hnull : ν m (⋃ z : ℤ × ℤ, {p : Config × CocycleSpace | p.2.2 z ∉ Fs}) = 0 :=
      measure_iUnion_null fun z => h3 m z
    calc ν m _ ≤ ν m ((Prod.fst ⁻¹' K1ᶜ ∪
        ⋃ i : (ℤ × ℤ) × (ℤ × ℤ), {p : Config × CocycleSpace | p.2.1 i.1 i.2 ∉ K2 i}) ∪
        ⋃ z : ℤ × ℤ, {p : Config × CocycleSpace | p.2.2 z ∉ Fs}) := measure_mono hsub
      _ ≤ ν m (Prod.fst ⁻¹' K1ᶜ ∪
          ⋃ i : (ℤ × ℤ) × (ℤ × ℤ), {p : Config × CocycleSpace | p.2.1 i.1 i.2 ∉ K2 i}) +
          ν m (⋃ z : ℤ × ℤ, {p : Config × CocycleSpace | p.2.2 z ∉ Fs}) := measure_union_le _ _
      _ ≤ (ν m (Prod.fst ⁻¹' K1ᶜ) + ν m
          (⋃ i : (ℤ × ℤ) × (ℤ × ℤ), {p : Config × CocycleSpace | p.2.1 i.1 i.2 ∉ K2 i})) + 0 := by
          rw [hnull]; exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (ε / 2 + ε / 2) + 0 := by
          refine add_le_add (add_le_add (hK1ν m) ?_) le_rfl
          refine (measure_iUnion_le _).trans ?_
          exact (ENNReal.tsum_le_tsum fun i => hK2ν i m).trans hδ.le
      _ = ε := by rw [add_zero, ENNReal.add_halves]

/-- The arrow displacements `±e₁, ±e₂`. -/
def empArrowSet : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}

theorem empArrowSet_finite : empArrowSet.Finite := by
  unfold empArrowSet; exact Set.toFinite _

theorem emp_sub_mem_arrowSet {x y : ℤ × ℤ} (h : grid.Adj x y) : y - x ∈ empArrowSet := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  unfold empArrowSet
  rcases h with ⟨-, (h | h) | (h | h)⟩ <;> subst h <;> simp [Prod.ext_iff]

theorem emp_arrow_mem_of_isAllRootFamily {ω : Config} {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : IsAllRootFamily ω G) (z : ℤ × ℤ) : G z 1 - z ∈ empArrowSet := by
  obtain ⟨h0, ⟨hadj, -⟩⟩ := hG.mem_rays z
  have := hadj 0
  rw [h0] at this
  exact emp_sub_mem_arrowSet this

theorem emp_le_coord (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationInvariant P) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (hdom : ∀ᵐ ω ∂P, IsDominated ω (B ω))
    {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) {N : ℕ} {qs : ℝ} (hqs : 0 < qs)
    (hq : ENNReal.ofReal qs ≤ (P.prod (uniformBox N)) S) (x y : ℤ × ℤ) (R : ℝ) :
    empMixture P H hHm B hBm S hS N ((ENNReal.ofReal_pos.2 hqs).trans_le hq) {p | p.2.1 x y ∉ Icc (-R) R} ≤
      (ENNReal.ofReal qs)⁻¹ * P {ω | R < (passageTime ω x y : ℝ)} := by
  have hcoord : Measurable fun p : Config × CocycleSpace => p.2.1 x y :=
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
  have hA : MeasurableSet {p : Config × CocycleSpace | p.2.1 x y ∉ Icc (-R) R} :=
    (measurableSet_Icc.compl).preimage hcoord
  have hER : MeasurableSet {ω : Config | R < (passageTime ω x y : ℝ)} :=
    measurableSet_lt measurable_const (Shape.measurable_passageTime_real x y)
  refine emp_le_of_forall P hHm hBm hS hqs hq hA fun k _ => ?_
  have hN : (P.prod (uniformBox N)) {p : Config × (ℤ × ℤ) | ¬ IsDominated p.1 (B p.1)} = 0 :=
    ae_iff.mp (Measure.quasiMeasurePreserving_fst.ae hdom)
  refine (measure_mono (t := {p : Config × (ℤ × ℤ) | latticeShift (p.2 + k) p.1 ∈
    {ω : Config | R < (passageTime ω x y : ℝ)}} ∪ {p | ¬ IsDominated p.1 (B p.1)}) ?_).trans ?_
  · intro p hp
    by_cases hd : IsDominated p.1 (B p.1)
    · left
      have h1 := hd (p.2 + k + x) (p.2 + k + y)
      have h2 : R < |B p.1 (p.2 + k + x) (p.2 + k + y)| := by
        have : B p.1 (p.2 + k + x) (p.2 + k + y) ∉ Icc (-R) R := hp
        rw [mem_Icc, not_and_or, not_le, not_le] at this
        rcases this with h | h
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
        · exact lt_of_lt_of_le h (le_abs_self _)
      show R < (passageTime (latticeShift (p.2 + k) p.1) x y : ℝ)
      rw [passageTime_latticeShift, add_comm x, add_comm y]
      exact lt_of_lt_of_le h2 h1
    · exact Or.inr hd
  · refine (measure_union_le _ _).trans ?_
    rw [hN, add_zero, emp_prod_shift P hP N k hER]

theorem emp_exists_tail (P : Measure Config) [IsProbabilityMeasure P] (x y : ℤ × ℤ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ R : ℝ, P {ω | R < (passageTime ω x y : ℝ)} ≤ δ := by
  have hf := Shape.measurable_passageTime_real x y
  have ht : IsTightMeasureSet {P.map fun ω : Config => (passageTime ω x y : ℝ)} :=
    isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  obtain ⟨K, hK, hKδ⟩ := ht δ hδ
  obtain ⟨R, hR⟩ := hK.bddAbove
  refine ⟨R, le_trans (measure_mono ?_) ((Measure.map_apply hf hK.isClosed.measurableSet.compl) ▸
    hKδ _ rfl)⟩
  intro ω hω
  by_contra hmem
  exact absurd (hR (not_not.mp hmem)) (not_le.mpr hω)

theorem emp_inv_mul_le {a δ ε : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (h : δ ≤ a * ε) :
    a⁻¹ * δ ≤ ε := by
  calc a⁻¹ * δ ≤ a⁻¹ * (a * ε) := mul_le_mul' le_rfl h
    _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

end Limit

theorem exists_mixtureLimit_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0)) (L : ℕ → ℕ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : ∀ x y, Measurable fun ω => B ω x y)
    (hBH : ∀ᵐ ω ∂P, IsBusemann ω (H ω 0) (B ω))
    (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m)) {qs : ℝ} (hqs : 0 < qs)
    (hq : ∀ m, ENNReal.ofReal qs ≤ (P.prod (uniformBox (L m))) (S m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : Measure (Config × CocycleSpace), IsProbabilityMeasure Q ∧
      IsMixtureLimit P H hHm B hBm S hS L (fun m => (ENNReal.ofReal_pos.2 hqs).trans_le (hq m)) φ Q := by
  have hTI : IsTranslationInvariant P := hP.ergodic.1
  have hdom : ∀ᵐ ω ∂P, IsDominated ω (B ω) := hBH.mono fun ω h => isDominated_of_isBusemann h
  have harrow : ∀ᵐ ω ∂P, ∀ z, H ω z 1 - z ∈ empArrowSet :=
    hH.mono fun ω h z => emp_arrow_mem_of_isAllRootFamily h.1 z
  have hqpos : ∀ m, 0 < (P.prod (uniformBox (L m))) (S m) := fun m =>
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hqs) (hq m)
  have hprob : ∀ m, IsProbabilityMeasure (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) := fun m =>
    isProbabilityMeasure_empMixture_proof P H hHm B hBm (L m) (hS m) (hqpos m)
  have hqa0 : ENNReal.ofReal qs ≠ 0 := (ENNReal.ofReal_pos.mpr hqs).ne'
  have hqat : ENNReal.ofReal qs ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbX : BorelSpace (Config × CocycleSpace) := by
    have : BorelSpace CocycleSpace := Prod.borelSpace
    exact Prod.borelSpace
  have htight : IsTightMeasureSet (Set.range fun m => empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) := by
    refine emp_isTight_of_coords empArrowSet_finite ?_ ?_ ?_
    · intro ε hε
      have hPt : IsTightMeasureSet {P} := isTightMeasureSet_singleton
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hPt
      obtain ⟨K, hK, hKε⟩ := hPt (ENNReal.ofReal qs * ε) (ENNReal.mul_pos hqa0 hε.ne')
      have hKc : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
      refine ⟨K, hK, fun m => ?_⟩
      refine (emp_le_of_forall P hHm hBm (hS m) hqs (hq m) (measurable_fst hKc)
        (δ := P Kᶜ) fun k _ => (emp_prod_shift P hTI (L m) k hKc).le).trans ?_
      exact emp_inv_mul_le hqa0 hqat (hKε P rfl)
    · intro x y ε hε
      obtain ⟨R, hR⟩ := emp_exists_tail P x y (ENNReal.mul_pos hqa0 hε.ne')
      refine ⟨Icc (-R) R, isCompact_Icc, fun m => ?_⟩
      exact (emp_le_coord P hTI hHm hBm hdom (hS m) hqs (hq m) x y R).trans
        (emp_inv_mul_le hqa0 hqat hR)
    · intro m z
      have hA : MeasurableSet {p : Config × CocycleSpace | p.2.2 z ∉ empArrowSet} :=
        (MeasurableSet.of_discrete (s := empArrowSetᶜ)).preimage
          ((measurable_pi_apply z).comp (measurable_snd.comp measurable_snd))
      have hN : (P.prod (uniformBox (L m))) {p : Config × (ℤ × ℤ) |
          ¬ ∀ z', H p.1 z' 1 - z' ∈ empArrowSet} = 0 :=
        ae_iff.mp (Measure.quasiMeasurePreserving_fst.ae harrow)
      have := emp_le_of_forall P hHm hBm (hS m) hqs (hq m) hA (δ := 0) fun k _ => by
        refine (measure_mono_null (t := {p : Config × (ℤ × ℤ) |
          ¬ ∀ z', H p.1 z' 1 - z' ∈ empArrowSet}) ?_ hN).le
        intro p hp hall
        exact hp (by simpa [empPoint, add_assoc] using hall (p.2 + k + z))
      simpa using this
  have : ∀ m, IsProbabilityMeasure (empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m))) := hprob
  obtain ⟨Qp, φ, hφ, hlim⟩ := WeakLimit.exists_subseq_tendsto_of_isTightMeasureSet
    (X := Config × CocycleSpace) (fun m => ⟨empMixture P H hHm B hBm (S m) (hS m) (L m) ((ENNReal.ofReal_pos.2 hqs).trans_le (hq m)), hprob m⟩) htight
  refine ⟨φ, hφ, (Qp : Measure (Config × CocycleSpace)), inferInstance, fun f => ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f

end AhlbergHoffman.A2.PartD
