/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.PathTopology
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteTargetAgreement
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Laws
public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# Prefix agreement estimates for finite-target averages

At a favorable root, uniqueness of all prefix limits forces finite geodesics to agree with the
retained family at each fixed depth once the target is far enough away. The exceptional probability
therefore vanishes, and a diagonal target choice controls every prefix depth up to the square scale.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
open AhlbergHoffman.A2.PartB.Transfer

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Marked states whose generated arrow path agrees with the retained path through depth `j`. -/
def weakState_arrowPath_agreement (j : ℕ) : Set WeakState :=
  {w | AgreeUpTo (arrowPath (weakStateArrow w) 0) (weakStateFamily w 0) j}

theorem measurableSet_weakState_arrowPath_agreement (j : ℕ) :
    MeasurableSet (weakState_arrowPath_agreement j) :=
  (isClosed_weakState_arrowPath_agreeUpTo j).measurableSet

/-- The finite-target sample event at the translated origin. -/
def finiteTargetSamplePrefixAgreement
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) (z : WeakVertex) (j : ℕ) :
    Set Config :=
  {ω | weakStateShift z (finiteTargetState G N ω) ∈ weakState_arrowPath_agreement j}

theorem measurableSet_finiteTargetSamplePrefixAgreement
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (N : ℕ) (z : WeakVertex) (j : ℕ) :
    MeasurableSet (finiteTargetSamplePrefixAgreement G N z j) := by
  exact (measurableSet_weakState_arrowPath_agreement j).preimage
    ((continuous_weakStateShift z).measurable.comp (measurable_finiteTargetState hG N))

theorem finiteTargetSamplePrefixAgreement_iff
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) (ω : Config)
    (z : WeakVertex) (j : ℕ) :
    ω ∈ finiteTargetSamplePrefixAgreement G N z j ↔
      AgreeUpTo
        (arrowPath (fun x => finiteTargetDisplacement ω x (G ω 0 N)) z)
        (G ω z) j := by
  change AgreeUpTo
      (arrowPath (weakStateArrow (weakStateShift z (finiteTargetState G N ω))) 0)
      (weakStateFamily (weakStateShift z (finiteTargetState G N ω)) 0) j ↔ _
  have hd : weakStateArrow (weakStateShift z (finiteTargetState G N ω)) =
      fun x => finiteTargetDisplacement ω (x + z) (G ω 0 N) := by
    funext x
    simp [weakStateArrow_shift, finiteTargetState_arrow]
  have hg : weakStateFamily (weakStateShift z (finiteTargetState G N ω)) 0 =
      fun i => G ω z i - z := by
    funext i
    simp [weakStateFamily_shift, finiteTargetState_family]
  rw [hd, hg]
  constructor
  · intro h i hi
    have hi' := h i hi
    have hshift := arrowPath_shift_displacement
      (fun x => finiteTargetDisplacement ω x (G ω 0 N)) z 0 i
    simp only [zero_add] at hshift
    have hsum := congrArg (fun v : WeakVertex => v + z) hi'
    rw [hshift] at hsum
    simpa using hsum
  · intro h i hi
    have hshift := arrowPath_shift_displacement
      (fun x => finiteTargetDisplacement ω x (G ω 0 N)) z 0 i
    simp only [zero_add] at hshift
    apply (eq_sub_iff_add_eq).2
    rw [hshift]
    exact h i hi

theorem eventually_finiteTargetSamplePrefixAgreement_of_unique_limit
    {G : Config → WeakVertex → ℕ → WeakVertex}
    (z : WeakVertex) (j : ℕ) {ω : Config}
    (hω : IsMetricConfig ω) (hrootRay : G ω 0 ∈ rays ω 0)
    (hunique : ∀ k, IsGeodesicPrefixLimit ω z (G ω 0) k → k = G ω z) :
    ∀ᶠ N in atTop, ω ∈ finiteTargetSamplePrefixAgreement G N z j := by
  have hN := eventually_finiteTargetArrowPath_agrees hω hrootRay hunique j
  filter_upwards [hN] with N hN
  exact (finiteTargetSamplePrefixAgreement_iff G N ω z j).2 hN

theorem ae_eventually_finiteTargetSamplePrefixAgreement_of_favorable
    {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → WeakVertex → ℕ → WeakVertex}
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    {Favorable : Config → WeakVertex → WeakVertex → Prop}
    (z : WeakVertex) (j : ℕ)
    (hunique : ∀ᵐ ω ∂P, ∀ x y, Favorable ω x y → ∀ k,
      IsGeodesicPrefixLimit ω x (G ω y) k → k = G ω x) :
    ∀ᵐ ω ∂P, Favorable ω z 0 →
      ∀ᶠ N in atTop, ω ∈ finiteTargetSamplePrefixAgreement G N z j := by
  filter_upwards [A2.ae_isMetricConfig P hP, hRay, hunique] with ω hω hRayω hu
  intro hF
  exact eventually_finiteTargetSamplePrefixAgreement_of_unique_limit z j hω
    (hRayω 0) (hu z 0 hF)

/-- Failure of a favorable root to agree with the finite-target path at a fixed depth. -/
def finiteTargetPrefixFailure
    (Favorable : Config → WeakVertex → WeakVertex → Prop)
    (G : Config → WeakVertex → ℕ → WeakVertex) (N : ℕ) (z : WeakVertex) (j : ℕ) :
    Set Config :=
  {ω | Favorable ω z 0 ∧ ω ∉ finiteTargetSamplePrefixAgreement G N z j}

theorem measurableSet_finiteTargetPrefixFailure
    {Favorable : Config → WeakVertex → WeakVertex → Prop}
    (hFavorable : ∀ x y, MeasurableSet {ω | Favorable ω x y})
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (N : ℕ) (z : WeakVertex) (j : ℕ) :
    MeasurableSet (finiteTargetPrefixFailure Favorable G N z j) := by
  change MeasurableSet
    ({ω | Favorable ω z 0} ∩ (finiteTargetSamplePrefixAgreement G N z j)ᶜ)
  exact (hFavorable z 0).inter
    (measurableSet_finiteTargetSamplePrefixAgreement hG N z j).compl

theorem measureReal_finiteTargetPrefixFailure_tendsto_zero
    {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Favorable : Config → WeakVertex → WeakVertex → Prop}
    (hFavorable : ∀ x y, MeasurableSet {ω | Favorable ω x y})
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (z : WeakVertex) (j : ℕ)
    (hunique : ∀ᵐ ω ∂P, ∀ x y, Favorable ω x y → ∀ k,
      IsGeodesicPrefixLimit ω x (G ω y) k → k = G ω x) :
    Tendsto (fun N => P.real (finiteTargetPrefixFailure Favorable G N z j))
      atTop (𝓝 0) := by
  let B : ℕ → Set Config := fun N => finiteTargetPrefixFailure Favorable G N z j
  let T : ℕ → Set Config := fun N => ⋃ k, {ω | N ≤ k ∧ ω ∈ B k}
  have hBadMeas : ∀ N, MeasurableSet (B N) := by
    intro N
    exact measurableSet_finiteTargetPrefixFailure hFavorable hG N z j
  have hTMeas : ∀ N, MeasurableSet (T N) := by
    intro N
    simp only [T, B]
    apply MeasurableSet.iUnion
    intro k
    exact (measurableSet_const_pred (N ≤ k)).inter (hBadMeas k)
  have hTanti : Antitone T := by
    intro N M hNM ω hω
    obtain ⟨k, hNk, hk⟩ := Set.mem_iUnion.mp hω
    exact Set.mem_iUnion.mpr ⟨k, ⟨le_trans hNM hNk, hk⟩⟩
  have hAEtail : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ B N := by
    filter_upwards [ae_eventually_finiteTargetSamplePrefixAgreement_of_favorable
      hP hRay z j hunique] with ω hω
    by_cases hf : Favorable ω z 0
    · filter_upwards [hω hf] with N hgood
      intro hbad
      exact hbad.2 hgood
    · exact Filter.Eventually.of_forall fun N hbad => hf hbad.1
  have hInterZero : P (⋂ N, T N) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hAEtail] with ω hω hωT
    obtain ⟨N, hN⟩ := (eventually_atTop.1 hω)
    have hTN := Set.mem_iInter.mp hωT N
    obtain ⟨k, hNk, hk⟩ := Set.mem_iUnion.mp hTN
    exact hN k hNk hk
  have hTtendsto : Tendsto (fun N => P (T N)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (μ := P) (s := T) (fun N => (hTMeas N).nullMeasurableSet)
      hTanti ⟨0, measure_ne_top P _⟩
    simpa [Function.comp_def, hInterZero] using ht
  have hTreal : Tendsto (fun N => P.real (T N)) atTop (𝓝 0) := by
    change Tendsto (fun N => (P (T N)).toReal) atTop (𝓝 0)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hTtendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hTreal
  · intro N
    exact measureReal_nonneg
  · intro N
    apply measureReal_mono _ (measure_ne_top P _)
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨N, ⟨le_rfl, hω⟩⟩

/-- Choose one finite target per square so that the expected bad favorable prefix mass is small. -/
theorem exists_finiteTargetIndexSequence_with_small_prefix_error
    {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Favorable : Config → WeakVertex → WeakVertex → Prop}
    (hFavorable : ∀ x y, MeasurableSet {ω | Favorable ω x y})
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (hRay : ∀ᵐ ω ∂P, ∀ x, G ω x ∈ rays ω x)
    (hunique : ∀ᵐ ω ∂P, ∀ x y, Favorable ω x y → ∀ k,
      IsGeodesicPrefixLimit ω x (G ω y) k → k = G ω x) :
    ∃ N : ℕ → ℕ, ∀ n,
      ∑ z ∈ weakSquare n,
        P.real (finiteTargetPrefixFailure Favorable G (N n) z n) ≤
          ((weakSquare n).card : ℝ) * (1 / (n + 1 : ℝ)) := by
  classical
  have hsmall (n : ℕ) : ∃ N : ℕ,
      ∑ z ∈ weakSquare n,
        P.real (finiteTargetPrefixFailure Favorable G N z n) ≤
          ((weakSquare n).card : ℝ) * (1 / (n + 1 : ℝ)) := by
    let ε : ℝ := 1 / (n + 1 : ℝ)
    have hε : 0 < ε := by positivity
    have hEventually : ∀ᶠ N in atTop, ∀ z ∈ weakSquare n,
        P.real (finiteTargetPrefixFailure Favorable G N z n) < ε := by
      rw [eventually_all_finset]
      intro z hz
      exact (measureReal_finiteTargetPrefixFailure_tendsto_zero
        hP hFavorable hG hRay z n hunique).eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := (eventually_atTop.1 hEventually)
    refine ⟨N, ?_⟩
    calc
      ∑ z ∈ weakSquare n,
          P.real (finiteTargetPrefixFailure Favorable G N z n) ≤
        ∑ _z ∈ weakSquare n, ε :=
          Finset.sum_le_sum fun z hz => (hN N le_rfl z hz).le
      _ = ((weakSquare n).card : ℝ) * ε := by simp [ε, nsmul_eq_mul]
  choose N hN using hsmall
  exact ⟨N, hN⟩

/-- The real probability of a closed prefix event under a square-averaged law. -/
theorem averagedFiniteTargetLaw_real_apply
    {P : Measure Config} [IsProbabilityMeasure P]
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (N n : ℕ) {A : Set WeakState} (hA : MeasurableSet A) :
    (averagedFiniteTargetLaw P G N n : Measure WeakState).real A =
      ((weakSquare n).card : ℝ)⁻¹ *
        ∑ z ∈ weakSquare n,
          P.real ((fun ω => weakStateShift z (finiteTargetState G N ω)) ⁻¹' A) := by
  rw [measureReal_def, averagedFiniteTargetLaw_apply hG N n hA,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum]
  · simp only [measureReal_def]
  · intro z hz
    exact measure_ne_top P _

/-- The favorable-root half bound survives the finite-target prefix error. -/
theorem averagedFiniteTargetLaw_prefix_lower_bound
    {P : Measure Config} [IsProbabilityMeasure P]
    {Favorable : Config → WeakVertex → WeakVertex → Prop}
    (hhalf : ∀ n,
      (1 / 2 : ℝ) ≤
        (∑ z ∈ weakSquare n, P.real {ω | Favorable ω z 0}) /
          ((weakSquare n).card : ℝ))
    {G : Config → WeakVertex → ℕ → WeakVertex} (hG : Measurable G)
    (N : ℕ → ℕ)
    (hN : ∀ n,
      ∑ z ∈ weakSquare n,
        P.real (finiteTargetPrefixFailure Favorable G (N n) z n) ≤
          ((weakSquare n).card : ℝ) * (1 / (n + 1 : ℝ)))
    (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤
      (averagedFiniteTargetLaw P G (N n) n : Measure WeakState)
          (weakState_arrowPath_agreement n) + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
  let S := weakSquare n
  let A := weakState_arrowPath_agreement n
  let μ := averagedFiniteTargetLaw P G (N n) n
  let ε : ℝ := 1 / (n + 1 : ℝ)
  have hcardpos : 0 < (S.card : ℝ) := by
    have hs : S.Nonempty := by simpa [S] using weakSquare_nonempty n
    exact_mod_cast hs.card_pos
  have hfavGoodBad (z : WeakVertex) :
      P.real {ω | Favorable ω z 0} ≤
        P.real (finiteTargetSamplePrefixAgreement G (N n) z n) +
          P.real (finiteTargetPrefixFailure Favorable G (N n) z n) := by
    have hsub : {ω | Favorable ω z 0} ⊆
        finiteTargetSamplePrefixAgreement G (N n) z n ∪
          finiteTargetPrefixFailure Favorable G (N n) z n := by
      intro ω hω
      by_cases hg : ω ∈ finiteTargetSamplePrefixAgreement G (N n) z n
      · exact Or.inl hg
      · exact Or.inr ⟨hω, hg⟩
    calc
      P.real {ω | Favorable ω z 0} ≤
          P.real (finiteTargetSamplePrefixAgreement G (N n) z n ∪
            finiteTargetPrefixFailure Favorable G (N n) z n) :=
        measureReal_mono hsub (measure_ne_top P _)
      _ ≤ _ := measureReal_union_le _ _
  have hsum :
      (∑ z ∈ S, P.real {ω | Favorable ω z 0}) ≤
        (∑ z ∈ S, P.real (finiteTargetSamplePrefixAgreement G (N n) z n)) +
          (∑ z ∈ S,
            P.real (finiteTargetPrefixFailure Favorable G (N n) z n)) := by
    calc
      _ ≤ ∑ z ∈ S,
          (P.real (finiteTargetSamplePrefixAgreement G (N n) z n) +
            P.real (finiteTargetPrefixFailure Favorable G (N n) z n)) :=
        Finset.sum_le_sum fun z hz => hfavGoodBad z
      _ = _ := by rw [Finset.sum_add_distrib]
  have hsumBad := hN n
  have hratio :
      (∑ z ∈ S, P.real {ω | Favorable ω z 0}) / (S.card : ℝ) ≤
        (∑ z ∈ S, P.real (finiteTargetSamplePrefixAgreement G (N n) z n)) /
          (S.card : ℝ) + ε := by
    have hmain := div_le_div_of_nonneg_right hsum (le_of_lt hcardpos)
    have hbad :
        (∑ z ∈ S,
          P.real (finiteTargetPrefixFailure Favorable G (N n) z n)) /
            (S.card : ℝ) ≤ ε := by
      apply (div_le_iff₀ hcardpos).2
      simpa [S, ε, mul_comm] using hsumBad
    calc
      _ ≤ ((∑ z ∈ S, P.real (finiteTargetSamplePrefixAgreement G (N n) z n)) +
          (∑ z ∈ S,
            P.real (finiteTargetPrefixFailure Favorable G (N n) z n))) /
          (S.card : ℝ) := hmain
      _ = (∑ z ∈ S, P.real (finiteTargetSamplePrefixAgreement G (N n) z n)) /
            (S.card : ℝ) +
          (∑ z ∈ S,
            P.real (finiteTargetPrefixFailure Favorable G (N n) z n)) /
            (S.card : ℝ) := by rw [add_div]
      _ ≤ (∑ z ∈ S,
            P.real (finiteTargetSamplePrefixAgreement G (N n) z n)) /
            (S.card : ℝ) + ε := by nlinarith [hbad]
  have hreal :
      (1 / 2 : ℝ) ≤
        (μ : Measure WeakState).real A + ε := by
    have hhalf' := hhalf n
    have hgood :
        (μ : Measure WeakState).real A =
          ((S.card : ℝ)⁻¹ *
            ∑ z ∈ S,
              P.real (finiteTargetSamplePrefixAgreement G (N n) z n)) := by
      rw [averagedFiniteTargetLaw_real_apply hG (N n) n
        (measurableSet_weakState_arrowPath_agreement n)]
      apply congrArg
      apply Finset.sum_congr rfl
      intro z hz
      rfl
    rw [hgood]
    have hhalfS : (1 / 2 : ℝ) ≤
        (∑ z ∈ S, P.real {ω | Favorable ω z 0}) / (S.card : ℝ) := by
      simpa [S] using hhalf'
    have hratio' := hratio
    simpa [S, ε, div_eq_mul_inv, mul_comm] using le_trans hhalfS hratio'
  have hreal' := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (measureReal_nonneg) (by positivity)] at hreal'
  simp only [measureReal_def] at hreal'
  rw [ENNReal.ofReal_toReal (measure_ne_top (μ : Measure WeakState) A)] at hreal'
  simpa [μ, A, ε] using hreal'

end AhlbergHoffman.A2.PartB.Ideal
