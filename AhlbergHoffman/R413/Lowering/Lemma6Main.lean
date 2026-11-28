/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Lowering.Lemma6
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The estimate for long crossings at one scale

`measure_crossEvent_le`: with thresholds `aLo < bHi`, the high-edge rate `θ` of `measure_fewHighEvent_le`, a lowering
intensity `ε` with `ε n ≥ H s` and `(b_hi - a_lo) θ H / 2 ≥ K + 16 |a₊| + 1`,
`P(E(s, n)) ≤ P(few high edges) + e^{-θHs/8} + P(F_s)^{1/2} (1 + ε² κ)^{|T|/2}`.

Proof: on `E(s, n)` with many high edges, select a simple witness in `D(s, n)` (any
choice; no measurability is needed since only the auxiliary integral depends on it). If at least
`θHs/2` of its high edges are lowered, its new defect `H_+` is below `-s`; by the binomial saving
this fails with auxiliary probability at most `e^{-θHs/8}`. Integrating, the probability is at most
the lowered law of `F_s`, which the change of measure bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.R413.WeightedBK

theorem exp_saving (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (x / 2 - (1 - Real.exp (-1)) * x) ≤ Real.exp (-(x / 8)) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  nlinarith

theorem lower_le_fst {bHi aLo : ℝ≥0} (hab : aLo < bHi) (x : ℝ≥0 × (Bool × ℝ≥0)) :
    lower bHi aLo x ≤ x.1 := by
  unfold lower
  split_ifs with h
  · exact (min_le_right _ _).trans (hab.le.trans h.2.le)
  · exact le_rfl

theorem lower_eq_of {bHi aLo : ℝ≥0} {x : ℝ≥0 × (Bool × ℝ≥0)} (h1 : x.2.1 = true)
    (h2 : bHi < x.1) : lower bHi aLo x = min x.2.2 aLo := by
  unfold lower
  rw [ite_eq_left ⟨h1, h2⟩]

/-- **The estimate for long crossings at one scale.** -/
theorem measure_crossEvent_le {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {m₀ aR b K : ℝ}
    {aLo bHi : ℝ≥0} (hab : aLo < bHi) (hL : F (Iic aLo) ≠ 0) {θ H : ℝ} (hθ : 0 < θ)
    (hH : 0 < H) (hsave : K + 16 * |aR| + 1 ≤ ((bHi : ℝ) - aLo) * θ * H / 2) {s n : ℕ}
    (ε : I) (hε : H * s ≤ (ε : ℝ) * n) :
    P (crossEvent m₀ b K s n) ≤ P (fewHighEvent bHi θ s n) +
      ENNReal.ofReal (Real.exp (-(θ * H * s / 8))) +
      P (fastEvent m₀ aR b 1 8 1 s n) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * kappa F bHi aLo) ^ (tFinset b s n).card) ^
          (1 / 2 : ℝ) := by
  classical
  set T := tFinset b s n with hT
  set Fam := famF m₀ aR b s n with hFam
  have hfin := famF_finite m₀ aR b s n
  have hFamT : ∀ w ∈ Fam, w.1 ⊆ T := famF_subset
  set F' : Set (T → ℝ≥0) := pathEv (subFamily T Fam hfin) with hF'
  have hF'm : MeasurableSet F' := measurableSet_pathEv _
  have hPeq : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hP.1 hP.2
  have hmap : P.map (fun ω : Config => T.restrict ω) = Measure.pi fun _ : T => F := by
    rw [hPeq]; exact Measure.infinitePi_map_restrict _
  have hrm : Measurable fun ω : Config => T.restrict ω := Finset.measurable_restrict _
  have : IsProbabilityMeasure (Flo F aLo) := by unfold Flo; exact cond_isProbabilityMeasure hL
  have : IsProbabilityMeasure (auxLaw F aLo ε) := by unfold auxLaw; infer_instance
  set ν := Measure.pi fun _ : T => auxLaw F aLo ε with hν
  set S' : Set ((T → ℝ≥0) × (T → Bool × ℝ≥0)) := lowerAll bHi aLo ⁻¹' F' with hS'
  have hS'm : MeasurableSet S' := measurable_lowerAll hF'm
  set g : (T → ℝ≥0) → ℝ≥0∞ := fun y => ν (Prod.mk y ⁻¹' S') with hg
  have hgm : Measurable g := measurable_measure_prodMk_left hS'm
  set c := ENNReal.ofReal (Real.exp (-(θ * H * s / 8))) with hc
  -- the pointwise saving
  have key : ∀ ω ∈ crossEvent m₀ b K s n \ fewHighEvent bHi θ s n,
      1 ≤ g (T.restrict ω) + c := by
    rintro ω ⟨⟨z₀, l₀, hz₀, h0₀, hl₀, hD₀, hcost₀⟩, hfew⟩
    obtain ⟨z, l, hz, hsimp, h0, hl, hD, hcost⟩ := exists_simple_in ω hz₀ _ hD₀
    rw [← h0] at h0₀
    rw [← hl] at hl₀
    -- many high edges
    have hhigh : θ * n ≤ segCost (markConfig bHi ω) z 0 l := by
      by_contra hlt
      push Not at hlt
      refine hfew ⟨z, l, hz, hsimp, h0₀, ?_, hl₀, hlt⟩
      have := (hD 0 (Nat.zero_le _)).2.2
      simp only [rc, h0₀, Int.cast_zero, mul_zero, sub_zero] at this
      exact_mod_cast this
    set Hs : Finset T := Finset.univ.filter fun e : T => (e : Edge) ∈ segEdges z 0 l ∧ bHi < ω e
      with hHs
    have hcardeq : Hs.card = ((segEdges z 0 l).filter fun e => bHi < ω e).card := by
      refine Finset.card_bij (fun (e : T) _ => (e : Edge)) (fun e he => ?_)
        (fun e _ e' _ h => Subtype.ext h) (fun e he => ?_)
      · simp only [hHs, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_filter.2 he
      · rw [Finset.mem_filter] at he
        exact ⟨⟨e, segEdges_subset_tFinset hz hD he.1⟩, by simp [hHs, he], rfl⟩
    have hHscard : θ * n ≤ Hs.card := by
      refine hhigh.trans (le_of_eq ?_)
      rw [← sum_segEdges hz hsimp (markConfig bHi ω) le_rfl, hcardeq, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [markConfig, mark]
      split_ifs <;> simp
    -- the coins
    set Low : Set (T → Bool × ℝ≥0) :=
      {z' | ((Hs.filter fun e => (z' e).1 = true).card : ℝ) < θ * H * s / 2} with hLow
    have hLow_le : ν Low ≤ c := by
      refine (measure_coins_lt_le ε hL Hs _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : θ * H * s ≤ (ε : ℝ) * Hs.card := by
        have := mul_le_mul_of_nonneg_left hHscard (unitInterval.nonneg ε)
        nlinarith
      have h2 := exp_saving (θ * H * s) (by positivity)
      refine le_trans (Real.exp_le_exp.2 ?_) h2
      have he : 0 ≤ 1 - Real.exp (-1) := by
        have := Real.exp_le_one_iff.2 (show (-1 : ℝ) ≤ 0 by norm_num); linarith
      nlinarith
    have hcompl : Lowᶜ ⊆ Prod.mk (T.restrict ω) ⁻¹' S' := by
      intro z' hz'
      simp only [hLow, mem_compl_iff, mem_ofPred_eq, not_lt] at hz'
      simp only [hS', mem_preimage, hF', pathEv, mem_ofPred_eq]
      refine ⟨(toSub T (segEdges z 0 l), linZ m₀ aR b (z l) - linZ m₀ aR b (z 0) - s), ?_, ?_⟩
      · simp only [subFamily, Finset.mem_image, Set.Finite.mem_toFinset]
        exact ⟨_, ⟨z, l, hz, hsimp, h0₀, hl₀, hD, rfl⟩, rfl⟩
      · -- the saving on the selected witness
        set W := toSub T (segEdges z 0 l) with hW
        have hlow_le : ∀ e : T, (lowerAll bHi aLo (T.restrict ω, z') e : ℝ) ≤ ω e := by
          intro e
          exact_mod_cast lower_le_fst hab (ω e, z' e)
        have hsub : Hs.filter (fun e => (z' e).1 = true) ⊆ W := by
          intro e he
          simp only [Finset.mem_filter, hHs, Finset.mem_univ, true_and] at he
          simp only [hW, toSub, Finset.mem_filter, Finset.mem_univ, true_and]
          exact he.1.1
        have hsave_e : ∀ e ∈ Hs.filter (fun e => (z' e).1 = true),
            ((bHi : ℝ) - aLo) ≤ ω e - lowerAll bHi aLo (T.restrict ω, z') e := by
          intro e he
          simp only [Finset.mem_filter, hHs, Finset.mem_univ, true_and] at he
          rw [show lowerAll bHi aLo (T.restrict ω, z') e = min (z' e).2 aLo from
            lower_eq_of (x := (ω e, z' e)) he.2 he.1.2]
          have h1 : ((min (z' e).2 aLo : ℝ≥0) : ℝ) ≤ aLo := by exact_mod_cast min_le_right _ _
          have h2 : (bHi : ℝ) < ω e := by exact_mod_cast he.1.2
          linarith
        have hsumW : ∑ e ∈ W, (ω e : ℝ) = segCost ω z 0 l := by
          rw [hW]
          have := sum_toSub (T := T) (segEdges_subset_tFinset hz hD) ω
          rw [this, sum_segEdges hz hsimp ω le_rfl]
        have hdiff : ((Hs.filter fun e => (z' e).1 = true).card : ℝ) * ((bHi : ℝ) - aLo) ≤
            ∑ e ∈ W, ((ω e : ℝ) - lowerAll bHi aLo (T.restrict ω, z') e) := by
          calc ((Hs.filter fun e => (z' e).1 = true).card : ℝ) * ((bHi : ℝ) - aLo)
              = ∑ _e ∈ Hs.filter (fun e => (z' e).1 = true), ((bHi : ℝ) - aLo) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ e ∈ Hs.filter (fun e => (z' e).1 = true),
                ((ω e : ℝ) - lowerAll bHi aLo (T.restrict ω, z') e) :=
                Finset.sum_le_sum hsave_e
            _ ≤ ∑ e ∈ W, ((ω e : ℝ) - lowerAll bHi aLo (T.restrict ω, z') e) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by
                  linarith [hlow_le e]
        rw [Finset.sum_sub_distrib, hsumW] at hdiff
        have hab' : (0 : ℝ) ≤ (bHi : ℝ) - aLo := by
          have : (aLo : ℝ) < bHi := by exact_mod_cast hab
          linarith
        have hcount := mul_le_mul_of_nonneg_right hz' hab'
        -- the bound of the witness family
        have hr : |rc b (z l) - rc b (z 0)| ≤ 16 * s := by
          have h1 := (hD l le_rfl).2.2
          have h2 := (hD 0 (Nat.zero_le _)).2.2
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        have hlin : linZ m₀ aR b (z l) - linZ m₀ aR b (z 0) =
            m₀ * n + aR * (rc b (z l) - rc b (z 0)) := by
          rw [linZ_sub]; congr 2; rw [hl₀, h0₀]; simp
        have hrr : -(|aR| * (16 * s)) ≤ aR * (rc b (z l) - rc b (z 0)) := by
          have := abs_mul aR (rc b (z l) - rc b (z 0))
          have h3 := neg_abs_le (aR * (rc b (z l) - rc b (z 0)))
          have h4 : |aR| * |rc b (z l) - rc b (z 0)| ≤ |aR| * (16 * s) := by gcongr
          linarith
        have hsave' : (K + 16 * |aR| + 1) * s ≤ ((bHi : ℝ) - aLo) * (θ * H * s / 2) := by
          have := mul_le_mul_of_nonneg_right hsave (Nat.cast_nonneg (α := ℝ) s)
          nlinarith
        have hcost' : segCost ω z 0 l < m₀ * n + K * s := lt_of_le_of_lt hcost hcost₀
        rw [hlin]
        nlinarith
    have h1 : (1 : ℝ≥0∞) ≤ ν (Prod.mk (T.restrict ω) ⁻¹' S') + ν Low := by
      calc (1 : ℝ≥0∞) = ν univ := measure_univ.symm
        _ ≤ ν (Lowᶜ ∪ Low) := by rw [compl_union_self]
        _ ≤ ν Lowᶜ + ν Low := measure_union_le _ _
        _ ≤ ν (Prod.mk (T.restrict ω) ⁻¹' S') + ν Low := add_le_add (measure_mono hcompl) le_rfl
    exact h1.trans (add_le_add le_rfl hLow_le)
  -- integrate
  have hint : P (crossEvent m₀ b K s n \ fewHighEvent bHi θ s n) ≤
      ∫⁻ y, g y ∂(Measure.pi fun _ : T => F) + c := by
    have hmeasf : AEMeasurable (fun ω : Config => g (T.restrict ω) + c) P :=
      ((hgm.comp hrm).add measurable_const).aemeasurable
    calc P (crossEvent m₀ b K s n \ fewHighEvent bHi θ s n)
        ≤ P {ω | 1 ≤ g (T.restrict ω) + c} := measure_mono fun ω hω => key ω hω
      _ ≤ (∫⁻ ω, (g (T.restrict ω) + c) ∂P) / 1 := meas_ge_le_lintegral_div hmeasf one_ne_zero
          ENNReal.one_ne_top
      _ = ∫⁻ y, g y ∂(Measure.pi fun _ : T => F) + c := by
          rw [div_one, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
            mul_one, ← lintegral_map hgm hrm, hmap]
  have hprod : ∫⁻ y, g y ∂(Measure.pi fun _ : T => F) =
      Measure.pi (fun _ : T => F.withDensity (Lden F bHi aLo ε)) F' := by
    rw [← map_lowerAll ε hab hL, Measure.map_apply measurable_lowerAll hF'm,
      Measure.prod_apply hS'm]
  have hPF : Measure.pi (fun _ : T => F) F' ≤ P (fastEvent m₀ aR b 1 8 1 s n) := by
    rw [← hmap, Measure.map_apply hrm hF'm, hF', preimage_pathEv hfin hFamT]
    exact measure_mono pathEvent_famF_subset
  have hchi := measure_lowered_le ε (T := T) hab hL hF'm
  rw [Fintype.card_coe] at hchi
  calc P (crossEvent m₀ b K s n)
      ≤ P (fewHighEvent bHi θ s n ∪ (crossEvent m₀ b K s n \ fewHighEvent bHi θ s n)) :=
        measure_mono fun ω hω => by
          by_cases h : ω ∈ fewHighEvent bHi θ s n
          · exact Or.inl h
          · exact Or.inr ⟨hω, h⟩
    _ ≤ P (fewHighEvent bHi θ s n) + P (crossEvent m₀ b K s n \ fewHighEvent bHi θ s n) :=
        measure_union_le _ _
    _ ≤ P (fewHighEvent bHi θ s n) + (∫⁻ y, g y ∂(Measure.pi fun _ : T => F) + c) :=
        add_le_add le_rfl hint
    _ ≤ P (fewHighEvent bHi θ s n) + c + P (fastEvent m₀ aR b 1 8 1 s n) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (1 + (ε : ℝ) ^ 2 * kappa F bHi aLo) ^ T.card) ^ (1 / 2 : ℝ) := by
        rw [hprod, show ∀ a b d : ℝ≥0∞, a + (b + d) = a + d + b from fun a b d => by ring]
        gcongr
        exact hchi.trans (by gcongr)

end AhlbergHoffman.R413
