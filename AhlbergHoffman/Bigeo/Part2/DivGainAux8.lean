/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.DivGainAux7

/-!
# Helpers for P2-17: the bound on one piece of the prefix partition
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem prefix_sum_ge (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) {k : ℤ} {R : ℕ}
    {ω : TripleConfig} (h : SelProp S P k R ω) {π : Fin (R + 1) → ℤ × ℤ}
    (hπ : prefixOf S k R (S.env P k R ω) = π) {d : ℕ} (hd : d ≤ R) (hn : S.n₀ ≤ d) :
    mGain S P d ≤ ∑ e ∈ (Finset.range d).image (prefEdge R π), S.postProb P e (S.env P k R ω e) := by
  obtain ⟨hadj, hinj, hhr, hu⟩ := arm_facts S P h
  have himg : (Finset.range d).image (prefEdge R π) = (Finset.range d).image (armEdge _ hadj) :=
    Finset.image_congr fun n hn =>
      prefEdge_eq (S := S) (k := k) (R := R) (y := S.env P k R ω) hπ hadj
        (lt_of_lt_of_le (Finset.mem_range.1 hn) hd)
  rw [himg, Finset.sum_image (fun a _ b _ hab => armEdge_injective hinj hadj hab)]
  exact sum_postProb_lower S P hη (armEdge _ hadj) (S.env P k R ω) hd hn
    (fun n hn => (hhr n hn).1) hu

theorem prefix_region (S : PertSetup μ D₀) (P : Measure Config) {k : ℤ} {R : ℕ}
    {ω : TripleConfig} (h : SelProp S P k R ω) {π : Fin (R + 1) → ℤ × ℤ}
    (hπ : prefixOf S k R (S.env P k R ω) = π) {d : ℕ} (hd : d ≤ R) :
    ∀ e ∈ (Finset.range d).image (prefEdge R π), e ∈ S.region k R := by
  obtain ⟨hadj, hinj, hhr, hu⟩ := arm_facts S P h
  intro e he
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 he
  have hnR : n < R := lt_of_lt_of_le (Finset.mem_range.1 hn) hd
  rw [prefEdge_eq (S := S) (k := k) (R := R) (y := S.env P k R ω) hπ hadj hnR]
  exact (hhr n hnR).2

theorem prefix_image_eq (S : PertSetup μ D₀) (P : Measure Config) {k : ℤ} {R : ℕ}
    {ω : TripleConfig} (h : SelProp S P k R ω) {π : Fin (R + 1) → ℤ × ℤ}
    (hπ : prefixOf S k R (S.env P k R ω) = π) {d : ℕ} (hd : d ≤ R) :
    segEdges (upperArm (S.path P k R ω)) d = ↑((Finset.range d).image (prefEdge R π)) := by
  obtain ⟨hadj, hinj, hhr, hu⟩ := arm_facts S P h
  rw [segEdges_eq_image hadj]
  congr 1
  exact (Finset.image_congr fun n hn =>
      prefEdge_eq (S := S) (k := k) (R := R) (y := S.env P k R ω) hπ hadj
        (lt_of_lt_of_le (Finset.mem_range.1 hn) hd)).symm

theorem real_aux1 {m K : ℝ} (hK : 1 ≤ K) (h2 : 2 * K ≤ m) (h32 : 32 ≤ m) :
    K < m ∧ m / (m - K) ^ 2 ≤ 1 / 8 := by
  refine ⟨by linarith, ?_⟩
  have hp : 0 < (m - K) ^ 2 := by have : 0 < m - K := by linarith
                                  positivity
  rw [div_le_iff₀ hp]
  nlinarith

theorem real_aux2 {m : ℝ} (h : 8 ≤ m) : Real.exp (-m) ≤ 1 / 8 := by
  have h1 : (9 : ℝ) ≤ Real.exp 8 := by have := Real.add_one_le_exp (8 : ℝ); linarith
  have h2 : Real.exp (-m) ≤ Real.exp (-8) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-8) = 1 / Real.exp 8 := by rw [Real.exp_neg, one_div]
  rw [h3] at h2
  refine h2.trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos 8) (by norm_num)]
  linarith

open Classical in
theorem piece_bound (S : PertSetup μ D₀) (P : Measure Config) (hη : 0 < S.η) (hab : S.a₀ < S.b₀)
    (Q : Measure TripleConfig) (k : ℤ) (R R₀ K M : ℕ) (hR₀ : R₀ ≤ R) (hn₀ : S.n₀ ≤ R₀) (hK : 1 ≤ K)
    (hKM : (M : ℝ) ≤ ((S.b₀ : ℝ) - S.a₀) * K) (h8 : 8 ≤ mGain S P R₀)
    (h32 : max (2 * (K : ℝ)) 32 ≤ mGain S P R) (hpost : PostHyp S P Q k R)
    (A' : Set Config) (hA' : MeasurableSet A') (π : Fin (R + 1) → ℤ × ℤ)
    (hπ : A' ⊆ prefixOf S k R ⁻¹' {π})
    (hGae : ∀ᵐ ω ∂Q, (∀ e, S.b₀ ≤ raiseVar ω e) ∧ (S.env P k R ω ∈ A' → SelProp S P k R ω)) :
    Q (S.env P k R ⁻¹' A' ∩ {ω | ¬ (S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω)}) ≤
      ENNReal.ofReal (1 / 4) * Q (S.env P k R ⁻¹' A') := by
  have hmA : MeasurableSet (S.env P k R ⁻¹' A') := (S.measurable_env P k R) hA'
  by_cases hex : ∃ ω₀, S.env P k R ω₀ ∈ A' ∧ (∀ e, S.b₀ ≤ raiseVar ω₀ e) ∧ SelProp S P k R ω₀
  swap
  · have hnull : Q (S.env P k R ⁻¹' A') = 0 := by
      refine measure_mono_null (t := {ω | ¬ ((∀ e, S.b₀ ≤ raiseVar ω e) ∧
        (S.env P k R ω ∈ A' → SelProp S P k R ω))}) (fun ω hω hp => hex ⟨ω, hω, hp.1, hp.2 hω⟩)
        (ae_iff.1 hGae)
    refine (measure_mono inter_subset_left).trans ?_
    rw [hnull]; simp
  obtain ⟨ω₀, hA0, hZ0, hS0⟩ := hex
  have hπ0 : prefixOf S k R (S.env P k R ω₀) = π := hπ hA0
  set E1 : Finset Edge := (Finset.range R₀).image (prefEdge R π) with hE1
  set E2 : Finset Edge := (Finset.range R).image (prefEdge R π) with hE2
  have hreg1 : ∀ e ∈ E1, e ∈ S.region k R := prefix_region S P hS0 hπ0 hR₀
  have hreg2 : ∀ e ∈ E2, e ∈ S.region k R := prefix_region S P hS0 hπ0 le_rfl
  -- few raises
  have hB2 := measure_few_raises_le S P hη Q k R hpost E2 hreg2 K A' hA' (1 / 8) (by
    filter_upwards [hGae] with ω hω hωA
    obtain ⟨hZ, hSel⟩ := hω
    have hs := prefix_sum_ge S P hη (hSel hωA) (hπ hωA) (d := R) le_rfl (hn₀.trans hR₀)
    have := real_aux1 (m := ∑ e ∈ E2, S.postProb P e (S.env P k R ω e)) (K := K) (by exact_mod_cast hK)
      ((le_max_left _ _).trans (h32.trans hs)) ((le_max_right _ _).trans (h32.trans hs))
    exact this)
  have hB1 := measure_no_raise_le S P hη Q k R hpost E1 hreg1 A' hA' (1 / 8) (by
    filter_upwards [hGae] with ω hω hωA
    obtain ⟨hZ, hSel⟩ := hω
    have hs := prefix_sum_ge S P hη (hSel hωA) (hπ hωA) (d := R₀) hR₀ hn₀
    exact real_aux2 (h8.trans hs))
  -- the bad event is almost surely contained in the union
  have hsub : (S.env P k R ⁻¹' A' ∩ {ω | ¬ (S.nearRaise P R₀ k R ω ∧ (M : ℝ) ≤ S.gain P k R ω)}) ≤ᵐ[Q]
      (S.env P k R ⁻¹' A' ∩ {ω | ∀ e ∈ E1, ¬ S.ξ P e ω}) ∪
        (S.env P k R ⁻¹' A' ∩ {ω | ((E2.filter fun e => S.ξ P e ω).card) < K}) := by
    filter_upwards [hGae] with ω hω hbad
    obtain ⟨hZ, hSel⟩ := hω
    obtain ⟨hωA, hnb⟩ := hbad
    have hSel' := hSel hωA
    have hπω := hπ hωA
    have hreg2' : ∀ e ∈ E2, e ∈ S.region k R := prefix_region S P hSel' hπω le_rfl
    by_contra hnot
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq, not_or, not_and, not_not,
      not_forall, not_lt] at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨e, he, hξ⟩ := h1 hωA
    have h2' := h2 hωA
    apply hnb
    refine ⟨⟨e, ?_, hξ⟩, ?_⟩
    · rw [prefix_image_eq S P hSel' hπω hR₀]; exact he
    · have hg := gain_sum_ge S P hZ E2 hreg2'
      have hgain : S.gain P k R ω = ∑ e ∈ E2, ((S.env P k R ω e : ℝ) - baseEnv ω e) := by
        unfold PertSetup.gain
        rw [prefix_image_eq S P hSel' hπω le_rfl, finsum_mem_coe_finset]
      rw [hgain]
      have hgpos : 0 ≤ (S.b₀ : ℝ) - S.a₀ := by
        have : (S.a₀ : ℝ) < S.b₀ := by exact_mod_cast hab
        linarith
      calc (M : ℝ) ≤ ((S.b₀ : ℝ) - S.a₀) * K := hKM
        _ ≤ ((S.b₀ : ℝ) - S.a₀) * ((E2.filter fun e => S.ξ P e ω).card : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast h2') hgpos
        _ ≤ _ := hg
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  calc _ ≤ ENNReal.ofReal (1 / 8) * Q (S.env P k R ⁻¹' A') + ENNReal.ofReal (1 / 8) * Q (S.env P k R ⁻¹' A') :=
        add_le_add hB1 hB2
    _ = ENNReal.ofReal (1 / 4) * Q (S.env P k R ⁻¹' A') := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

end AhlbergHoffman.Bigeo.Part2
