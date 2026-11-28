/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimate
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.Continuation
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.JoiningAux

/-!
# (N): joining a whole narrower crossing

Source: Part I, Section 5, (N) (joining a whole narrower crossing).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **(N): joining a whole narrower crossing** (Part I, Section 5). Under the broader law, let `q ∈ (0, 1]` and `L` be a
rare length: `L(s) ≥ 1` and `P(E(s, n)) > q` for `1 ≤ n < L(s)` for all large `s`, and `L(s)/s → ∞`. Then for all
`A, R, ε > 0` there is an integer base `B ≥ 2` such that, along the pairs of scales `w = B^(j-1)`, `s = B^j` with
`L(s) ≤ B^4 L(w)`, the probability that a path in `{|x| ≤ A L(s), |r| ≤ R s}` has `H_+ < -ε s` or `H_- < -ε s`
tends to zero. -/
theorem exists_base_forall_measure_defEvent_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (b : ℝ) (hb : |b| ≤ 1) (q : ℝ≥0∞) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (L : ℕ → ℕ) (s₁ : ℕ) (hL1 : ∀ s : ℕ, s₁ ≤ s → 1 ≤ L s)
    (hLq : ∀ s n : ℕ, s₁ ≤ s → 1 ≤ n → n < L s → q < P (crossingEvent (μ.1 (R413.dirVec b)) b (R413.constK (R413.aLeft μ.1 b) (R413.aRight μ.1 b)) s n))
    (hLlim : Tendsto (fun s : ℕ => (L s : ℝ) / s) atTop atTop) (A R ε : ℝ) (hA : 0 < A) (hR : 0 < R)
    (hε : 0 < ε) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      L (B ^ j) ≤ B ^ 4 * L (B ^ (j - 1)) →
        P (R413.defEvent (μ.1 (R413.dirVec b)) (R413.aLeft μ.1 b) (R413.aRight μ.1 b) b A R ε (L (B ^ j))
          (B ^ j)) ≤ δ := by
  -- `hL1` is not needed: `L w ≥ 84 w` for the scales used comes from `hLlim`
  have _ := hL1
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  have hm₀pos : 0 < μ.1 (R413.dirVec b) := by
    have hne : μ.1 (R413.dirVec b) ≠ 0 := fun h => R413.dirVec_ne_zero b (μ.2 _ h)
    exact lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
  set m₀ := μ.1 (R413.dirVec b) with hm₀
  set aL := R413.aLeft μ.1 b with haL
  set aR := R413.aRight μ.1 b with haR
  set K := R413.constK aL aR with hK
  have hK0 : 0 ≤ K := by simp only [hK, R413.constK]; positivity
  -- the continuation constants of the two supports, and one constant `C` for both
  obtain ⟨C₁, w₁, hc₁⟩ := exists_measure_contEvent_ge P hP m₀ aL b K hb hm₀pos hK0 q hq0
  obtain ⟨C₂, w₂, hc₂⟩ := exists_measure_contEvent_ge P hP m₀ aR b K hb hm₀pos hK0 q hq0
  obtain ⟨C, hC0, hC₁, hC₂⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C :=
    ⟨max (max C₁ C₂) 0, le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  -- the base `B ≥ max (2, C, 4 C / ε)`
  obtain ⟨B, hB2, hCB, hCε⟩ : ∃ B : ℕ, 2 ≤ B ∧ C ≤ B ∧ 4 * C ≤ ε * B := by
    refine ⟨max 2 (max ⌈C⌉₊ ⌈4 * C / ε⌉₊), le_max_left _ _, ?_, ?_⟩
    · calc C ≤ ⌈C⌉₊ := Nat.le_ceil _
        _ ≤ _ := by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    · have h1 : 4 * C / ε ≤ ⌈4 * C / ε⌉₊ := Nat.le_ceil _
      have h2 : (⌈4 * C / ε⌉₊ : ℝ) ≤ ((max 2 (max ⌈C⌉₊ ⌈4 * C / ε⌉₊) : ℕ) : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
      rw [div_le_iff₀ hε] at h1
      nlinarith
  refine ⟨B, hB2, fun δ hδ => ?_⟩
  -- the continuation probability `p = q / 2`, the count bound `N`, and the crossing error `δ'`
  have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hq1
  have hp0 : q / 2 ≠ 0 := (ENNReal.div_pos hq0.ne' (by norm_num)).ne'
  have hptop : q / 2 ≠ ⊤ := ENNReal.div_ne_top hq_ne_top (by norm_num)
  have hp2 : (q / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hp2top : (q / 2) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hptop
  have hNtop : 2 * (JoiningAux.colBound A B C : ℝ≥0∞) ^ 2 + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
      one_ne_top⟩
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ≥0∞, δ' = (q / 2) ^ 2 * δ / (2 * (JoiningAux.colBound A B C : ℝ≥0∞) ^ 2 + 1) :=
    ⟨_, rfl⟩
  have hδ' : 0 < δ' := hδ'def ▸ ENNReal.div_pos (mul_ne_zero hp2 hδ.ne') hNtop
  obtain ⟨s₀R, hs₀R⟩ := exists_forall_measure_exists_isLPath_defect_lt_le P hP μ hμ b hb aR (Or.inr rfl)
    (R + 2) (ε / 2) (by linarith) (by linarith) δ' hδ'
  obtain ⟨s₀L, hs₀L⟩ := exists_forall_measure_exists_isLPath_defect_lt_le P hP μ hμ b hb aL (Or.inl rfl)
    (R + 2) (ε / 2) (by linarith) (by linarith) δ' hδ'
  -- the scales `j` that are large enough
  have hpow : Tendsto (fun j : ℕ => B ^ (j - 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < B)).comp (tendsto_sub_atTop_nat 1)
  have ev1 := hpow.eventually (eventually_ge_atTop (max (max w₁ w₂) (max s₁ 1)))
  have ev2 := (hLlim.comp hpow).eventually (eventually_ge_atTop (84 : ℝ))
  have ev3 : ∀ᶠ j : ℕ in atTop, max 1 (max s₀R s₀L) ≤ j := eventually_ge_atTop _
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨j₀, fun j hj hLj => ?_⟩
  obtain ⟨hwN, hw84, hjs⟩ := hj₀ j hj
  replace hw84 : (84 : ℝ) ≤ (L (B ^ (j - 1)) : ℝ) / ((B ^ (j - 1) : ℕ) : ℝ) := hw84
  have hj1 : 1 ≤ j := (le_max_left _ _).trans hjs
  have hs₀Rj : s₀R ≤ B ^ j := by
    have : j ≤ B ^ j := (Nat.lt_pow_self (by omega : 1 < B)).le
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hjs)
    omega
  have hs₀Lj : s₀L ≤ B ^ j := by
    have : j ≤ B ^ j := (Nat.lt_pow_self (by omega : 1 < B)).le
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hjs)
    omega
  have hsw : B ^ j = B * B ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = B ^ (j - 1) := ⟨_, rfl⟩
  rw [← hwdef] at hwN hw84 hsw hLj
  have hw₁ : w₁ ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hwN)
  have hw₂ : w₂ ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hwN)
  have hs₁w : s₁ ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hwN)
  have hw1 : 1 ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hwN)
  have hw84' : 84 * w ≤ L w := by
    have hwpos : (0 : ℝ) < w := by exact_mod_cast hw1
    have := (le_div_iff₀ hwpos).1 hw84
    have h84 : ((84 * w : ℕ) : ℝ) ≤ (L w : ℝ) := by push_cast; linarith
    exact_mod_cast h84
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ, h = L w / 4 := ⟨_, rfl⟩
  have h21 : 21 * w ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  have hLw : L w ≤ 4 * h + 3 := by omega
  have hcr : ∀ n : ℕ, h ≤ n + 20 * w → n ≤ 2 * h + 20 * w → q < P (crossingEvent m₀ b K w n) :=
    fun n h1 h2 => hLq w n hs₁w (by omega) (by omega)
  have hcontR : ∀ (v : ℤ × ℤ) (J : ℤ), v.1 + h ≤ J → J ≤ v.1 + 2 * h →
      q / 2 ≤ P (JoiningAux.contEv m₀ aR b w h C v J) := fun v J h1 h2 =>
    (hc₂ w h hw₂ h21 hcr v J h1 h2).trans (measure_mono (JoiningAux.contEv_mono m₀ aR b w h hC₂ v J))
  have hcontL : ∀ (v : ℤ × ℤ) (J : ℤ), v.1 + h ≤ J → J ≤ v.1 + 2 * h →
      q / 2 ≤ P (JoiningAux.contEv m₀ aL b w h C v J) := fun v J h1 h2 =>
    (hc₁ w h hw₁ h21 hcr v J h1 h2).trans (measure_mono (JoiningAux.contEv_mono m₀ aL b w h hC₁ v J))
  have hER := JoiningAux.sq_mul_measure_le hiid m₀ aR b A R ε C hA.le hC0 B w h (L w) (L (B ^ j)) (B ^ j) hsw
    hh1 h21 hLw hLj hCB hCε (q / 2) δ' hcontR (hs₀R (B ^ j) hs₀Rj)
  have hEL := JoiningAux.sq_mul_measure_le hiid m₀ aL b A R ε C hA.le hC0 B w h (L w) (L (B ^ j)) (B ^ j) hsw
    hh1 h21 hLw hLj hCB hCε (q / 2) δ' hcontL (hs₀L (B ^ j) hs₀Lj)
  have hfin : (q / 2) ^ 2 * P (R413.defEvent m₀ aL aR b A R ε (L (B ^ j)) (B ^ j)) ≤ (q / 2) ^ 2 * δ := by
    calc (q / 2) ^ 2 * P (R413.defEvent m₀ aL aR b A R ε (L (B ^ j)) (B ^ j))
        ≤ (q / 2) ^ 2 * (P (JoiningAux.sideEv m₀ aR b A R ε (L (B ^ j)) (B ^ j)) +
            P (JoiningAux.sideEv m₀ aL b A R ε (L (B ^ j)) (B ^ j))) := by
          gcongr
          exact (measure_mono (JoiningAux.defEvent_subset _ _ _ _ _ _ _ _ _)).trans (measure_union_le _ _)
      _ = (q / 2) ^ 2 * P (JoiningAux.sideEv m₀ aR b A R ε (L (B ^ j)) (B ^ j)) +
            (q / 2) ^ 2 * P (JoiningAux.sideEv m₀ aL b A R ε (L (B ^ j)) (B ^ j)) := mul_add _ _ _
      _ ≤ (JoiningAux.colBound A B C : ℝ≥0∞) ^ 2 * δ' + (JoiningAux.colBound A B C : ℝ≥0∞) ^ 2 * δ' :=
          add_le_add hER hEL
      _ = 2 * (JoiningAux.colBound A B C : ℝ≥0∞) ^ 2 * δ' := by ring
      _ ≤ (2 * (JoiningAux.colBound A B C : ℝ≥0∞) ^ 2 + 1) * δ' := by gcongr; exact le_self_add
      _ = (q / 2) ^ 2 * δ := by
          rw [hδ'def, mul_comm]
          exact ENNReal.div_mul_cancel (by simp) hNtop
  exact (ENNReal.mul_le_mul_iff_right hp2 hp2top).1 hfin

end AhlbergHoffman.Ordinary
