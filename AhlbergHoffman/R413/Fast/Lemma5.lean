/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Fast.Bounds

/-!
# Fast crossings in a polynomial window are rare

`lemma5Statement : Lemma5Statement`. Proof: if the probability of the fast-crossing event (`fastEvent`)
stayed above `δ` along scales `s → ∞`, `n / s → ∞`, `n ≤ s^{C₀}`, choose in order the
dependence modulus `K` (from `A`), the percolation threshold `ζ = 2^{-16K²}`, the number `N` of
parallel trials with `(1 - δ)^N ≤ ζ/8`, the one-sided contact slope `t₀` from the one-sided expansion for the
tolerance `ε / (288 N (R + 1))`, and the connector gap `d = D s` with `D ≥ 72 N (R + 1) / t₀`.
At one sufficiently large member `(s, n)` of the sequence, with holes of size `⌊√s⌋`, every site
event fails with probability at most `6 ζ/8` (`OK.measure_site_compl_le`), the sites are local
and separated (`OK.disjoint_T`), and `OK.false_of_sites` gives the contradiction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Convex

namespace FP

/-- **The contradiction at one scale**, from bounds on the four failure modes of a site. -/
theorem OK.false_of_scale {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    {Θ : FP} (h : Θ.OK) {a ε : ℝ} (ha : a = aLeft μ.1 Θ.b ∨ a = aRight μ.1 Θ.b) (hε : 0 < ε)
    {K : ℕ} (hKA : 2 * Θ.A + 6 ≤ K) (hK7 : 7 ≤ K) {M : ℝ≥0} {h₀ : ℕ}
    (hhw : Θ.hw = 2 * h₀ + 1) (hspan : 4 * h₀ + 2 < Θ.n)
    (hlip : (|μ.1 (dirVec Θ.b)| + 2 * |a|) * (2 * h₀ + 1) * 2 ≤ ε * Θ.s / 4)
    {β : ℝ≥0∞} (h6β : 6 * β ≤ (2⁻¹ : ℝ≥0∞) ^ (16 * K ^ 2))
    (hH : ∀ v, P {ω | ∃ y ∈ Θ.box v, ¬ SmallAt (badSet M ω) h₀ y} ≤ β)
    (hS : ∀ v, P (⋂ k ∈ Finset.range Θ.N,
      (Θ.stripEv (μ.1 (dirVec Θ.b)) a ε (Θ.anchor v k))ᶜ) ≤ β)
    (hL4 : ∀ v v', (v' = v + (1, 0) ∨ v' = v + (0, 1)) →
      P {ω | ∃ p ∈ Θ.winE v ∪ Θ.winS v', ∃ q ∈ Θ.winE v ∪ Θ.winS v',
        p ∈ usableSet (badSet M ω) ∧ q ∈ usableSet (badSet M ω) ∧
          ω ∉ tubeEvent μ (ε / 8 * Θ.s) (1 * Θ.s) p q} ≤ β)
    (hslope : ∀ v v', (v' = v + (1, 0) ∨ v' = v + (0, 1)) → ∀ p ∈ Θ.winE v, ∀ q ∈ Θ.winS v',
      μ.1 (toPlane q - toPlane p) ≤
        linZ (μ.1 (dirVec Θ.b)) a Θ.b q - linZ (μ.1 (dirVec Θ.b)) a Θ.b p + ε * Θ.s / 8) :
    False := by
  have hK1 : 1 ≤ K := by omega
  have hRUhw : 2 * h₀ + 1 ≤ Θ.hw := hhw.ge
  refine h.false_of_sites (M := M) (RU := 2 * h₀ + 1) hP hμ ha hε hK1
    (fun v w hvw h1 h2 => h.disjoint_T hKA hK7 hvw h1 h2) (fun v => ?_)
    (fun v => (h.measure_site_compl_le (μ := μ) rfl hRUhw hspan hlip v (hH v) (hS v)
      (hL4 v) (hslope v)).trans h6β)
  exact ((measurableSet_trial (fun p hp y hy => h.supBall_winS hRUhw hp hy)
    (fun p hp y hy => h.supBall_winE hRUhw hp hy)).inter
    (measurableSet_conn (fun p hp y hy => h.supBall_winE hRUhw hp hy)
      (fun p hp y hy => h.supBall_winS_next hRUhw (Or.inl rfl) hp hy))).inter
    (measurableSet_conn (fun p hp y hy => h.supBall_winE hRUhw hp hy)
      (fun p hp y hy => h.supBall_winS_next hRUhw (Or.inr rfl) hp hy))

end FP

/-- **Fast crossings of polynomial length are rare.** -/
theorem lemma5Statement : Lemma5Statement := by
  intro P _ F _ hP _hF μ hμ b hb a ha A R ε hA hR hε C₀ δ hδ
  by_contra hcon
  push Not at hcon
  have hδ1 : δ < 1 := by
    obtain ⟨s, n, -, -, -, hlt⟩ := hcon 0 0
    exact hlt.trans_le prob_le_one
  set m₀ := μ.1 (dirVec b) with hm₀
  -- the dependence modulus and the percolation threshold
  set K : ℕ := ⌈2 * A⌉₊ + 7 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hK7 : 7 ≤ K := by omega
  have hKA : 2 * A + 6 ≤ K := by
    have := Nat.le_ceil (2 * A)
    rw [hKdef]; push_cast; linarith
  set ζ : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (16 * K ^ 2) with hζ
  have hζt : ζ ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hζpos : ζ ≠ 0 := by simp [hζ]
  set β : ℝ≥0∞ := ζ / 8 with hβ
  have hβpos : 0 < β := ENNReal.div_pos hζpos (by norm_num)
  have hβt : β ≠ ⊤ := ENNReal.div_ne_top hζt (by norm_num)
  have h6β : 6 * β ≤ ζ := by
    calc 6 * β ≤ 8 * (ζ / 8) := by rw [hβ]; gcongr; norm_num
      _ = ζ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  -- the number of parallel trials
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (1 - δ) ^ (N' + 1) ≤ β := by
    have hlt : 1 - δ < 1 := ENNReal.sub_lt_self (by norm_num) (by norm_num) hδ.ne'
    have := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (this.eventually (Iic_mem_nhds hβpos))
    exact ⟨N', hN' (N' + 1) (by omega)⟩
  set N : ℕ := N' + 1 with hNdef
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  -- the expansion (4.2)
  set ε'' : ℝ := ε / (288 * N * (R + 1)) with hε''
  have hε''pos : 0 < ε'' := by positivity
  obtain ⟨t₀, ht₀, Hsl⟩ := sub_suppFun_le_of_slope (μ := μ.1) b hε''pos
  obtain ⟨σ, hσ, hsl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ Q : Plane, 0 < Q 0 →
      0 < σ * (Q 1 - b * Q 0) → σ * (Q 1 - b * Q 0) ≤ t₀ * Q 0 →
        μ.1 Q - suppFun μ.1 b a Q ≤ ε'' * (σ * (Q 1 - b * Q 0)) := by
    rcases ha with rfl | rfl
    · refine ⟨-1, Or.inr rfl, fun Q hQ0 hpos hle => ?_⟩
      have h1 : Q 1 - b * Q 0 < 0 := by linarith
      have := (Hsl Q hQ0).2 h1 (by linarith)
      linarith
    · refine ⟨1, Or.inl rfl, fun Q hQ0 hpos hle => ?_⟩
      have := (Hsl Q hQ0).1 (by linarith) (by linarith)
      linarith
  -- the connector gap
  set D : ℕ := ⌈72 * N * (R + 1) / t₀⌉₊ + 4 with hDdef
  have hD4 : 4 ≤ D := by omega
  have hDt : 72 * N * (R + 1) ≤ t₀ * D := by
    have h1 := Nat.le_ceil (72 * N * (R + 1) / t₀)
    rw [div_le_iff₀ ht₀] at h1
    have h2 : ((⌈72 * N * (R + 1) / t₀⌉₊ : ℕ) : ℝ) ≤ D := by
      rw [hDdef]; push_cast; linarith
    nlinarith
  -- the network and Lemma 4
  obtain ⟨M, hNet⟩ := exists_netOK F
  obtain ⟨sL, hsL⟩ := lemma4 (μ := μ) hP hμ hNet (D := 2 * D + 60 * N * (R + 1) + 8) (η := ε / 8)
    (δ := 1) (by positivity) one_pos hβpos
  -- the hole asymptotics
  set Cb : ℝ := (2 * A + 9) * (2 * A + 11 + 6 * (12 * N * (R + 1))) * 16 with hCb
  obtain ⟨sH, hsH⟩ := exists_sqrt_bound Cb (2 * C₀) (c := β.toReal)
    (ENNReal.toReal_pos hβpos.ne' hβt)
  -- the square-root slack
  set Lip : ℝ := |m₀| + 2 * |a| with hLip
  set c₁ : ℕ := ⌈24 * Lip / ε⌉₊ + 12 with hc₁
  -- one scale of the sequence
  obtain ⟨s, n, hs, hn, hnC, hfast⟩ := hcon (max (max ⌈sL⌉₊ sH) (max (c₁ ^ 2) 4)) (D + 5)
  have hsL' : sL ≤ (s : ℝ) := by
    have h1 : ⌈sL⌉₊ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
    exact (Nat.le_ceil sL).trans (by exact_mod_cast h1)
  have hsH' : sH ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hsc : c₁ ^ 2 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hs4 : 4 ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  set h₀ := Nat.sqrt s with hh₀
  have hch : c₁ ≤ h₀ := Nat.le_sqrt'.2 hsc
  have hh12 : 12 ≤ h₀ := by omega
  have hsq : h₀ * h₀ ≤ s := Nat.sqrt_le s
  have hc₁h : c₁ * h₀ ≤ s := (Nat.mul_le_mul_right _ hch).trans hsq
  have hhw : 2 * h₀ + 1 ≤ s := by nlinarith
  have hspan : 4 * h₀ + 2 < n := by nlinarith
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hlip : Lip * (2 * h₀ + 1) * 2 ≤ ε * s / 4 := by
    have h1 : 24 * Lip / ε ≤ c₁ := by
      have := Nat.le_ceil (24 * Lip / ε); rw [hc₁]; push_cast; linarith
    rw [div_le_iff₀ hε] at h1
    have h2 : (c₁ : ℝ) * h₀ ≤ s := by exact_mod_cast hc₁h
    have h3 : (1 : ℝ) ≤ h₀ := by exact_mod_cast (show 1 ≤ h₀ by omega)
    have hL0 : 0 ≤ Lip := by positivity
    have h4 : 24 * Lip * h₀ ≤ ε * s := by
      calc 24 * Lip * h₀ ≤ c₁ * ε * h₀ := by gcongr
        _ = ε * (c₁ * h₀) := by ring
        _ ≤ ε * s := by gcongr
    nlinarith
  -- the parameters
  have hd : D * s + 4 * s + 4 ≤ n := by nlinarith
  have h : FP.OK ⟨b, σ, A, R, s, n, D * s, N, 2 * h₀ + 1⟩ :=
    ⟨hb, hσ, hA, hR, (show 1 ≤ s by omega), hN1, hhw, hd⟩
  refine h.false_of_scale (M := M) (h₀ := h₀) (β := β) hP hμ ha hε hKA hK7 rfl hspan hlip h6β
    (fun v => h.measure_holes_le hP hNet hnC hβt (hsH s hsH') v)
    (fun v => (h.measure_strips_le hP (p₀ := δ) hfast.le v).trans hN')
    (fun v v' hv' => hsL s hsL' _ fun p hp q hq => (h.diam_win hv' hp hq).trans ?_)
    (fun v v' hv' p hp q hq => ?_)
  · show 2 * ((D * s : ℕ) : ℝ) + 5 * (12 * N * ((R + 1) * s)) + 8 * s ≤
      (2 * D + 60 * N * (R + 1) + 8) * s
    push_cast; ring_nf; exact le_rfl
  · have hd4 : 4 * (s : ℝ) ≤ ((D * s : ℕ) : ℝ) := by
      push_cast
      have : (4 : ℝ) ≤ D := by exact_mod_cast hD4
      nlinarith
    have ht6 : 6 * (12 * N * ((R + 1) * s)) ≤ t₀ * ((D * s : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ s := by positivity
      nlinarith
    have := h.slope_win (μ := μ) hε''pos.le hsl hd4 ht6 hv' hp hq
    have e : ε'' * (3 * (12 * N * ((R + 1) * s))) = ε * s / 8 := by
      rw [hε'']; field_simp; ring
    exact this.trans_eq (by rw [show FP.S ⟨b, σ, A, R, s, n, D * s, N, 2 * h₀ + 1⟩ =
      12 * N * ((R + 1) * s) from rfl, e])

end AhlbergHoffman.R413
