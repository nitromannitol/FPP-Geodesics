/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Glue.Events

/-!
# Characteristic scales and the good-scale statement

Three analytic inputs are stated here as statements:

* `Lemma6Statement`: `P(E(s, s³)) → 0` along dyadic `s`;
* `ShortCrossStatement`: `P(E(s, n)) → 1` jointly as `s → ∞` and `1 ≤ n ≤ C s`;
* `Lemma8Statement` (the deficient-path lemma, with the multiscale hypothesis made explicit): if at
  scales `s = 2^k`, `L = 2^m`, `m ≤ 3k`, `m - k` large, every level `j ≥ 1` of the multiscale grid has
  `P(E(2^{k-j}, l_j)) > q₀`, then the deficient-path event has small probability.

From these, `goodScaleStatement_of` proves `GoodScaleStatement`: with `L_k` the first dyadic `n`
with `P(E(2^k, n)) ≤ q₀` (the characteristic scale), the strict record minima of `L_k 2^{-4k}` satisfy the
record condition, hence the multiscale hypothesis at every level, and at a large record index the
deficient-path lemma and the definition of `L_k` give the bound on the block events, while
`s, L/s → ∞` give the scale conditions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

/-- `E(s, n)` for the shape norm `μ` in the direction `(1, b)`, with `m₀ = μ(1, b)` and
`K = 100 (1 + |a₋| + |a₊|)`. -/
noncomputable abbrev Ecross (μ : PlaneNorm) (b : ℝ) (s n : ℕ) : Set Config :=
  crossEvent (μ.1 (dirVec b)) b (constK (aLeft μ.1 b) (aRight μ.1 b)) s n

/-- **Long crossings are rare**: `P(E(s, s³)) → 0` for dyadic `s → ∞`. -/
def Lemma6Statement : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    IsIIDWeights P F → (∀ x : ℝ≥0, F {x} = 0) → ∀ μ : PlaneNorm, IsShapeNorm P μ →
      ∀ b : ℝ, |b| ≤ 1 →
        Tendsto (fun k : ℕ => P (Ecross μ b (2 ^ k) (2 ^ (3 * k)))) atTop (𝓝 0)

/-- **Short crossings**: for every `C`, `P(E(s, n)) → 1` jointly for
`s → ∞` and `1 ≤ n ≤ C s`. -/
def ShortCrossStatement : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    IsIIDWeights P F → (∀ x : ℝ≥0, F {x} = 0) → ∀ μ : PlaneNorm, IsShapeNorm P μ →
      ∀ b : ℝ, |b| ≤ 1 → ∀ C : ℝ, ∀ δ : ℝ≥0∞, 0 < δ →
        ∃ s₀ : ℕ, ∀ s n : ℕ, s₀ ≤ s → 1 ≤ n → (n : ℝ) ≤ C * s → P (Ecross μ b s n)ᶜ ≤ δ

/-- **The deficient-path lemma**, with the multiscale hypothesis explicit: for scales `s = 2^k`,
`L = 2^m` with `m ≤ 3k` (so `L ≤ s³`) and `m - k ≥ d₀`, if every level `1 ≤ j ≤ ⌈(m-1)/4⌉`
of the multiscale grid has `P(E(w_j, l_j)) > q₀` with `w_j = 2^{k-j}`, `l_j = 2^{max(0, m-4j-1)}`, then the
probability of a path in `{|x| ≤ A L, |r| ≤ R s}` with `H_+ < -εs` or `H_- < -εs` is small. -/
def Lemma8Statement : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    IsIIDWeights P F → (∀ x : ℝ≥0, F {x} = 0) → ∀ μ : PlaneNorm, IsShapeNorm P μ →
      ∀ b : ℝ, |b| ≤ 1 → ∀ q₀ : ℝ≥0∞, 0 < q₀ → ∀ A R ε : ℝ, 0 < A → 0 < R → 0 < ε →
        ∀ δ : ℝ≥0∞, 0 < δ → ∃ k₀ d₀ : ℕ, ∀ k m : ℕ, k₀ ≤ k → k + d₀ ≤ m → m ≤ 3 * k →
          (∀ j : ℕ, 1 ≤ j → 4 * j ≤ m + 2 →
            q₀ < P (Ecross μ b (2 ^ (k - j)) (2 ^ (m - 4 * j - 1)))) →
          P (defEvent (μ.1 (dirVec b)) (aLeft μ.1 b) (aRight μ.1 b) b A R ε (2 ^ m) (2 ^ k)) ≤ δ

/-! ### The characteristic scales `L_k` -/

section Scales

variable (pE : ℕ → ℕ → ℝ≥0∞) (q : ℝ≥0∞)

open Classical in
/-- The exponent of the characteristic scale: `L_k = 2^{mExp k}` is the first dyadic `n` with
`pE k n ≤ q`, where `pE k i = P(E(2^k, 2^i))` (`0` if there is none). -/
noncomputable def mExp (k : ℕ) : ℕ := if h : ∃ i, pE k i ≤ q then Nat.find h else 0

variable {pE q}

theorem mExp_spec {k : ℕ} (h : ∃ i, pE k i ≤ q) : pE k (mExp pE q k) ≤ q := by
  rw [mExp, dite_eq_left_of_eq_true (eq_true h)]; exact Nat.find_spec h

theorem lt_of_lt_mExp {k i : ℕ} (h : ∃ i, pE k i ≤ q) (hi : i < mExp pE q k) : q < pE k i := by
  rw [mExp, dite_eq_left_of_eq_true (eq_true h)] at hi
  exact not_le.1 (Nat.find_min h hi)

theorem mExp_le {k i : ℕ} (h : pE k i ≤ q) : mExp pE q k ≤ i := by
  have h' : ∃ i, pE k i ≤ q := ⟨i, h⟩
  rw [mExp, dite_eq_left_of_eq_true (eq_true h')]
  exact Nat.find_min' h' h

theorem lt_mExp {k d : ℕ} (h : ∃ i, pE k i ≤ q) (hd : ∀ i ≤ d, q < pE k i) : d < mExp pE q k := by
  by_contra hle
  push Not at hle
  exact absurd (mExp_spec h) (not_le.2 (hd _ hle))

/-- Strict record minima of `mExp k - 4k` among the indices `≥ k₁`. -/
def IsRecord (k₁ k : ℕ) : Prop :=
  k₁ ≤ k ∧ ∀ k', k₁ ≤ k' → k' < k → (mExp pE q k : ℤ) - 4 * k < (mExp pE q k' : ℤ) - 4 * k'

/-- If `mExp k ≤ 3k` for `k ≥ k₁`, the record indices are unbounded. -/
theorem exists_isRecord {k₁ : ℕ} (h3 : ∀ k ≥ k₁, mExp pE q k ≤ 3 * k) (N : ℕ) :
    ∃ k, N ≤ k ∧ IsRecord (pE := pE) (q := q) k₁ k := by
  set N' := max N k₁ with hN'
  have hex : ∃ k, N' < k ∧ (mExp pE q k : ℤ) - 4 * k < -4 * N' :=
    ⟨4 * N' + 1, by omega, by have := h3 (4 * N' + 1) (by omega); omega⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, fun k' hk' hlt => ?_⟩
  · have := (Nat.find_spec hex).1; omega
  · have := (Nat.find_spec hex).1; omega
  · have hspec := (Nat.find_spec hex).2
    rcases le_or_gt k' N' with hle | hgt
    · omega
    · have := Nat.find_min hex hlt
      simp only [not_and, not_lt] at this
      have := this hgt
      omega

end Scales

/-! ### The good-scale statement -/

theorem constK_ineq {aL aR η a : ℝ} (s : ℝ) (hs : 1 ≤ s) (hη : η ≤ 1) (ha : a = (aL + aR) / 2) :
    3 * η * s + 2 * |a| * (s + 1) < constK aL aR * s := by
  have h1 : |a| ≤ (|aL| + |aR|) / 2 := by
    rw [ha, abs_div, abs_two]
    have := abs_add_le aL aR
    linarith
  have h2 : 0 ≤ |aL| + |aR| := by positivity
  have h3 : 2 * |a| * (s + 1) ≤ (|aL| + |aR|) * (2 * s) := by nlinarith [abs_nonneg a]
  have h4 : 3 * η * s ≤ 3 * s := by nlinarith
  rw [constK]
  nlinarith

/-- **The good-scale statement**: long crossings are rare, short crossings are likely, and the
deficient-path lemma holds; together they give the good-scale statement. -/
theorem goodScaleStatement_of (h6 : Lemma6Statement) (hsc : ShortCrossStatement)
    (h8 : Lemma8Statement) : GoodScaleStatement := by
  intro P _ F _ hP hF μ hμ b hb _hcorner η hη hη8 hη1 q₀ hq₀
  set m₀ := μ.1 (dirVec b) with hm₀
  set aL := aLeft μ.1 b with haL
  set aR := aRight μ.1 b with haR
  set K := constK aL aR with hK
  set a := (aL + aR) / 2 with ha
  set q : ℝ≥0∞ := min q₀ (1 / 4) with hq
  have hqpos : 0 < q := lt_min hq₀ (by simp)
  have hqq₀ : q ≤ q₀ := min_le_left _ _
  have hq4 : q ≤ 1 / 4 := min_le_right _ _
  set pE : ℕ → ℕ → ℝ≥0∞ := fun k i => P (Ecross μ b (2 ^ k) (2 ^ i)) with hpE
  -- Lemma 6: existence of `L_k`
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
    ((h6 P F hP hF μ hμ b hb).eventually (gt_mem_nhds hqpos))
  have hex : ∀ k ≥ k₁, ∃ i, pE k i ≤ q := fun k hk => ⟨3 * k, (hk₁ k hk).le⟩
  have h3 : ∀ k ≥ k₁, mExp pE q k ≤ 3 * k := fun k hk => mExp_le (hk₁ k hk).le
  -- short crossings: `L_k / 2^k → ∞`
  have hshort : ∀ d : ℕ, ∃ k₂, ∀ k ≥ k₂, ∀ i ≤ k + d, q < pE k i := by
    intro d
    obtain ⟨s₀, hs₀⟩ := hsc P F hP hF μ hμ b hb (2 ^ d) (1 / 4) (by simp)
    refine ⟨s₀, fun k hk i hi => ?_⟩
    have hs : s₀ ≤ 2 ^ k := hk.trans (Nat.lt_two_pow_self).le
    have hn : ((2 ^ i : ℕ) : ℝ) ≤ 2 ^ d * ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hc := hs₀ (2 ^ k) (2 ^ i) hs (Nat.one_le_two_pow) hn
    have hsum : (1 : ℝ≥0∞) ≤ pE k i + 1 / 4 := by
      calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
        _ = P (Ecross μ b (2 ^ k) (2 ^ i) ∪ (Ecross μ b (2 ^ k) (2 ^ i))ᶜ) := by
            rw [union_compl_self]
        _ ≤ P (Ecross μ b (2 ^ k) (2 ^ i)) + P (Ecross μ b (2 ^ k) (2 ^ i))ᶜ :=
            measure_union_le _ _
        _ ≤ pE k i + 1 / 4 := add_le_add le_rfl hc
    by_contra hle
    push Not at hle
    have h1 : pE k i + 1 / 4 ≤ 1 / 4 + 1 / 4 := add_le_add (hle.trans hq4) le_rfl
    rw [ENNReal.div_add_div_same] at h1
    have h2 : (1 + 1 : ℝ≥0∞) / 4 < 1 := by
      rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num
    exact absurd (hsum.trans h1) (not_le.2 h2)
  obtain ⟨k₂, hk₂⟩ := hshort 0
  -- constants for (8.3)
  have hm₀pos : 0 < m₀ := by
    have hne : μ.1 (dirVec b) ≠ 0 := fun h => dirVec_ne_zero b (μ.2 _ h)
    exact lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
  obtain ⟨d₃, hd₃⟩ : ∃ d : ℕ, η + 2 * |a| < 2 * m₀ * 2 ^ d := by
    obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ((η + 2 * |a|) / (2 * m₀)) (by norm_num : (1 : ℝ) < 2)
    refine ⟨d, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hd
    linarith
  obtain ⟨k₀, d₀, h8'⟩ := h8 P F hP hF μ hμ b hb q hqpos 4 4 η (by norm_num) (by norm_num) hη q
    hqpos
  obtain ⟨k₄, hk₄⟩ := hshort (max d₀ d₃)
  set X := max |m₀ - a * b| |a| with hX
  set k₅ := ⌈X / η⌉₊ with hk₅
  obtain ⟨k, hkN, hrec⟩ := exists_isRecord (pE := pE) (q := q) h3
    (max (max k₀ (4 * max k₁ k₂ + 2)) (max k₄ (k₅ + 1)))
  have hk₁k : k₁ ≤ k := hrec.1
  set m := mExp pE q k with hm
  have hm3 : m ≤ 3 * k := h3 k hk₁k
  have hmk : k + max d₀ d₃ < m := lt_mExp (hex k hk₁k) (hk₄ k (by omega))
  have hmulti : ∀ j : ℕ, 1 ≤ j → 4 * j ≤ m + 2 → q < pE (k - j) (m - 4 * j - 1) := by
    intro j hj1 hj
    have hk' : max k₁ k₂ ≤ k - j := by omega
    have hrec' := hrec.2 (k - j) (by omega) (by omega)
    have hpos : k - j < mExp pE q (k - j) :=
      lt_mExp (hex (k - j) (by omega)) (fun i hi => hk₂ (k - j) (by omega) i (by omega))
    refine lt_of_lt_mExp (hex (k - j) (by omega)) ?_
    have e : ((k - j : ℕ) : ℤ) = k - j := by omega
    rw [e] at hrec'
    omega
  have hdef := h8' k m (by omega) (by omega) hm3 hmulti
  -- the scales `s = 2^k`, `L = 2^m`
  have hs1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hkR : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hL : (2 : ℝ) ^ d₃ * ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨2 ^ m, 2 ^ k, ⟨hb, Nat.one_le_two_pow, ?_, apply_nonneg _ _, aLeft_le_aRight _ _, hη,
    hη8, ?_, ?_, constK_ineq _ hs1 hη1 rfl⟩, fun p => ⟨?_, ?_⟩⟩
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have h1 : X / η ≤ k₅ := Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    have h2 : (k₅ : ℝ) ≤ k := by exact_mod_cast (show k₅ ≤ k by omega)
    calc X ≤ k₅ * η := h1
      _ ≤ k * η := by gcongr
      _ ≤ ((2 ^ k : ℕ) : ℝ) * η := by gcongr
      _ = η * ((2 ^ k : ℕ) : ℝ) := mul_comm _ _
  · have h1 : 2 * m₀ * (2 ^ d₃ * ((2 ^ k : ℕ) : ℝ)) ≤ 2 * m₀ * ((2 ^ m : ℕ) : ℝ) := by gcongr
    have h2 : (η + 2 * |a|) * ((2 ^ k : ℕ) : ℝ) < 2 * m₀ * 2 ^ d₃ * ((2 ^ k : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_right hd₃ (by positivity)
    have h3' : |a| * (((2 ^ k : ℕ) : ℝ) + 1) ≤ 2 * |a| * ((2 ^ k : ℕ) : ℝ) := by
      nlinarith [abs_nonneg a]
    nlinarith
  · exact (measure_famI_le hP _ _ _ _ _ _ _ p).trans (hdef.trans hqq₀)
  · exact (measure_famII_le hP _ _ _ _ _ p).trans ((mExp_spec (hex k hk₁k)).trans hqq₀)

end AhlbergHoffman.R413
