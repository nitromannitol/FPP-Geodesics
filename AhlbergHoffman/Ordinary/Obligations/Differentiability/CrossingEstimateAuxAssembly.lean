/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxUniform
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.CrossingEstimateAuxTail
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.NormExcess
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.FirstSuccess
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.StripTranslates

/-! # The first successful strip and the contradiction in mean -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- Additivity of the lattice functional on a displacement. -/
theorem linZ_sub_lattice (m a b : ℝ) (A B : ℤ × ℤ) :
    R413.linZ m a b (B - A) = R413.linZ m a b B - R413.linZ m a b A := by
  simp only [R413.linZ, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-- A lower bound on the probability of one strip gives the required geometric failure tail. -/
theorem strip_failure_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (m a b R ε π : ℝ) (hR : 0 < R) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (s : ℕ) (hs : 1 ≤ s) (i j : ℤ)
    (hprob : ENNReal.ofReal π ≤ P (stripEvent m a b R ε 0 s i j)) (L : ℕ) :
    P (⋂ l ∈ Finset.range L,
      (stripEvent m a b R ε ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) s i j)ᶜ) ≤
      ENNReal.ofReal ((1 - π) ^ L) := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  have ht := measure_iInter_compl_strip_le_pow P hiid m a b R ε hR s hs i j
    (fun l => stripEvent m a b R ε ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) s i j)
    (fun _ => rfl) L
  simp only [Nat.zero_mul, Nat.cast_zero] at ht
  apply ht.trans
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr hπ1)]
  apply pow_le_pow_left₀
  · exact bot_le
  · rw [ENNReal.ofReal_sub _ hπ0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hprob 1

/-- The crossing estimate for a specified side of the supporting functional. -/
theorem exists_scale_stripEvent_le (P : Measure Config) [IsProbabilityMeasure P]
    (hP : BroaderLaw P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (b : ℝ) (hb : |b| ≤ 1)
    (a σ : ℝ)
    (hside : (σ = 1 ∧ a = R413.aRight μ.1 b) ∨ (σ = -1 ∧ a = R413.aLeft μ.1 b))
    (R ε π : ℝ) (hR : 0 < R) (hε : 0 < ε) (hπ0 : 0 < π) (hπ1 : π ≤ 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ i j : ℤ,
      P (stripEvent (μ.1 (R413.dirVec b)) a b R ε 0 s i j) ≤ ENNReal.ofReal π := by
  classical
  let q := 1 - π
  have hq0 : 0 ≤ q := sub_nonneg.mpr hπ1
  have hq1 : q < 1 := by dsimp [q]; linarith only [hπ0]
  have hσ : |σ| = 1 := by rcases hside with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have ha : a = R413.aLeft μ.1 b ∨ a = R413.aRight μ.1 b := by
    rcases hside with ⟨_, ha⟩ | ⟨_, ha⟩
    · exact Or.inr ha
    · exact Or.inl ha
  obtain ⟨M, D, hD, C₂, sν, hν⟩ :=
    exists_normExcess_bound μ b hb a σ hside R (ε / 16) q hR (by positivity) hq0 hq1
  obtain ⟨C, hC, hL2⟩ := exists_uniform_errors_L2 P hP μ b σ R hb hσ hR D M C₂
  have hr0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hr1 : Real.sqrt q < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq0 hq1
  obtain ⟨L, hL, htail⟩ := exists_linear_geometric_tail_le (Real.sqrt q) C (ε / 8)
    (by positivity)
  obtain ⟨sΘ, hΘ⟩ := exists_uniform_errors_mean P hP μ hμ b σ R hb hσ hR D M L hD
    (ε / (16 * L)) (by positivity)
  refine ⟨max 1 (max sν sΘ), fun s hs i j => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hsν : sν ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsΘ : sΘ ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  by_contra hprob
  have hprob' : ENNReal.ofReal π ≤ P (stripEvent (μ.1 (R413.dirVec b)) a b R ε 0 s i j) :=
    (lt_of_not_ge hprob).le
  obtain ⟨ν, hνb, hνex, hνsum⟩ := hν s hsν
  let A := leftSite b σ M D s i
  let B := rightSite b σ M D s j
  let W : ℕ → Set Config := fun l =>
    stripEvent (μ.1 (R413.dirVec b)) a b R ε ((l * ⌈(2 * R + 4) * s⌉₊ : ℕ) : ℝ) s i j
  let Θ : ℕ → Config → ℝ := fun l ω =>
    columnError μ A i (columnSet b R s l i) ω + columnError μ B j (columnSet b R s l j) ω
  let X : Config → ℝ := fun ω => (passageTime ω A B : ℝ) -
    (R413.linZ (μ.1 (R413.dirVec b)) a b B - R413.linZ (μ.1 (R413.dirVec b)) a b A) + ε * s
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  have hXi : Integrable X P :=
    ((Shape.integrable_passageTime hiid hP.lintegral_sq_min_lt_top A B).sub
      (integrable_const _)).add (integrable_const _)
  have hΘi : ∀ l, Integrable (Θ l) P := fun l =>
    (integrable_columnError P hP μ A i _).add (integrable_columnError P hP μ B j _)
  have hsplice : ∀ l, ∀ ω ∈ W l, X ω ≤ Θ l ω + 2 * ν l := by
    intro l ω hω
    apply passageTime_sub_le_columnErrors μ a b R ε s _ i j l ω hω A B (ν l)
    · intro p hp hpr
      rw [← linZ_sub_lattice]
      exact hνex l (p - A) (sub_leftSite_fst b σ M D s hp)
        (Or.inl (sub_leftSite_rc b σ R M D s l _ i hpr))
    · intro p hp hpr
      rw [← linZ_sub_lattice]
      exact hνex l (B - p) (rightSite_sub_fst b σ M D s hp)
        (Or.inr (rightSite_sub_rc b σ R M D s l _ j hpr))
  have hbound := integral_le_add_tsum_of_firstSuccess P W
    (fun l => measurableSet_stripEvent _ _ _ _ _ _ _ _ _) q hq0 hq1
    (fun L => strip_failure_le P hP _ a b R ε π hR hπ0.le hπ1 s hs1 i j hprob' L)
    X hXi Θ (fun l => 2 * ν l) (fun l => C * (l + 1) * s)
    (fun l => (measurable_columnError μ A i _).add (measurable_columnError μ B j _))
    (fun l ω => add_nonneg (columnError_nonneg μ A i _ ω) (columnError_nonneg μ B j _ ω))
    hΘi (fun l => mul_nonneg (by norm_num) (hνb l).1) (fun _ => by positivity)
    hsplice (fun l => hL2 s l hs1 i j (ν l) (hνb l).1 (hνb l).2)
    (by
      have hh := (summable_linear_geometric (Real.sqrt q) C hr0 hr1).mul_right (s : ℝ)
      convert hh using 1
      ext l; ring) L
  have hlower : ε * s ≤ ∫ ω, X ω ∂P := by
    have hh := linZ_sub_le_integral P hP μ hμ a b ha A B
    dsimp [X]
    let c := R413.linZ (μ.1 (R413.dirVec b)) a b B - R413.linZ (μ.1 (R413.dirVec b)) a b A
    have hti := Shape.integrable_passageTime hiid hP.lintegral_sq_min_lt_top A B
    rw [integral_add (f := fun ω => (passageTime ω A B : ℝ) - c)
      (g := fun _ => ε * (s : ℝ)) (hti.sub (integrable_const c)) (integrable_const _),
      integral_sub (f := fun ω => (passageTime ω A B : ℝ)) (g := fun _ => c)
        hti (integrable_const c)]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change c ≤ _ at hh
    linarith only [hh]
  have hsmall : ∑ l ∈ Finset.range L, (∫ ω, Θ l ω ∂P) ≤ ε * s / 8 := by
    calc
      _ ≤ ∑ _l ∈ Finset.range L, 2 * (ε / (16 * L)) * s := by
        apply Finset.sum_le_sum
        intro l hl
        exact hΘ s hsΘ hs1 l (Finset.mem_range.1 hl) i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring
  have hnorm : ∑ l ∈ Finset.range L, (2 * ν l) * q ^ l ≤ ε * s / 8 := by
    calc
      _ = 2 * ∑ l ∈ Finset.range L, q ^ l * ν l := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
      _ ≤ 2 * (ε / 16 * s) := mul_le_mul_of_nonneg_left (hνsum L) (by norm_num)
      _ = _ := by ring
  have hlarge := htail (s : ℝ) (Nat.cast_nonneg s)
  rw [Finset.sum_add_distrib] at hbound
  have hsp : (0 : ℝ) < s := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
  nlinarith only [hlower, hbound, hsmall, hnorm, hlarge, mul_pos hε hsp]

end AhlbergHoffman.Ordinary.CrossingEstimateAux
