/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.Bigeo.Part2.Obligations.Perturb
public import AhlbergHoffman.Bigeo.Part2.Obligations.Budget
public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part2.FinalSetupAux
public import AhlbergHoffman.Bigeo.Part2.FinalSetupAux2
public import AhlbergHoffman.Bigeo.Part2.FinalSetupAux3
public import AhlbergHoffman.Bigeo.Part2.FinalCovAux
public import AhlbergHoffman.Bigeo.Part2.FinalCovAux2
public import AhlbergHoffman.Bigeo.Part2.FinalCovAux3
public import AhlbergHoffman.Bigeo.Part2.FinalBudgetAux6

/-!
# Partition refinement and the Borel event

The contradiction `p/8 ≤ l W_J / M` for arbitrarily large `M` shows that, in every chart and for every cone
offset `H₀`, the event `B(0)` (with `Ω₀` of the data, `Core/Omega`) has probability zero; and the event that a
bigeodesic exists is Borel. The proof of `Bigeo/Providers/NoBigeodesic` deduces the theorem
`no_bigeodesic` from these, the data of `Core/Omega` and the labels of bigeodesics.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

/-- **No bigeodesic through the origin with labels in a chart**: for the canonical data `S`, in
every chart `J` of its family and for every integer cone offset `H₀ ≥ 1`, the event `B(0)` (`ω ∈ Ω₀`
and an oriented bigeodesic passes through `0` with arms in `Q^±(0, H₀)` and upper label in `J \ D_J`) has
probability zero. (The proof argues by contradiction from `p = P(B(0)) > 0`.) -/
theorem measure_bigeoEvent_eq_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (hJ : J ∈ S.C) (H₀ : ℕ) (hH₀ : 1 ≤ H₀) :
    P (bigeoEvent S.Ω₀ J (S.DJ J) H₀ 0) = 0 := by
  by_contra hne
  have hp : 0 < (P (bigeoEvent S.Ω₀ J (S.DJ J) H₀ 0)).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  set p := (P (bigeoEvent S.Ω₀ J (S.DJ J) H₀ 0)).toReal with hpdef
  have hε : 0 < p / 8 := by positivity
  have := isProbabilityMeasure_edgeLaw P
  obtain ⟨a₀, b₀, hab⟩ := Part1.exists_usableThresholds P hP
  obtain ⟨Q, hQp, hQ⟩ := exists_tripleLaw P hP a₀ b₀ hab
  have hpa : 0 < (edgeLaw P (Iic a₀)).toReal := ENNReal.toReal_pos hab.2.1.ne' (measure_ne_top _ _)
  obtain ⟨C, hC⟩ := tv_bound P hP J H₀ hH₀ a₀ b₀ hab Q hQ
  obtain ⟨η, hη, hηδ, hηTV⟩ := exists_eta C (edgeLaw P (Iic a₀)).toReal (p / 8) hpa hε
  obtain ⟨n₀, hn₀, hn₀P⟩ := exists_n₀ P b₀
    (fun x n₀ hn₀ => Part1.measure_usableFrom_compl_le P hP a₀ b₀ hab x n₀ hn₀) (p / 8) hε
  obtain ⟨sel, lab, hsel⟩ := exists_selector P hP μ hμ D₀ S hS J hJ H₀
  let S' : PertSetup μ D₀ := ⟨S, J, H₀, a₀, b₀, η, n₀, sel, lab⟩
  have hS' : IsCanonicalData P μ D₀ S'.D := hS
  have hsel' : IsSelector P S'.D.Ω₀ S'.J S'.DJ S'.H₀ S'.sel S'.lab := hsel
  have hJ' : S'.J ∈ S'.D.C := hJ
  have hδ : S'.δ 0 ≤ S'.pa P / 2 := by
    have : S'.δ 0 = η / (2 * Real.log 2) := by
      simp [PertSetup.δ, S']
    rw [this]; exact hηδ
  have hmapQ : Q.map baseEnv = P := map_baseEnv P hP hab Q hQ
  -- the change of law
  have hacQ : ∀ (k : ℤ) (R : ℕ), Q.map (S'.env P k R) ≪ P := fun k R =>
    ((hC S' rfl rfl rfl rfl hη hδ).1 k R).1
  have hTV : ∀ (k : ℤ) (R : ℕ) (A : Set Config), MeasurableSet A →
      |(Q (S'.env P k R ⁻¹' A)).toReal - (P A).toReal| ≤ p / 8 := fun k R A hA =>
    ((hC S' rfl rfl rfl rfl hη hδ).1 k R).2.2 A hA |>.trans hηTV
  have hgood : ∀ (k : ℤ) (R : ℕ), 6 * (p / 8) ≤ (Q (S'.goodEvent P k R)).toReal := by
    intro k R
    have h := goodEvent_ge S' P Q hS.measurableSet_Ω₀ (p / 8) hTV k R
    have hB : P (bigeoEvent S'.D.Ω₀ S'.J S'.DJ S'.H₀ (S'.J.site k)) =
        P (bigeoEvent S.Ω₀ J (S.DJ J) H₀ 0) := (bigeoEvent_shift P hP S hS J hJ H₀ (S'.J.site k)).2.2
    have hU := hn₀P (S'.J.site k)
    rw [hB] at h
    linarith
  obtain ⟨R₀, hR₀n, hdiv⟩ := div_gain P hP S' hS' hJ' hH₀ hab hη hδ hn₀ hsel' Q hQ
  have h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S'.D.tildeR S'.J z H ↔ Confined S'.J ω z H) :=
    Part1.ae_mem_tildeR_iff_confined P hP μ hμ D₀ S hS J
  have h31 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, ∃ H : ℕ, Confined J ω z H :=
    (Part1.ae_confined_sublinear P hP μ hμ D₀ J).mono fun ω h => h.1
  obtain ⟨K, hK1, hK⟩ := exists_K P hP hS J h31 h32 (p / 8) hε
  set l : ℕ := ⌈(R₀ : ℝ) + 1 + (R₀ + H₀) / J.s⌉₊ + 1 with hldef
  have hl : (R₀ : ℝ) + 1 + (R₀ + S'.H₀) / S'.J.s < l := by
    have := Nat.le_ceil ((R₀ : ℝ) + 1 + (R₀ + H₀) / J.s)
    rw [hldef]; push_cast; show _ < _; linarith
  have hl1 : 1 ≤ l := by omega
  have h19 := distinct_labels P hP μ hμ D₀ S' hS' hJ' hH₀ hab hη hδ hsel' Q hQ R₀ l hl
  have h216 : SelectedStmt S' P Q := selected_bigeodesic P hP S' hS' hJ' hH₀ hab hη hδ hsel' Q hQ
  have h09 : TripleIdentities S' P := fun v₁ k₁ y₁ R ω => tripleShift_identities S' P hS' v₁ k₁ y₁ R ω
  have h16 : ∀ q : Plane, μ.1 q = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ q = 1 :=
    fun q hq => Part1.existsUnique_isSupporting P hP μ hμ q hq
  have h23 : ∀ F : R418.Frame, Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ F.e₁) (upperDual μ F) :=
    fun F => Part1.injOn_r_upperDual μ F
  have harc : ∀ᵐ ω ∂Q, ∀ (k : ℤ) (R : ℕ), 1 ≤ R → ω ∈ S'.goodEvent P k R →
      S'.label P k R ω ∈ S'.J.arc \ S'.DJ.all :=
    h216.mono fun ω h k R hR hg => (h k R hR hg).2.2.1
  have key : ∀ M : ℕ, 1 ≤ M → p / 8 ≤ l * J.width / M := by
    intro M hM
    obtain ⟨R, hRR, hR⟩ := hdiv M hM
    have hn₀' : 1 ≤ S'.n₀ := hn₀
    have hR1 : 1 ≤ R := by omega
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    set Smax : ℝ := max ((boxRadius S' R : ℝ) + ((boxRadius S' R : ℝ) + K) / S'.J.s)
      ((S'.H₀ + K) / S'.J.s) with hSmaxdef
    have hgm : (3 / 4 : ℝ) * (6 * (p / 8)) ≤ (Q {ω | S'.gainMark P R₀ R M (0 * l) ω}).toReal := by
      have h1 := hR (0 * l) Set.univ MeasurableSet.univ
      simp only [Set.preimage_univ, Set.univ_inter] at h1
      have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
      rw [ENNReal.toReal_mul] at h2
      have h3 : (3 / 4 : ENNReal).toReal = 3 / 4 := by
        rw [ENNReal.toReal_div]; simp
      rw [h3] at h2
      have := hgood (0 * l) R
      nlinarith
    have hbm : p / 8 ≤ (Q (baseMark S' P R₀ R (M : ℝ) (K : ℝ) (0 * l))).toReal := by
      have := baseMark_ge S' P hS Q hmapQ R₀ R (M : ℝ) (K : ℝ) (0 * l)
      have h2 := hK (0 * l)
      linarith
    have hlim := tendsto_measure_thinMark S' P h16 (h23 S'.J.F) Q R₀ R hRR M (K : ℝ) l hl1 Smax 0 h19 harc
    have hmarg : ∀ (j : ℕ) (α β : Plane →L[ℝ] ℝ), S'.DJ.IsBin j α β → ∀ m m' : ℤ,
        Q (thinMark S' P R₀ R (M : ℝ) (K : ℝ) l Smax j m ∩
          {ω | S'.label P (m * l) R ω ∈ S'.J.openBin α β}) =
        Q (thinMark S' P R₀ R (M : ℝ) (K : ℝ) l Smax j m' ∩
          {ω | S'.label P (m' * l) R ω ∈ S'.J.openBin α β}) := by
      intro j α β _ m m'
      have := measure_thinBinMark_eq hS' h09 Q hQ R₀ R (M : ℝ) (K : ℝ) l Smax j m' (m - m') α β
      rwa [show m' + (m - m') = m by ring] at this
    have hbud : ∀ j, (Q (thinMark S' P R₀ R (M : ℝ) (K : ℝ) l Smax j 0)).toReal ≤ l * J.width / M := by
      intro j
      exact thin_budget_sum P hP S' hS' hab hsel' Q hQ hacQ h32 h216 h23
        (fun α β hα hβ hαβ P' X Y hX hY hXl hYl =>
          gainBound_of_increase P hP μ hμ D₀ S'.J α β hα hβ hαβ P' X Y hX hY hXl hYl)
        (fun α β hα hβ hαβ l hl b hb P' _ X hX hXl mark hm q hq hc =>
          label_budget P hP μ hμ D₀ S'.J α β hα hβ hαβ l hl b hb P' X hX hXl mark hm q hq hc)
        R₀ R hR1 (M : ℝ) (K : ℝ) hMr hK1r l hl1 Smax hSmaxdef j (hmarg j) 0
    have hlim' := (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp hlim
    exact hbm.trans (le_of_tendsto' hlim' hbud)
  set M₁ : ℕ := ⌈l * J.width / (p / 8)⌉₊ + 1 with hM₁
  have h1 := key M₁ (by omega)
  have hM₁pos : (0 : ℝ) < M₁ := by positivity
  have h2 := Nat.le_ceil (l * J.width / (p / 8))
  have h3 : (l * J.width / (p / 8) : ℝ) < M₁ := by rw [hM₁]; push_cast; linarith
  rw [le_div_iff₀ hM₁pos] at h1
  rw [div_lt_iff₀ hε] at h3
  linarith

/-- **The bigeodesic event is Borel** (by König's Borel projection, `measurableSet_nonempty_of_isFClosed`):
the event that a (self-avoiding) bigeodesic exists anywhere in `ℤ²` is a Borel event. -/
theorem measurableSet_bigeodesicEvent : MeasurableSet bigeodesicEvent := by
  rw [bigeodesicEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun z =>
    Part1.measurableSet_nonempty_of_isFClosed (isFClosed_codeSet z)

end AhlbergHoffman.Bigeo.Part2
