/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalBudgetAux4

/-!
# The label budget of the thinned marks, bin by bin

Consecutive thinned marks in one bin satisfy the hypotheses of `gainBound_of_increase` with gain `M`, so
`label_budget` bounds their common marginal.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem baseEnv_le_env (S : PertSetup μ D₀) (P : Measure Config) (hab : S.a₀ < S.b₀) {ω : TripleConfig}
    (hz : ∀ e, S.b₀ ≤ raiseVar ω e) (k : ℤ) (R : ℕ) (e : Edge) :
    baseEnv ω e ≤ S.env P k R ω e := by
  classical
  by_cases hk : e ∈ S.region k R
  · simp only [PertSetup.env, hk, ite_true, PertSetup.Xhat]
    split_ifs with hξ
    · exact hξ.1.trans (hab.le.trans (hz e))
    · exact le_rfl
  · simp [PertSetup.env, hk]

/-- The conclusion of P2-16 (selected bigeodesic), for a fixed setup, as a hypothesis. -/
def SelectedStmt (S : PertSetup μ D₀) (P : Measure Config) (Q : Measure TripleConfig) : Prop :=
  ∀ᵐ ω ∂Q, ∀ (k : ℤ) (R : ℕ), 1 ≤ R → ω ∈ S.goodEvent P k R →
      S.path P k R ω ∈ confinedBigeodesics S.J S.DJ S.H₀ (S.env P k R ω) (S.J.site k) ∧
      BusemannLinearTo (S.env P k R ω) (upperArm (S.path P k R ω)) (S.label P k R ω) ∧
      S.label P k R ω ∈ S.J.arc \ S.DJ.all ∧
      (∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(S.path P k R ω n, S.path P k R ω (n + 1)) →
        S.height e ≤ R → e ∈ S.region k R) ∧
      (segEdges (upperArm (S.path P k R ω)) R).ncard = R ∧
      (∀ (n : ℕ) (e : Edge), n < R →
        (e : Sym2 (ℤ × ℤ)) = s(upperArm (S.path P k R ω) n, upperArm (S.path P k R ω) (n + 1)) →
          S.height e ≤ n + 1 ∧ e ∈ S.region k R) ∧
      ∀ d : ℕ, S.n₀ ≤ d → d ≤ R →
        d ≤ 2 * {e | e ∈ segEdges (upperArm (S.path P k R ω)) d ∧ S.b₀ ≤ S.env P k R ω e}.ncard

theorem thin_bin_budget (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (S : PertSetup μ D₀) (hS : IsCanonicalData P μ D₀ S.D)
    (hab : IsUsableThresholds (edgeLaw P) S.a₀ S.b₀)
    (hsel : IsSelector P S.D.Ω₀ S.J S.DJ S.H₀ S.sel S.lab) (Q : Measure TripleConfig)
    (hQ : IsTripleLaw P S.b₀ Q)
    (hac : ∀ (k : ℤ) (R : ℕ), Q.map (S.env P k R) ≪ P)
    (h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.D.tildeR S.J z H ↔ Confined S.J ω z H))
    (h216 : SelectedStmt S P Q)
    (α β : Plane →L[ℝ] ℝ) (hα : α ∈ S.J.arc) (hβ : β ∈ S.J.arc)
    (h201 : ∀ (P' : Measure TripleConfig) (X Y : TripleConfig → Config) (_ : Measurable X)
      (_ : Measurable Y) (_ : P'.map X ≪ P) (_ : P'.map Y ≪ P),
      ∀ᵐ ω' ∂P', GainStmt S.J α β (X ω') (Y ω'))
    (h202 : ∀ (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b → ∀ (P' : Measure TripleConfig)
      [IsProbabilityMeasure P'] (X : TripleConfig → Config), Measurable X → P'.map X ≪ P →
      ∀ (mark : ℤ → Set TripleConfig), (∀ m, NullMeasurableSet (mark m) P') → ∀ (q : ℝ),
      (∀ m, (P' (mark m)).toReal = q) →
      (∀ᵐ ω' ∂P', ∀ m m' : ℤ, m < m' → ω' ∈ mark m → ω' ∈ mark m' →
        (∀ i : ℤ, m < i → i < m' → ω' ∉ mark i) →
          GainBound (X ω') α β (S.J.site (m' * l)) (S.J.site (m * l)) b) →
      b / l * q ≤ S.J.r β - S.J.r α)
    (R₀ R : ℕ) (hR : 1 ≤ R) (M K : ℝ) (hM : 0 < M) (hK : 1 ≤ K) (l : ℕ) (hl : 1 ≤ l) (Smax : ℝ)
    (hSmax : Smax = max ((boxRadius S R : ℝ) + ((boxRadius S R : ℝ) + K) / S.J.s)
      ((S.H₀ + K) / S.J.s))
    (j : ℕ) (hbin : S.DJ.IsBin j α β)
    (hmarg : ∀ m m' : ℤ, Q (thinMark S P R₀ R M K l Smax j m ∩
        {ω | S.label P (m * l) R ω ∈ S.J.openBin α β}) =
      Q (thinMark S P R₀ R M K l Smax j m' ∩ {ω | S.label P (m' * l) R ω ∈ S.J.openBin α β}))
    (m₀ : ℤ) :
    M / l * (Q (thinMark S P R₀ R M K l Smax j m₀ ∩
      {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin α β})).toReal ≤ S.J.r β - S.J.r α := by
  have hQp : IsProbabilityMeasure Q := hQ.1.isProbabilityMeasure
  have hbase : Q.map baseEnv = P := map_baseEnv_of_tripleLaw P hP S.b₀ Q hQ
  have hXl : Q.map baseEnv ≪ P := by rw [hbase]
  refine h202 l hl M hM Q baseEnv PertSetup.measurable_baseEnv hXl
    (fun m => thinMark S P R₀ R M K l Smax j m ∩ {ω | S.label P (m * l) R ω ∈ S.J.openBin α β})
    (fun m => nullMeasurableSet_thinBin S P hsel.1 hsel.2.1 hS Q hac R₀ R M K l Smax j m α β)
    (Q (thinMark S P R₀ R M K l Smax j m₀ ∩
      {ω | S.label P (m₀ * l) R ω ∈ S.J.openBin α β})).toReal (fun m => by rw [hmarg m m₀]) ?_
  have a1 : ∀ᵐ ω ∂Q, ∀ m : ℤ, GainStmt S.J α β (baseEnv ω) (S.env P (m * l) R ω) :=
    ae_all_iff.2 fun m => h201 Q baseEnv (S.env P (m * l) R) PertSetup.measurable_baseEnv
      (S.measurable_env P _ R) hXl (hac _ R)
  have a2 : ∀ᵐ ω ∂Q, ∀ e : Edge, S.b₀ ≤ raiseVar ω e := ae_le_raiseVar P S.b₀ Q hQ
  have a4 : ∀ᵐ ω ∂Q, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H →
      (baseEnv ω ∈ S.D.tildeR S.J z H ↔ Confined S.J (baseEnv ω) z H) :=
    ae_of_ae_map PertSetup.measurable_baseEnv.aemeasurable (by rw [hbase]; exact h32)
  have a5 : ∀ᵐ ω ∂Q, baseEnv ω ∈ S.D.Ω₀ :=
    ae_of_ae_map PertSetup.measurable_baseEnv.aemeasurable (by rw [hbase]; exact hS.ae_mem_Ω₀)
  filter_upwards [a1, a2, h216, a4, a5] with ω g1 g2 g3 g4 g5
  intro m m' hmm' hm hm' _
  obtain ⟨hthin, hlb⟩ := hm
  obtain ⟨hthin', hlb'⟩ := hm'
  have hsame : SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω) := ⟨α, β, hbin, hlb, hlb'⟩
  have hsep : Smax < (((m' - m) * l : ℤ) : ℝ) := by
    by_contra hcon
    have hpos : (0 : ℝ) ≤ (((m' - m) * l : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ (m' - m) * l := by
        apply mul_nonneg <;> omega
      exact_mod_cast this
    have hle : |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax := by rw [abs_of_nonneg hpos]; exact not_lt.1 hcon
    exact hthin.2 m' (by omega) hle hthin'.1 hsame
  obtain ⟨c1, c2, -, -, -, c6, -⟩ := g3 (m * l) R hR hthin.1.1.1
  exact thin_pair_gain S P hα hβ hSmax hl hM hR hmm' hsep (g1 m)
    (baseEnv_le_env S P hab.1 g2 (m * l) R) ⟨c1, c2, fun n hn e he => c6 n e hn he⟩ hthin.1.1 hlb
    (hS.rayEvent.2.2.2 _ (S.D.Ω₀_subset_Ωray g5)).1
    ((g4 (S.J.site (m' * l)) K hK).1 hthin'.1.2)

end AhlbergHoffman.Bigeo.Part2
