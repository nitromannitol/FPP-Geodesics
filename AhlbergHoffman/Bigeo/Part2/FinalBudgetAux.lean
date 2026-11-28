/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalMarksAux
public import AhlbergHoffman.Bigeo.Part2.DivGainAux6
public import AhlbergHoffman.Bigeo.Part2.DivGainAux3
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux10
public import AhlbergHoffman.Bigeo.Part2.EdgeMultBoundAux

/-!
# Measurability of the marks in the proof of `measure_bigeoEvent_eq_zero`

The path of the selector, the near-raise condition and the gain of the individual mark are measurable
functions of the triple configuration; the marks are null-measurable for the law of the triples.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem measurable_path_coord (S : PertSetup μ D₀) (P : Measure Config)
    (hsel : ∀ n, Measurable fun ω => S.sel ω n) (k : ℤ) (R : ℕ) (n : ℤ) :
    Measurable fun ω : TripleConfig => S.path P k R ω n := by
  unfold PertSetup.path PertSetup.selAt
  have h1 : Measurable (R418.envAct (S.J.site k) : Config → Config) :=
    (Shape.shift (S.J.site k)).measurable
  exact measurable_const.add ((hsel n).comp (h1.comp (S.measurable_env P k R)))

theorem measurable_label (S : PertSetup μ D₀) (P : Measure Config) (hlab : Measurable S.lab) (k : ℤ)
    (R : ℕ) : Measurable (S.label P k R) := by
  unfold PertSetup.label PertSetup.labAt
  have h1 : Measurable (R418.envAct (S.J.site k) : Config → Config) :=
    (Shape.shift (S.J.site k)).measurable
  exact hlab.comp (h1.comp (S.measurable_env P k R))

theorem measurableSet_step_eq (e : Edge) {α : Type*} [MeasurableSpace α] {a b : α → ℤ × ℤ}
    (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x : α | (e : Sym2 (ℤ × ℤ)) = s(a x, b x)} := by
  have : Measurable fun x => (a x, b x) := ha.prodMk hb
  exact this (Set.to_countable {q : (ℤ × ℤ) × (ℤ × ℤ) | (e : Sym2 (ℤ × ℤ)) = s(q.1, q.2)}).measurableSet

theorem measurableSet_nearRaise (S : PertSetup μ D₀) (P : Measure Config)
    (hsel : ∀ n, Measurable fun ω => S.sel ω n) (R₀ : ℕ) (k : ℤ) (R : ℕ) :
    MeasurableSet {ω : TripleConfig | S.nearRaise P R₀ k R ω} := by
  have : {ω : TripleConfig | S.nearRaise P R₀ k R ω} =
      ⋃ n : ℕ, ⋃ _ : n < R₀, ⋃ e : Edge, ({ω | (e : Sym2 (ℤ × ℤ)) =
        s(S.path P k R ω n, S.path P k R ω (n + 1))} ∩ {ω | S.ξ P e ω}) := by
    ext ω
    simp only [PertSetup.nearRaise, segEdges, upperArm, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨e, ⟨n, hn, he⟩, hξ⟩
      exact ⟨n, hn, e, by simpa using he, hξ⟩
    · rintro ⟨n, hn, e, he, hξ⟩
      exact ⟨e, ⟨n, hn, by simpa using he⟩, hξ⟩
  rw [this]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun e => ?_
  refine (measurableSet_step_eq e ?_ ?_).inter (S.measurableSet_ξ P e)
  · exact measurable_path_coord S P hsel k R n
  · exact measurable_path_coord S P hsel k R (n + 1)

theorem segEdges_congr {π π' : ℕ → ℤ × ℤ} {i : ℕ} (h : ∀ n ≤ i, π n = π' n) :
    segEdges π i = segEdges π' i := by
  ext e
  simp only [segEdges, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, he⟩
    exact ⟨n, hn, by rw [← h n (by omega), ← h (n + 1) (by omega)]; exact he⟩
  · rintro ⟨n, hn, he⟩
    exact ⟨n, hn, by rw [h n (by omega), h (n + 1) (by omega)]; exact he⟩

/-- The gain along a prefix. -/
noncomputable def prefGain (S : PertSetup μ D₀) (P : Measure Config) (k : ℤ) (R : ℕ)
    (π : Fin (R + 1) → ℤ × ℤ) (ω : TripleConfig) : ℝ :=
  ∑ᶠ e ∈ segEdges (prefPt R π) R, ((S.env P k R ω e : ℝ) - baseEnv ω e)

theorem measurable_prefGain (S : PertSetup μ D₀) (P : Measure Config) (k : ℤ) (R : ℕ)
    (π : Fin (R + 1) → ℤ × ℤ) : Measurable (prefGain S P k R π) := by
  classical
  unfold prefGain
  have hfin := segEdges_finite (prefPt R π) R
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.measurable_sum _ fun e _ => ?_
  exact (((measurable_pi_apply e).comp (S.measurable_env P k R)).coe_nnreal_real).sub
    (PertSetup.measurable_baseEnv_apply e).coe_nnreal_real

theorem gain_eq_prefGain (S : PertSetup μ D₀) (P : Measure Config) (k : ℤ) (R : ℕ) (ω : TripleConfig) :
    S.gain P k R ω = prefGain S P k R (prefixOf S k R (S.env P k R ω)) ω := by
  unfold PertSetup.gain prefGain
  rw [segEdges_congr (π' := prefPt R (prefixOf S k R (S.env P k R ω))) (i := R)]
  intro n hn
  have := prefPt_eq (S := S) (k := k) (R := R) (y := S.env P k R ω) rfl hn
  simpa [upperArm, PertSetup.path] using this.symm

theorem measurable_gain (S : PertSetup μ D₀) (P : Measure Config)
    (hsel : ∀ n, Measurable fun ω => S.sel ω n) (k : ℤ) (R : ℕ) :
    Measurable (S.gain P k R) := by
  have h : Measurable fun x : TripleConfig × (Fin (R + 1) → ℤ × ℤ) => prefGain S P k R x.2 x.1 :=
    measurable_from_prod_countable_left fun π => measurable_prefGain S P k R π
  have h2 : Measurable fun ω : TripleConfig => (ω, prefixOf S k R (S.env P k R ω)) :=
    measurable_id.prodMk ((measurable_prefixOf S hsel k R).comp (S.measurable_env P k R))
  have := h.comp h2
  convert this using 1
  funext ω
  exact gain_eq_prefGain S P k R ω

theorem measurableSet_openBin (J : Chart μ D₀) (α β : Plane →L[ℝ] ℝ) : MeasurableSet (J.openBin α β) := by
  have hr : Measurable fun ρ : Plane →L[ℝ] ℝ => J.r ρ :=
    (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous.measurable
  have : J.openBin α β = J.arc ∩ ({ρ | J.r α < J.r ρ} ∩ {ρ | J.r ρ < J.r β}) := rfl
  rw [this]
  exact (measurableSet_arc J).inter ((measurableSet_lt measurable_const hr).inter
    (measurableSet_lt hr measurable_const))

theorem nullMeasurableSet_goodEvent (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hΩ : MeasurableSet S.D.Ω₀) (Q : Measure TripleConfig) (k : ℤ) (R : ℕ)
    (hac : Q.map (S.env P k R) ≪ P) : NullMeasurableSet (S.goodEvent P k R) Q := by
  have h1 := (nullMeasurableSet_bigeoEvent hΩ S.J S.DJ S.H₀ (S.J.site k) P).inter
    (measurableSet_usableFrom S.b₀ S.n₀ (S.J.site k)).nullMeasurableSet
  exact h1.preimage ⟨S.measurable_env P k R, hac⟩

theorem nullMeasurableSet_baseMark (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hsel : ∀ n, Measurable fun ω => S.sel ω n) (hS : IsCanonicalData P μ D₀ S.D)
    (Q : Measure TripleConfig)
    (hac : ∀ k R, Q.map (S.env P k R) ≪ P) (R₀ R : ℕ) (M K : ℝ) (k : ℤ) :
    NullMeasurableSet (baseMark S P R₀ R M K k) Q := by
  have hg := nullMeasurableSet_goodEvent S P hS.measurableSet_Ω₀ Q k R (hac k R)
  have hn : NullMeasurableSet {ω : TripleConfig | S.nearRaise P R₀ k R ω} Q :=
    (measurableSet_nearRaise S P hsel R₀ k R).nullMeasurableSet
  have hm : MeasurableSet {ω : TripleConfig | M ≤ S.gain P k R ω} :=
    measurableSet_le measurable_const (measurable_gain S P hsel k R)
  have ht : MeasurableSet {ω : TripleConfig | baseEnv ω ∈ S.D.tildeR S.J (S.J.site k) K} :=
    (hS.measurableSet_tildeR S.J _ K).preimage PertSetup.measurable_baseEnv
  have : baseMark S P R₀ R M K k = (S.goodEvent P k R ∩ {ω | S.nearRaise P R₀ k R ω} ∩
      {ω | M ≤ S.gain P k R ω}) ∩ {ω | baseEnv ω ∈ S.D.tildeR S.J (S.J.site k) K} := by
    ext ω
    simp only [baseMark, PertSetup.gainMark, mem_ofPred_eq, mem_inter_iff, and_assoc]
  rw [this]
  exact ((hg.inter hn).inter hm.nullMeasurableSet).inter ht.nullMeasurableSet

theorem measurableSet_sameBin (S : PertSetup μ D₀) (P : Measure Config) (hlab : Measurable S.lab) (j : ℕ)
    (k k' : ℤ) (R : ℕ) :
    MeasurableSet {ω : TripleConfig | SameBin S j (S.label P k R ω) (S.label P k' R ω)} := by
  have : {ω : TripleConfig | SameBin S j (S.label P k R ω) (S.label P k' R ω)} =
      ⋃ p ∈ binsAt S.DJ j, ((S.label P k R) ⁻¹' S.J.openBin p.1 p.2 ∩
        (S.label P k' R) ⁻¹' S.J.openBin p.1 p.2) := by
    ext ω
    simp only [SameBin, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop,
      Prod.exists, mem_binsAt]
  rw [this]
  refine Finset.measurableSet_biUnion _ fun p _ => ?_
  exact ((measurableSet_openBin S.J _ _).preimage (measurable_label S P hlab k R)).inter
    ((measurableSet_openBin S.J _ _).preimage (measurable_label S P hlab k' R))

theorem nullMeasurableSet_thinMark (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hsel : ∀ n, Measurable fun ω => S.sel ω n) (hlab : Measurable S.lab)
    (hS : IsCanonicalData P μ D₀ S.D) (Q : Measure TripleConfig)
    (hac : ∀ k R, Q.map (S.env P k R) ≪ P) (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ) (m : ℤ) :
    NullMeasurableSet (thinMark S P R₀ R M K l Smax j m) Q := by
  have hbm : ∀ k, NullMeasurableSet (baseMark S P R₀ R M K k) Q := fun k =>
    nullMeasurableSet_baseMark S P hsel hS Q hac R₀ R M K k
  have : thinMark S P R₀ R M K l Smax j m = baseMark S P R₀ R M K (m * l) ∩
      ⋂ m' : ℤ, {ω | m' ≠ m → |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax →
        ω ∈ baseMark S P R₀ R M K (m' * l) →
          ¬ SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω)} := by
    ext ω
    simp only [thinMark, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [this]
  refine (hbm _).inter (NullMeasurableSet.iInter fun m' => ?_)
  by_cases h1 : m' ≠ m
  · by_cases h2 : |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax
    · have : {ω : TripleConfig | m' ≠ m → |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax →
          ω ∈ baseMark S P R₀ R M K (m' * l) →
            ¬ SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω)} =
          (baseMark S P R₀ R M K (m' * l))ᶜ ∪
            {ω | SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω)}ᶜ := by
        ext ω
        constructor
        · intro h
          by_cases hb : ω ∈ baseMark S P R₀ R M K (m' * l)
          · exact Or.inr (h h1 h2 hb)
          · exact Or.inl hb
        · rintro (h | h) _ _ hb
          · exact absurd hb h
          · exact h
      rw [this]
      exact (hbm _).compl.union (measurableSet_sameBin S P hlab j _ _ R).compl.nullMeasurableSet
    · have : {ω : TripleConfig | m' ≠ m → |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax →
          ω ∈ baseMark S P R₀ R M K (m' * l) →
            ¬ SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω)} = univ := by
        ext ω
        exact ⟨fun _ => trivial, fun _ _ h => absurd h h2⟩
      rw [this]; exact MeasurableSet.univ.nullMeasurableSet
  · have : {ω : TripleConfig | m' ≠ m → |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax →
          ω ∈ baseMark S P R₀ R M K (m' * l) →
            ¬ SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω)} = univ := by
      ext ω
      exact ⟨fun _ => trivial, fun _ h => absurd h h1⟩
    rw [this]; exact MeasurableSet.univ.nullMeasurableSet

theorem nullMeasurableSet_thinBin (S : PertSetup μ D₀) (P : Measure Config) [IsProbabilityMeasure P]
    (hsel : ∀ n, Measurable fun ω => S.sel ω n) (hlab : Measurable S.lab)
    (hS : IsCanonicalData P μ D₀ S.D) (Q : Measure TripleConfig)
    (hac : ∀ k R, Q.map (S.env P k R) ≪ P) (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ) (m : ℤ)
    (α β : Plane →L[ℝ] ℝ) :
    NullMeasurableSet (thinMark S P R₀ R M K l Smax j m ∩
      {ω | S.label P (m * l) R ω ∈ S.J.openBin α β}) Q :=
  (nullMeasurableSet_thinMark S P hsel hlab hS Q hac R₀ R M K l Smax j m).inter
    ((measurableSet_openBin S.J α β).preimage (measurable_label S P hlab _ R)).nullMeasurableSet

end AhlbergHoffman.Bigeo.Part2
