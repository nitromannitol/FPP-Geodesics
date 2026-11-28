/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Statements.AssumptionA1
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Absence of forks, helpers 3: the good event `G_n`

`G_n = Ω₀ ∩ {opposite coalescence, bigeodesic labels} ∩ U_n^edge ∩ ⋂_{e ⊆ [-2n,2n]²} R̃_e(H_n)`, and
`P(G_nᶜ) → 0` from the tail bound for `U_n^edge` (`measure_usableBox_compl_le`), the sublinear cone offsets
(`ae_confined_sublinear`) and `ae_mem_tildeR_iff_confined`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- If almost every point is eventually outside measurable sets `B n`, their measures tend to zero. -/
theorem tendsto_measure_of_ae_eventually_notMem {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] (B : ℕ → Set α) (hB : ∀ n, MeasurableSet (B n))
    (h : ∀ᵐ ω ∂m, ∀ᶠ n in atTop, ω ∉ B n) : Tendsto (fun n => m (B n)) atTop (𝓝 0) := by
  set C : ℕ → Set α := fun n => ⋃ k, ⋃ (_ : n ≤ k), B k with hC
  have hCm : ∀ n, MeasurableSet (C n) := fun n =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hB k
  have hCa : Antitone C := fun a b hab => by
    intro ω hω
    simp only [hC, mem_iUnion] at hω ⊢
    obtain ⟨k, hk, hk'⟩ := hω
    exact ⟨k, hab.trans hk, hk'⟩
  have hnull : m (⋂ n, C n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro ω hω
    simp only [mem_iInter, hC, mem_iUnion] at hω
    simp only [mem_ofPred_eq]
    intro hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk, hk'⟩ := hω N
    exact hN k hk hk'
  have := tendsto_measure_iInter_atTop (μ := m) (fun n => (hCm n).nullMeasurableSet) hCa
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => bot_le) ?_
  intro n
  exact measure_mono (fun ω hω => mem_iUnion₂.2 ⟨n, le_rfl, hω⟩)

theorem norm_toPlane_le (z : ℤ × ℤ) : ‖toPlane z‖ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [toPlane, Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp
  nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]

/-- The coalescence of lower rays of exceptional labels (P1-41, first part). -/
def OppProp (J : Chart μ D₀) (ω : Config) : Prop :=
  ∀ ρ ∈ exceptional J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
    BusemannLinearTo ω g (-ρ) → BusemannLinearTo ω h (-ρ) → R418.Coalesce g h

/-- The labels of bigeodesics (P1-26, without the supporting property). -/
def LabProp (ω : Config) : Prop :=
  ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
    ∃ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω (upperArm g) ρ ∧ BusemannLinearTo ω (lowerArm g) (-ρ)

/-- **The good event `G_n`** (line 1423) with offset `H`. -/
def GoodEvent (S : CanonicalData μ D₀) (J : Chart μ D₀) (b₀ : ℝ≥0) (n : ℕ) (H : ℝ) : Set Config :=
  {ω | ω ∈ S.Ω₀ ∧ OppProp J ω ∧ LabProp ω ∧ ω ∈ usableBox b₀ n ∧
    ∀ w : ℤ × ℤ, |w.1| ≤ 2 * (n : ℤ) → |w.2| ≤ 2 * (n : ℤ) → ω ∈ S.tildeR J w H}

theorem tendsto_measure_compl_good {P : Measure Config} [IsProbabilityMeasure P] {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀) (b₀ : ℝ≥0)
    (hU : Tendsto (fun n : ℕ => P (usableBox b₀ n)ᶜ) atTop (𝓝 0))
    (hopp : ∀ᵐ ω ∂P, OppProp J ω) (hlab : ∀ᵐ ω ∂P, LabProp ω)
    (hconf : ∀ᵐ ω ∂P, ∀ L : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : ℤ × ℤ, ‖toPlane z‖ ≤ L * n →
        Confined J ω z (ε * n))
    (htil : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P (GoodEvent S J b₀ n (⌈ε * n⌉₊ : ℝ))ᶜ) atTop (𝓝 0) := by
  set Bn : ℕ → Set Config := fun n =>
    {ω | ∃ w : ℤ × ℤ, (|w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧
      ω ∉ S.tildeR J w (⌈ε * n⌉₊ : ℝ)} with hBn
  have hBm : ∀ n, MeasurableSet (Bn n) := by
    intro n
    have : Bn n = ⋃ w : ℤ × ℤ, {ω : Config | |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)} ∩
        (S.tildeR J w (⌈ε * n⌉₊ : ℝ))ᶜ := by
      ext ω; simp [hBn]
    rw [this]
    exact MeasurableSet.iUnion fun w =>
      (MeasurableSet.const _).inter (hS.measurableSet_tildeR J w _).compl
  have hBt : Tendsto (fun n => P (Bn n)) atTop (𝓝 0) := by
    refine tendsto_measure_of_ae_eventually_notMem P Bn hBm ?_
    filter_upwards [hconf, htil] with ω h1 h2
    filter_upwards [h1 4 ε hε, eventually_gt_atTop 0] with n hn hn0
    intro hw
    obtain ⟨w, ⟨hw1, hw2⟩, hwn⟩ := hw
    apply hwn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hH : (1 : ℝ) ≤ (⌈ε * n⌉₊ : ℝ) := by
      have : 0 < ⌈ε * n⌉₊ := Nat.ceil_pos.2 (by positivity)
      exact_mod_cast this
    refine (h2 w _ hH).2 (Confined.mono (hn w ?_) (Nat.le_ceil _))
    refine (norm_toPlane_le w).trans ?_
    have a1 : |(w.1 : ℝ)| ≤ 2 * n := by exact_mod_cast hw1
    have a2 : |(w.2 : ℝ)| ≤ 2 * n := by exact_mod_cast hw2
    linarith
  have h0 : P S.Ω₀ᶜ = 0 := hS.measure_compl_Ω₀
  have h1 : P {ω | ¬ OppProp J ω} = 0 := ae_iff.1 hopp
  have h2 : P {ω | ¬ LabProp ω} = 0 := ae_iff.1 hlab
  have hle : ∀ n, P (GoodEvent S J b₀ n (⌈ε * n⌉₊ : ℝ))ᶜ ≤ P (usableBox b₀ n)ᶜ + P (Bn n) := by
    intro n
    have hsub : (GoodEvent S J b₀ n (⌈ε * n⌉₊ : ℝ))ᶜ ⊆
        (S.Ω₀ᶜ ∪ {ω | ¬ OppProp J ω} ∪ {ω | ¬ LabProp ω}) ∪ ((usableBox b₀ n)ᶜ ∪ Bn n) := by
      intro ω hω
      simp only [GoodEvent, mem_compl_iff, mem_ofPred_eq, not_and, not_forall] at hω
      by_cases a : ω ∈ S.Ω₀
      · by_cases b : OppProp J ω
        · by_cases c : LabProp ω
          · by_cases d : ω ∈ usableBox b₀ n
            · obtain ⟨w, hw1, hw2, hw3⟩ := hω a b c d
              exact Or.inr (Or.inr ⟨w, ⟨hw1, hw2⟩, hw3⟩)
            · exact Or.inr (Or.inl d)
          · exact Or.inl (Or.inr c)
        · exact Or.inl (Or.inl (Or.inr b))
      · exact Or.inl (Or.inl (Or.inl a))
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have : P (S.Ω₀ᶜ ∪ {ω | ¬ OppProp J ω} ∪ {ω | ¬ LabProp ω}) = 0 :=
      measure_union_null (measure_union_null h0 h1) h2
    rw [this, zero_add]
    exact measure_union_le _ _
  have hsum := hU.add hBt
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le) hle

end AhlbergHoffman.Bigeo.Part2
