/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost
public import AhlbergHoffman.A2.PartF.Stmt.Detour
/-!
# Nullity from finite detours

Apply the countable detour windows to the finite nonnegative supremum furnished by the Fatou estimate.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

/-- Enumerate a countable set with prescribed initial terms. -/
theorem exists_enumeration_start {A : Type*} {s : Set A} (hs : s.Countable)
    {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    ∃ qs : ℕ → A, Set.range qs = s ∧ qs 0 = a ∧ qs 1 = b := by
  obtain ⟨f, hf⟩ := hs.exists_eq_range ⟨a, ha⟩
  let qs : ℕ → A := fun n => if n = 0 then a else if n = 1 then b else f (n - 2)
  refine ⟨qs, ?_, by simp [qs], by simp [qs]⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only [qs]
    split_ifs
    · exact ha
    · exact hb
    · rw [hf]
      exact mem_range_self _
  · intro hx
    obtain ⟨n, rfl⟩ := mem_range.mp (hf ▸ hx)
    exact ⟨n + 2, by simp [qs]⟩

/-- A nonempty family with finite supremum has a finite nonnegative detour maximum. -/
theorem detourMax_mem_Ico_of_sup_lt_top (hF401 : Stmt.F401)
    {ω : Config} {x : Vertex} {I : Set Slope} (hne : (Qbi₀ ω x I).Nonempty)
    (hfin : (⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω x I),
      detourInfty ω q (Qbi.isBigeodesic hq) 0 : EReal) < ⊤) :
    detourMax ω x I [] ∈ Set.Ico (0 : EReal) ⊤ := by
  let D : EReal := ⨆ (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω x I),
      detourInfty ω q (Qbi.isBigeodesic hq) 0
  have hle (q : ℤ → Vertex) (hq : q ∈ Qbi₀ ω x I) :
      detourInfty ω q (Qbi.isBigeodesic hq) 0 ≤ D :=
    le_iSup₂ (f := fun q hq => detourInfty ω q (Qbi.isBigeodesic hq) 0) q hq
  have hupper : detourMax ω x I [] ≤ D := by
    apply sSup_le
    rintro d ⟨q, hq, rfl, _⟩
    exact hle q hq
  obtain ⟨q, hq⟩ := hne
  have hmem : detourInfty ω q (Qbi.isBigeodesic hq) 0 ∈
      {d : EReal | ∃ (q : ℤ → Vertex) (hq : q ∈ Qbi ω x I []),
        d = detourInfty ω q (Qbi.isBigeodesic hq) (0 : ℕ) ∧ d < ⊤} :=
    ⟨q, hq, rfl, lt_of_le_of_lt (hle q hq) hfin⟩
  exact ⟨((hF401 ω).1 q (Qbi.isBigeodesic hq) 0).trans (le_sSup hmem),
    hupper.trans_lt hfin⟩
end TwoSidedAux

/-- The finite-detour null event contains the right event almost surely. -/
theorem Route.F439 (hF401 : Stmt.F401) (hF423 : Stmt.F423)
    (hF434 : Stmt.F434) (hF438 : Stmt.F438) : Stmt.F439 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Er El hEr H₀ hH₀ α β hI
  let Bfam : ℝ → Set Slope → Vertex → Set Config := fun H I y =>
    {ω | ω ∈ heavyEventA μ C J t₀ H y ∧ (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty}
  have hBfam : ∀ H I y, Bfam H I y =
      {ω | ω ∈ heavyEventA μ C J t₀ H y ∧ (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty} :=
    fun _ _ _ => rfl
  have ha : α ∈ Q ∩ J.closedBin μ α β :=
    ⟨hI.1, hI.2.1, le_rfl, hI.2.2.2.2.le⟩
  have hb : β ∈ Q ∩ J.closedBin μ α β :=
    ⟨hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.le, le_rfl⟩
  obtain ⟨qs, hqs, hq0, hq1⟩ :=
    TwoSidedAux.exists_enumeration_start (hQ.2.1.mono inter_subset_left) ha hb
  obtain ⟨X, hX⟩ := hF434 P hP hμ hQ hC hJ hc Bfam hBfam H₀ hH₀
  have hfinite := (hF438 P hP hμ hQ hC hJ hc Er El hEr Bfam hBfam
    H₀ hH₀ hI qs hqs hq0 hq1 X hX).2
  have hnull := measure_eq_zero_iff_ae_notMem.mp
    (hF423 P hP hμ hQ hJ hI 0 [] ⟨by simp, by simp⟩)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hfinite, hnull] with ω hfin hn
  intro hω
  have he := hω
  rw [hEr] at he
  obtain ⟨_, ρ, hρ, _, _⟩ := he
  have hρmem : ρ ∈ bigeoSlopes ω 0 ∩ J.openBin μ α β := by
    rw [hρ]
    exact mem_singleton ρ
  obtain ⟨q, hq⟩ := mem_bigeoSlopes_iff_Qbi_nonempty.mp hρmem.1
  have hq' : q ∈ Qbi₀ ω 0 (J.openBin μ α β) :=
    Qbi_mono (singleton_subset_iff.mpr hρmem.2) hq
  exact hn (TwoSidedAux.detourMax_mem_Ico_of_sup_lt_top hF401 ⟨q, hq'⟩ (hfin hω))
end AhlbergHoffman.A2.PartF
