/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure

/-!
# A Borel representative of the crossing excess

`X₀ ω = 1_{B_I(0)}(ω) (B_α(y, 0) + B_{-β}(y, 0))` for the
first return `y = y_I(0)`, which is the lattice point `ℓ n e₁` of the least `n ≥ 1` with `ω ∈ B_I(ℓ n e₁)`. The index
`n` is `Nat.find` of a measurable predicate (`Measurable.find`), and each cocycle coordinate `ω ↦ C.B r ω y 0` has a
Borel version (`AEMeasurable.mk`); the first return exists almost surely.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- The lattice point `ℓ n e₁`. -/
noncomputable def latPt (H₀ : ℝ) (n : ℕ) : Vertex := (((ell H₀ : ℤ) * (n : ℤ), 0) : Vertex)

theorem latPt_mem (H₀ : ℝ) (n : ℕ) : latPt H₀ n ∈ horizLattice H₀ :=
  mem_horizLattice_mk H₀ n

theorem exists_latPt_of_pos {H₀ : ℝ} {y : Vertex} (hy : y ∈ horizLattice H₀)
    (h : (0 : Vertex).1 < y.1) : ∃ m : ℕ, 0 < m ∧ y = latPt H₀ m := by
  obtain ⟨k, rfl⟩ := hy
  have hell : (0 : ℤ) < (ell H₀ : ℤ) := by
    have := two_le_ell H₀
    omega
  have hk : 0 < k := by
    simp only [Prod.fst_zero] at h
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨k.toNat, by omega, ?_⟩
  unfold latPt
  rw [Int.toNat_of_nonneg hk.le]

/-- The predicate whose least witness is the index of the first return: `n ≥ 1` with `ω ∈ B (ℓ n e₁)`, or `n = 0`
when there is no return at all (the last case only makes the predicate total). -/
def retPred (H₀ : ℝ) (B : Vertex → Set Config) (n : ℕ) (ω : Config) : Prop :=
  (0 < n ∧ ω ∈ B (latPt H₀ n)) ∨ ¬∃ m : ℕ, 0 < m ∧ ω ∈ B (latPt H₀ m)

theorem exists_retPred (H₀ : ℝ) (B : Vertex → Set Config) (ω : Config) : ∃ n, retPred H₀ B n ω := by
  by_cases h : ∃ m : ℕ, 0 < m ∧ ω ∈ B (latPt H₀ m)
  · obtain ⟨m, hm, hmB⟩ := h
    exact ⟨m, Or.inl ⟨hm, hmB⟩⟩
  · exact ⟨0, Or.inr h⟩

theorem measurableSet_retPred {C : Canon} {J : Chart} {I : Set Slope} {H₀ : ℝ} {B : Vertex → Set Config}
    (hB : IsBinEventFamily C J H₀ I B) (n : ℕ) : MeasurableSet {ω | retPred H₀ B n ω} := by
  have hBm : ∀ m : ℕ, MeasurableSet (B (latPt H₀ m)) := fun m => (hB _ (latPt_mem H₀ m)).1
  have hS : ∀ m : ℕ, MeasurableSet {ω | 0 < m ∧ ω ∈ B (latPt H₀ m)} := by
    intro m
    by_cases h : 0 < m
    · simpa [h] using hBm m
    · simp [h]
  have h1 : {ω | retPred H₀ B n ω} =
      {ω | 0 < n ∧ ω ∈ B (latPt H₀ n)} ∪ (⋃ m : ℕ, {ω | 0 < m ∧ ω ∈ B (latPt H₀ m)})ᶜ := by
    ext ω
    simp [retPred]
  rw [h1]
  exact (hS n).union (MeasurableSet.iUnion hS).compl

/-- The least index with `retPred` is the first return, once a return exists. -/
theorem isFirstReturn_latPt {H₀ : ℝ} {B : Vertex → Set Config} {ω : Config}
    (hret : ∃ m : ℕ, 0 < m ∧ ω ∈ B (latPt H₀ m)) {n : ℕ} (hn : retPred H₀ B n ω)
    (hmin : ∀ m < n, ¬ retPred H₀ B m ω) : IsFirstReturn H₀ B 0 ω (latPt H₀ n) := by
  rcases hn with ⟨hn0, hnB⟩ | hn
  · have hell : (0 : ℤ) < (ell H₀ : ℤ) := by
      have := two_le_ell H₀
      omega
    refine ⟨latPt_mem H₀ n, ?_, hnB, ?_⟩
    · show (0 : ℤ) < (ell H₀ : ℤ) * (n : ℤ)
      have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn0
      positivity
    · intro y' hy' hlt hy'B
      obtain ⟨m, hm0, rfl⟩ := exists_latPt_of_pos hy' hlt
      have hnm : n ≤ m := by
        by_contra hcon
        exact hmin m (not_le.1 hcon) (Or.inl ⟨hm0, hy'B⟩)
      show (ell H₀ : ℤ) * (n : ℤ) ≤ (ell H₀ : ℤ) * (m : ℤ)
      have : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hnm
      exact mul_le_mul_of_nonneg_left this hell.le
  · exact absurd hret hn

end TelescopingAux

theorem Route.F315 (hF310 : Stmt.F310) : Stmt.F315 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  classical
  have hα : α ∈ slopeSet P := hQ.1 hαβ.1
  have hβ : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  have hma : ∀ n : ℕ, AEMeasurable (fun ω => C.B α ω (TelescopingAux.latPt H₀ n) 0) P :=
    fun n => OneCornerCrossingAux.aemeasurable_canon_coordinate hC hα _ 0
  have hmb : ∀ n : ℕ, AEMeasurable (fun ω => C.B (-β) ω (TelescopingAux.latPt H₀ n) 0) P :=
    fun n => OneCornerCrossingAux.aemeasurable_canon_coordinate hC hβ _ 0
  have hfa : ∀ n : ℕ, Measurable ((hma n).mk _) := fun n => (hma n).measurable_mk
  have hfb : ∀ n : ℕ, Measurable ((hmb n).mk _) := fun n => (hmb n).measurable_mk
  have hp := TelescopingAux.measurableSet_retPred hB
  have hex := TelescopingAux.exists_retPred H₀ B
  have hX : Measurable fun ω => if ω ∈ B 0 then
      (hma (Nat.find (hex ω))).mk _ ω + (hmb (Nat.find (hex ω))).mk _ ω else 0 :=
    Measurable.ite (hB 0 (TelescopingAux.zero_mem_horizLattice H₀)).1
      ((Measurable.find hfa hp hex).add (Measurable.find hfb hp hex)) measurable_const
  refine ⟨_, hX, ?_⟩
  have hea : ∀ᵐ ω ∂P, ∀ n : ℕ, C.B α ω (TelescopingAux.latPt H₀ n) 0 = (hma n).mk _ ω :=
    ae_all_iff.2 fun n => (hma n).ae_eq_mk
  have heb : ∀ᵐ ω ∂P, ∀ n : ℕ, C.B (-β) ω (TelescopingAux.latPt H₀ n) 0 = (hmb n).mk _ ω :=
    ae_all_iff.2 fun n => (hmb n).ae_eq_mk
  filter_upwards [hF310 P hP hH₀ hB, hea, heb] with ω hF ha hb
  refine ⟨fun h0 => ?_, fun h0 => ite_eq_right h0⟩
  obtain ⟨y, hy, -⟩ := hF 0 (TelescopingAux.zero_mem_horizLattice H₀) h0
  obtain ⟨m, hm0, rfl⟩ := TelescopingAux.exists_latPt_of_pos hy.1 hy.2.1
  have hret : ∃ m : ℕ, 0 < m ∧ ω ∈ B (TelescopingAux.latPt H₀ m) := ⟨m, hm0, hy.2.2.1⟩
  refine ⟨TelescopingAux.latPt H₀ (Nat.find (hex ω)),
    TelescopingAux.isFirstReturn_latPt hret (Nat.find_spec (hex ω))
      (fun k hk => Nat.find_min (hex ω) hk), ?_⟩
  rw [ite_eq_left h0]
  unfold crossingSum
  rw [ha, hb]

end AhlbergHoffman.A2.PartF
