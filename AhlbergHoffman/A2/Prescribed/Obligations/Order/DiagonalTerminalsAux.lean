/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Helpers for `exists_terminals_tendsto_limit`

Choice of deterministic terminals with summable errors: the exceptional events `diagTermBad bs z n k`
(some pair in the box of radius `n` where the difference of passage times to `z n k` is not `bs n`) are
measurable, almost surely avoided for all large `k`, so for every `n` some admissible `k` makes the
exceptional probability at most `2⁻ⁿ`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- The box of radius `n` in the lattice. -/
def diagTermBox (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

theorem diagTermBox_eventually (x : ℤ × ℤ) : ∀ᶠ n : ℕ in atTop, x ∈ diagTermBox n := by
  obtain ⟨a, b⟩ := x
  filter_upwards [eventually_ge_atTop (a.natAbs + b.natAbs)] with n hn
  simp only [diagTermBox, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The exceptional event at stage `n` and terminal index `k`. -/
def diagTermBad (bs : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (z : ℕ → ℕ → ℤ × ℤ) (n k : ℕ) :
    Set Config :=
  {ω | ∃ x ∈ diagTermBox n, ∃ y ∈ diagTermBox n,
    (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) ≠ bs n ω x y}

theorem diagTermBad_measurableSet (bs : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hbs : ∀ n x y, Measurable fun ω => bs n ω x y) (z : ℕ → ℕ → ℤ × ℤ) (n k : ℕ) :
    MeasurableSet (diagTermBad bs z n k) := by
  have h : diagTermBad bs z n k = ⋃ x ∈ diagTermBox n, ⋃ y ∈ diagTermBox n,
      {ω | (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) = bs n ω x y}ᶜ := by
    ext ω
    simp [diagTermBad]
  rw [h]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun y _ => ?_
  exact (measurableSet_eq_fun ((Shape.measurable_passageTime_real _ _).sub
    (Shape.measurable_passageTime_real _ _)) (hbs n x y)).compl

theorem diagTermBad_ae_eventually (P : Measure Config) (bs : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (z : ℕ → ℕ → ℤ × ℤ)
    (hlate : ∀ n, ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, ∀ᶠ k in atTop,
      (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) = bs n ω x y) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ diagTermBad bs z n k := by
  filter_upwards [hlate n] with ω hω
  have h : ∀ᶠ k in atTop, ∀ x ∈ diagTermBox n, ∀ y ∈ diagTermBox n,
      (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) = bs n ω x y := by
    rw [Filter.eventually_all_finset]
    intro x _
    rw [Filter.eventually_all_finset]
    intro y _
    exact hω x y
  filter_upwards [h] with k hk hmem
  obtain ⟨x, hx, y, hy, hne⟩ := hmem
  exact hne (hk x hx y hy)

theorem diagTermBad_exists_index (P : Measure Config) [IsProbabilityMeasure P]
    (bs : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hbs : ∀ n x y, Measurable fun ω => bs n ω x y)
    (z : ℕ → ℕ → ℤ × ℤ) (S : ℕ → Set (ℤ × ℤ)) (hzS : ∀ n, ∀ᶠ k in atTop, z n k ∈ S n)
    (hlate : ∀ n, ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, ∀ᶠ k in atTop,
      (passageTime ω x (z n k) : ℝ) - passageTime ω y (z n k) = bs n ω x y) (n : ℕ) :
    ∃ k, z n k ∈ S n ∧ P (diagTermBad bs z n k) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  set A : ℕ → Set Config := fun k => diagTermBad bs z n k with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => diagTermBad_measurableSet bs hbs z n k
  set C : ℕ → Set Config := fun k => ⋃ k' ≥ k, A k' with hC
  have hCm : ∀ k, MeasurableSet (C k) := fun k =>
    MeasurableSet.biUnion (Set.to_countable _) fun k' _ => hAm k'
  have hCanti : Antitone C := fun a b hab => by
    refine Set.iUnion₂_subset fun k' hk' => ?_
    exact Set.subset_biUnion_of_mem (u := A) (le_trans hab hk')
  have hlim := tendsto_measure_iInter_atTop (μ := P) (fun k => (hCm k).nullMeasurableSet) hCanti
    ⟨0, measure_ne_top P _⟩
  have hnull : P (⋂ k, C k) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (diagTermBad_ae_eventually P bs z hlate n))
    intro ω hω hev
    simp only [mem_iInter, hC, mem_iUnion] at hω
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨k', hk', hk''⟩ := hω k
    exact hk k' hk' hk''
  have hε : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n := ENNReal.pow_pos (by simp) n
  have hsmall : ∀ᶠ k in atTop, P (C k) < (2⁻¹ : ℝ≥0∞) ^ n := by
    have := hlim
    rw [hnull] at this
    exact (tendsto_order.1 this).2 _ hε
  obtain ⟨k, hkS, hkP⟩ := (((hzS n).and hsmall)).exists
  refine ⟨k, hkS, le_trans (measure_mono ?_) hkP.le⟩
  exact Set.subset_biUnion_of_mem (u := A) (le_refl k)

end AhlbergHoffman.A2.Prescribed
