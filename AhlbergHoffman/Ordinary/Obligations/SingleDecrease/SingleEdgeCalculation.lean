/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R413.Chunk.Path
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Set.Card
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MulMeasureInterLeOfLowering
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# The single-edge calculation (9.1)

Source: Part I, Section 9 ((9.1): the single-edge calculation).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal
open scoped symmDiff

namespace AhlbergHoffman.Ordinary

/-- **The single-edge calculation (9.1)** (Part I, Section 9). Let the weights be i.i.d. of law `F`, with
`F [0, l] > 0` and `F [0, h] < 1/64`. Fix a root `a`, a measurable event `A` and an integer `k`, and for each `n` a
family `D n ω` of at most `k n` edges, measurable edge by edge and empty on `A`. Suppose that for almost every input in
`A` some injective ray from `a` has the property that, beyond a finite initial index independent of `n`, lowering any of
its heavy edges among its first `n` edges to a fresh value of law `F(· | [0, l])` puts that edge in `D n` of the output,
for almost every fresh value. Then `A` is null. -/
theorem measure_eq_zero_of_lowering (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (l h : ℝ≥0) (hl : 0 < F (Set.Iic l))
    (hh : F (Set.Iic h) < 1 / 64) (a : ℤ × ℤ) (A : Set Config) (hA : MeasurableSet A) (k : ℕ)
    (D : ℕ → Config → Set Edge) (hDm : ∀ n e, MeasurableSet {ω | e ∈ D n ω})
    (hDcard : ∀ n ω, (D n ω).encard ≤ k * n) (hDA : ∀ n, ∀ ω ∈ A, D n ω = ∅)
    (hray : ∀ᵐ ω ∂P, ω ∈ A → ∃ g ∈ rays ω a, Function.Injective g ∧ ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i < n →
      h < ω (R413.toEdge (g i) (g (i + 1))) →
      ∀ᵐ s ∂(ProbabilityTheory.cond F (Set.Iic l)),
        R413.toEdge (g i) (g (i + 1)) ∈ D n (Function.update ω (R413.toEdge (g i) (g (i + 1))) s)) :
    P A = 0 := by
  classical
  have hcover : ∃ S : Set (Set Config), S.Countable ∧
      S ⊆ measurableCylinders (fun _ : Edge ↦ ℝ≥0) ∧ P (⋃₀ S)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _,
      singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
  have hp : 0 < (F (Iic l)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hl) (measure_ne_top F _)
  have hbound : ∀ ε : ℝ, 0 < ε →
      (F (Iic l)).toReal * P.real A ≤ ((F (Iic l)).toReal + 2 * k) * ε := by
    intro ε hε
    obtain ⟨C, hCcy, happrox⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hA
      (ENNReal.ofReal_pos.2 hε)
    obtain ⟨Λ, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hCcy
    have hC : MeasurableSet (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S) :=
      MeasurableSet.cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ hS
    have hdep : ∀ ω ω' : Config, (∀ e ∈ Λ, ω e = ω' e) →
        (ω ∈ cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S ↔ ω' ∈ cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S) := by
      intro ω ω' heq
      have heq' : Λ.restrict ω = Λ.restrict ω' := by
        funext e
        exact heq e e.2
      simp only [mem_cylinder, heq']
    have hineq := mul_measure_inter_le_of_lowering P F hPF l h hh a A hA k D
      hDm hDcard hDA hray (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S) hC Λ hdep
    have hineqR : (F (Iic l)).toReal * P.real (A ∩ cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S) ≤
        2 * k * P.real (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S \ A) := by
      have ht := ENNReal.toReal_mono (by finiteness) hineq
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
        measureReal_def] using ht
    have herr : P.real (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S ∆ A) < ε :=
      ENNReal.toReal_lt_of_lt_ofReal happrox
    have hdiff : P.real (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S \ A) ≤
        P.real (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S ∆ A) :=
      measureReal_mono (by intro ω hω; exact Or.inl hω)
    have hlost : P.real (A \ cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S) ≤
        P.real (cylinder (α := fun _ : Edge ↦ ℝ≥0) Λ S ∆ A) :=
      measureReal_mono (by intro ω hω; exact Or.inr hω)
    have hsplit := measureReal_inter_add_sdiff (μ := P) (s := A) hC
    have hk : (0 : ℝ) ≤ 2 * k := by positivity
    nlinarith only [hineqR, hdiff, hlost, herr, hsplit, hp, hk]
  have hzero : P.real A = 0 := by
    by_contra hne
    have hpos : 0 < P.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    let b : ℝ := (F (Iic l)).toReal + 2 * k
    have hb : 0 < b + 1 := by dsimp [b]; positivity
    have he := hbound ((F (Iic l)).toReal * P.real A / (b + 1))
      (div_pos (mul_pos hp hpos) hb)
    have hid := div_mul_cancel₀ ((F (Iic l)).toReal * P.real A) (ne_of_gt hb)
    change (F (Iic l)).toReal * P.real A ≤
      b * ((F (Iic l)).toReal * P.real A / (b + 1)) at he
    nlinarith only [he, hid, div_pos (mul_pos hp hpos) hb]
  exact ((ENNReal.toReal_eq_zero_iff (P A)).1 hzero).resolve_right (measure_ne_top P A)

end AhlbergHoffman.Ordinary
