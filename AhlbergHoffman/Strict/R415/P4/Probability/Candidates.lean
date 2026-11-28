/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic

/-!
# The finite maximum over separated candidate tuples

A function on `Fin m` is the
fixed-length tuple; no tuple is chosen after inspecting the configuration.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P4

variable {Ω : Type*} [MeasurableSpace Ω]

def candidateMinimum {J : ℕ} (m : ℕ+) (U : Fin J → Ω → ℝ≥0)
    (tuple : Fin (m : ℕ) → Fin J) (ω : Ω) : ℝ≥0 :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => U (tuple i) ω)

def candidateMaximum {J : ℕ} (m : ℕ+) (U : Fin J → Ω → ℝ≥0)
    (T : Finset (Fin (m : ℕ) → Fin J)) (ω : Ω) : ℝ≥0 :=
  T.sup (fun tuple => candidateMinimum m U tuple ω)

theorem measurable_candidateMinimum {J : ℕ} (m : ℕ+) (U : Fin J → Ω → ℝ≥0)
    (hU : ∀ c, Measurable (U c)) (tuple : Fin (m : ℕ) → Fin J) :
    Measurable (candidateMinimum m U tuple) := by
  have hm (s : Finset (Fin (m : ℕ))) (hs : s.Nonempty) :
      Measurable (fun ω => s.inf' hs (fun i => U (tuple i) ω)) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa only [Finset.inf'_singleton] using hU (tuple i)
    | cons i s hi hs ih =>
      simpa only [Finset.inf'_cons hs] using (hU (tuple i)).min ih
  exact hm Finset.univ Finset.univ_nonempty

theorem measurable_candidateMaximum {J : ℕ} (m : ℕ+) (U : Fin J → Ω → ℝ≥0)
    (hU : ∀ c, Measurable (U c)) (T : Finset (Fin (m : ℕ) → Fin J)) :
    Measurable (candidateMaximum m U T) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact measurable_const
  | @insert tuple T ht ih =>
    change Measurable (fun ω => (insert tuple T).sup (fun τ => candidateMinimum m U τ ω))
    simp only [Finset.sup_insert]
    exact (measurable_candidateMinimum m U hU tuple).sup ih

omit [MeasurableSpace Ω] in
theorem candidateMinimum_le_maximum {J : ℕ} (m : ℕ+) (U : Fin J → Ω → ℝ≥0)
    (T : Finset (Fin (m : ℕ) → Fin J)) {tuple : Fin (m : ℕ) → Fin J} (h : tuple ∈ T) (ω : Ω) :
    candidateMinimum m U tuple ω ≤ candidateMaximum m U T ω := by
  exact Finset.le_sup (f := fun τ => candidateMinimum m U τ ω) h

end AhlbergHoffman.Strict.R415.P4
