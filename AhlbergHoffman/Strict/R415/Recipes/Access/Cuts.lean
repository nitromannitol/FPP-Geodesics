/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Templates
public import AhlbergHoffman.Strict.R415.P4.Probability.Candidates
public import AhlbergHoffman.Strict.R415.Integrator.Data
import Mathlib.Tactic

/-! # Selected cuts on the common world

This file treats the joint objective
`S_c = W_c/β + V_c/a_n`, the envelope `E_z = max_{tuples} min_j S_{c_j}`, the
selection of the minimizing candidate, and the tail `P(E_z > t) ≤ C_K min(1,t^{-m})`,
together with the local cut-error field and its fixed range.

Everything is on `I.Ω` with law `I.Q F`. Independence of separated candidates is
`iIndep` of the world's primitive coordinates; a candidate's support is a set of
primitives and its objective is measurable for `World.observation` of that set.
The objectives themselves (the access and gauge envelopes) are inputs here.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {μ : PlaneNorm} {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {S : Schedule μ}

/-- The primitive coordinates of the world are independent under its law. -/
theorem world_iIndep (F : Measure ℝ≥0) [IsProbabilityMeasure F] (I : Run P p S) :
    iIndep (fun i : I.Coord => MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance)
      (I.Q F) := by
  have h := (iIndepFun_iff_iIndep _ _ _).mp
    (iIndepFun_infinitePi (P := World.coordinateLaw I.U I.periods I.plan.phaseSize F)
      (X := fun _ x => x) (fun _ => measurable_id))
  exact h

/-! ### The joint objective and the selected candidate -/

section Objective

variable {Ω : Type*}

/-- The normalized joint objective `S_c = W_c/β + V_c/a`,
for the access envelope `W_c` and the gauge envelope `V_c`. -/
def jointObjective (β a : ℝ) (W V : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  W ω / β.toNNReal + V ω / a.toNNReal

theorem le_mul_jointObjective_left {β a : ℝ} (hβ : 0 < β) (W V : Ω → ℝ≥0) (ω : Ω) :
    (W ω : ℝ) ≤ β * jointObjective β a W V ω := by
  have h : W ω / β.toNNReal ≤ jointObjective β a W V ω := le_self_add
  have h' : ((W ω / β.toNNReal : ℝ≥0) : ℝ) ≤ (jointObjective β a W V ω : ℝ) := by exact_mod_cast h
  rw [NNReal.coe_div, Real.coe_toNNReal _ hβ.le, div_le_iff₀ hβ] at h'
  linarith

theorem le_mul_jointObjective_right {β a : ℝ} (ha : 0 < a) (W V : Ω → ℝ≥0) (ω : Ω) :
    (V ω : ℝ) ≤ a * jointObjective β a W V ω := by
  have h : V ω / a.toNNReal ≤ jointObjective β a W V ω := le_add_self
  have h' : ((V ω / a.toNNReal : ℝ≥0) : ℝ) ≤ (jointObjective β a W V ω : ℝ) := by exact_mod_cast h
  rw [NNReal.coe_div, Real.coe_toNNReal _ ha.le, div_le_iff₀ ha] at h'
  linarith

/-- The cut envelope `E_z`: the maximum, over the finite
inventory `T` of separated candidate tuples at one mark, of the minimal objective
in the tuple. It is formed before any path is chosen. -/
def cutEnvelope {J : ℕ} (m : ℕ+) (Sobj : Fin J → Ω → ℝ≥0)
    (T : Finset (Fin (m : ℕ) → Fin J)) (ω : Ω) : ℝ≥0 :=
  P4.candidateMaximum m Sobj T ω

end Objective

/-! ### Estimates on the world -/

/-- **`CutTails` from local cut-error templates.** If the cut-error field is
dominated by `r'` template fields, each measurable for the observation of a
primitive support, a colouring makes distinct same-coloured sites have disjoint
supports (fixed range), and each template has the fourth-power
tail, then `CutTails` holds on the world. -/
theorem cutTails_of_local (F : Measure ℝ≥0) [IsProbabilityMeasure F] (I : Run P p S)
    {r' : ℕ} {q : ℕ+} {A : ℝ} (E : Site → I.Ω → ℝ≥0) (Et : Fin r' → Site → I.Ω → ℝ≥0)
    (supp : Fin r' → Site → Set I.Coord)
    (hloc : ∀ ν z, Measurable[World.observation (supp ν z)] (Et ν z))
    (col : Site → Fin (q : ℕ))
    (hcol : ∀ ν z z', z ≠ z' → col z = col z' → Disjoint (supp ν z) (supp ν z'))
    (hdom : ∀ z ω, E z ω ≤ ∑ ν, Et ν z ω)
    (htail : ∀ ν z (t : ℝ), 1 ≤ t → I.Q F {ω | t < (Et ν z ω : ℝ)} ≤ ENNReal.ofReal (A / t ^ 4)) :
    CutTails (I.Q F) E r' q A := by
  let sigma : I.Coord → MeasurableSpace I.Ω :=
    fun i => MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance
  have hσ : ∀ i, sigma i ≤ (inferInstance : MeasurableSpace I.Ω) :=
    fun i => (measurable_pi_apply i).comap_le
  refine ⟨Et, col, fun ν z => (hloc ν z).mono (iSup₂_le fun i _ => hσ i) le_rfl, hdom,
    fun ν k => ?_, htail⟩
  refine P4.iIndepFun_of_disjoint_supports sigma hσ (world_iIndep F I)
    (fun z : {z : Site // col z = k} => supp ν z) ?_ (fun z => Et ν z) (fun z => hloc ν z)
  intro z z' hzz'
  exact hcol ν z z' (fun h => hzz' (Subtype.ext h)) (z.2.trans z'.2.symm)

end AhlbergHoffman.Strict.R415.Recipes.Access
