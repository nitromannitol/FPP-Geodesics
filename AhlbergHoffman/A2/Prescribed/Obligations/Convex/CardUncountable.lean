/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import Mathlib.SetTheory.Cardinal.Continuum
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeCompact
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.MetricSpace.Perfect

/-!
# An uncountable `E_*` has the cardinality of the continuum
Part III, Section 5.2 (perfect set theorem: an uncountable compact D has cardinality 2^ℵ₀).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **An uncountable `E_*` has the cardinality of the continuum** (Part III, Section 5.2). -/
theorem card_extremeSlopes_of_not_countable (μ : PlaneNorm) (h : ¬ (extremeSlopes μ).Countable) :
    Cardinal.mk (extremeSlopes μ) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · -- upper bound: a continuous linear form is determined by its values on the standard basis
    have hinj : Function.Injective
        (fun ρ : extremeSlopes μ =>
          ((ρ : Plane →L[ℝ] ℝ) (EuclideanSpace.single 0 1),
            (ρ : Plane →L[ℝ] ℝ) (EuclideanSpace.single 1 1))) := by
      intro ρ σ hρσ
      apply Subtype.ext
      ext x
      have h0 := congrArg Prod.fst hρσ
      have h1 := congrArg Prod.snd hρσ
      have hlin : (ρ : Plane →L[ℝ] ℝ).toLinearMap = (σ : Plane →L[ℝ] ℝ).toLinearMap := by
        refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
        fin_cases i
        · simpa using h0
        · simpa using h1
      exact LinearMap.congr_fun hlin x
    have hle := Cardinal.mk_le_of_injective hinj
    simpa [Cardinal.mk_real, Cardinal.continuum_mul_self] using hle
  · -- lower bound: the perfect set theorem for the closed uncountable set `E_*`
    obtain ⟨f, hf, -, hfinj⟩ :=
      (isCompact_extremeSlopes μ).isClosed.exists_nat_bool_injection_of_not_countable h
    have hinj : Function.Injective
        (fun x : ℕ → Bool => (⟨f x, hf ⟨x, rfl⟩⟩ : extremeSlopes μ)) := by
      intro x y hxy
      exact hfinj (congrArg Subtype.val hxy)
    simpa using Cardinal.mk_le_of_injective hinj

end AhlbergHoffman.A2.Prescribed
