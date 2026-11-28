/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Strict.Statements.WeightEssInf

/-!
# The law of the differentiability theorem

Source: Part I, Section 1: i.i.d. finite
nonnegative weights of law `ν`, `a₀ = ess inf t_e`, `E Y² < ∞` for `Y` the minimum of four independent copies, and
`ν({a₀}) < 1/2` ("Atoms elsewhere are allowed"). Sections 3–8 and the function assertion of Part I, Section 11 work under this law
("the broader law", Part I, Sections 1, 9 and 11); assumption A1 is its atomless case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary

/-- **The broader law** (Part I, Section 1): `P` is an i.i.d. product of a probability law `F` on `[0, ∞)` whose
atom at its essential infimum has mass less than `1/2`, and the minimum of the four weights at the origin has a finite
second moment. -/
def BroaderLaw (P : Measure Config) : Prop :=
  ∃ F : Measure ℝ≥0, ∃ _ : IsProbabilityMeasure F, IsIIDWeights P F ∧
    F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞) ∧
    ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0))) (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1))))
      : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞

/-- Assumption A1 is the atomless case of the broader law: an atomless `F` has no atom at its essential infimum. -/
theorem _root_.AhlbergHoffman.AssumptionA1.broaderLaw {P : Measure Config} (h : AssumptionA1 P) :
    BroaderLaw P := by
  obtain ⟨F, hF, hiid, hatom, hmom⟩ := h
  refine ⟨F, hF, hiid, ?_, hmom⟩
  rw [hatom]
  norm_num

/-- The broader law unpacks into an i.i.d. law `F` with a probability measure and atom less than `1/2` at its
essential infimum. -/
theorem BroaderLaw.exists_atom_lt_half {P : Measure Config} (h : BroaderLaw P) :
    ∃ F : Measure ℝ≥0, ∃ _ : IsProbabilityMeasure F, IsIIDWeights P F ∧
      F {Strict.weightEssInf F} < (1 / 2 : ℝ≥0∞) := by
  obtain ⟨F, hF, hiid, hatom, -⟩ := h
  exact ⟨F, hF, hiid, hatom⟩

/-- The broader law gives an i.i.d. product law `F` of the weights. -/
theorem BroaderLaw.exists_isIIDWeights {P : Measure Config} (h : BroaderLaw P) :
    ∃ F : Measure ℝ≥0, ∃ _ : IsProbabilityMeasure F, IsIIDWeights P F := by
  obtain ⟨F, hF, hiid, -⟩ := h.exists_atom_lt_half
  exact ⟨F, hF, hiid⟩

/-- The second-moment bound of the broader law: the minimum of the four origin weights is square integrable. -/
theorem BroaderLaw.lintegral_sq_min_lt_top {P : Measure Config} (h : BroaderLaw P) :
    ∫⁻ ω, ((min (min (ω (hEdge 0)) (ω (vEdge 0))) (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1))))
      : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P < ∞ := by
  obtain ⟨F, hF, hiid, hatom, hmom⟩ := h
  exact hmom

/-- A measure with the broader law is a probability measure (its edge marginals are probability laws). -/
theorem BroaderLaw.isProbabilityMeasure {P : Measure Config} (h : BroaderLaw P) : IsProbabilityMeasure P := by
  obtain ⟨F, hF, hiid, -⟩ := h
  exact (hiid.2 (hEdge 0)).isProbabilityMeasure

end AhlbergHoffman.Ordinary
