/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Improvement.Core.Gauge
public import AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIndependentOfLengthAux

/-!
# The marked gauge does not depend on the number of periods (`found:eq-gauge-formula`)

Source: Part V, (4.2) and Section 4.2: "Thus all these integers `j` give the same value." The marked gauge is defined in the
Core with `j = 100`; the paper allows every `j ≥ 100`. Spatial locality and coordinate comparison give padding at most
21 about each nominal interval, so every period after the first hundred is a function of inputs outside the window
`U_x = x + [-40,40]²` and its centered projection vanishes. Hence the centered conditional mean of the forward excess of
`j` periods is almost surely the one of `100` periods. The window radius `40` leaves a margin of `39` over the
padding, which is absorbed for `n` larger than a threshold depending on the geometry (the lattice step is at most
`K_lat / n`). Uses the integrability of the forward excess (finite period means, `prepare_law`) and locality of
the road record (`AdmissibleRoad.locality`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The centered conditional mean of the forward excess of `j ≥ 100` periods is almost surely the one of `100`
periods (Part V, Section 4.2). -/
theorem markedGauge_independent_of_length
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (c : RoadCopy Λ) (i : ℤ) (j : ℕ), 100 ≤ j →
      letI := worldMeasurableSpace π.U Λ
      ∀ᵐ x ∂(worldLaw P π.U Λ),
        centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i j) x =
          centeredCond P (gaugeWindow g n c i) (fun y => copyForward π c y i 100) x := by
  obtain ⟨m, hm⟩ := exists_nat_ge (latticeConstant g)
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, ?_⟩
  intro n hn π Λ c i j hj
  have hmn : m + 1 ≤ (n : ℕ) := hn
  have hscale : latticeConstant g ≤ (n : ℝ) :=
    hm.trans (by exact_mod_cast (Nat.le_succ m).trans hmn)
  exact MarkedGaugeIndependentOfLengthAux.independent_of_length
    F hPF p hp hMoment hAtom hμ hscale π c i j hj

end AhlbergHoffman.Strict.Improvement
