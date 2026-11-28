/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.WalkCost
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Sym
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The saving interface

The three predicates `si_levels`, `si_output_likelihood`, and `si_saving` record the
statements about random lowering of edge weights that the proof of strict convexity uses.

As in `Interfaces/MI.lean`, the predicates record conclusions. `si_levels F` assumes that `F` is a
probability law; its high cutoffs have exactly the properties in `measure_longPaths_fewHigh_le`.
`si_output_likelihood P F bHi aLo` assumes probability laws `P`, `F`, `IsIIDWeights P F`,
`aLo < bHi`, and positive low mass. `si_saving F` assumes probability `F` and
`F {weightEssInf F} < 1/2`. No moment or shape hypothesis is needed here.

Private inputs have an arbitrary probability law, independent of the whole
original weight field. The coupled space is explicitly
`(Config × U) × (E → Bool × ℝ≥0)`. Its last factor is a finite product of
Bernoulli coins and independent samples from the conditional low law.
The output retains the complete weight field and the private input, but
does not retain the newly adjoined auxiliary coordinates.

The replacement is the sample itself. Samples
are supported below `aLo` almost surely; accordingly edge and walk
monotonicity are simultaneous almost-sure assertions on the coupled space.
Saving is a probability on the auxiliary fibre at each fixed original
input outside the one exceptional event. It is not an unconditional
probability assertion. The typed Bernoulli parameter `ε : unitInterval`
is constrained by the equation `(ε : ℝ) = H / n` in `si_saving`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict

/-! ## Levels and the literal likelihood -/

/-- `p_L = ν([0,a_lo])`. -/
def siLowMass (F : Measure ℝ≥0) (aLo : ℝ≥0) : ℝ := (F (Iic aLo)).toReal

/-- `p_H = ν((b_hi,∞))`. -/
def siHighMass (F : Measure ℝ≥0) (bHi : ℝ≥0) : ℝ := (F (Ioi bHi)).toReal

/-- The real saving `Δ = b_hi-a_lo`, without truncated subtraction. -/
def siGap (bHi aLo : ℝ≥0) : ℝ := (bHi : ℝ) - (aLo : ℝ)

/-- Exactly the two permitted low-level choices, including an infimum atom. -/
def si_low_level (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (bHi aLo : ℝ≥0) : Prop :=
  (0 < F {weightEssInf F} ∧ aLo = weightEssInf F) ∨
    (F {weightEssInf F} = 0 ∧ weightEssInf F < aLo ∧ aLo < bHi)

/-- The levels for the random lowering, with the high cutoff supplied as in the estimate on paths
with few high edges. -/
def si_levels (F : Measure ℝ≥0) [IsProbabilityMeasure F] : Prop :=
  ∀ bHi : ℝ≥0, weightEssInf F < bHi → F (Iic bHi) < (1 / 2 : ℝ≥0∞) →
    ∀ aLo : ℝ≥0, si_low_level F bHi aLo →
      0 < siLowMass F aLo ∧
      1 - (F (Iic bHi)).toReal ≤ siHighMass F bHi ∧
      (1 / 2 : ℝ) < 1 - (F (Iic bHi)).toReal ∧ 0 < siGap bHi aLo

/-- The real-valued `L_ε(t)`, with both indicators explicit. -/
def siEdgeLikelihood (F : Measure ℝ≥0) (bHi aLo : ℝ≥0)
    (ε : unitInterval) (t : ℝ≥0) : ℝ :=
  1 + (ε : ℝ) *
    (siHighMass F bHi / siLowMass F aLo * (if t ≤ aLo then 1 else 0) -
      (if bHi < t then 1 else 0))

/-- `C_ν = p_H+p_H²/p_L`. -/
def siChiSquare (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) : ℝ :=
  siHighMass F bHi + siHighMass F bHi ^ 2 / siLowMass F aLo

/-- Product likelihood on the finite deterministic transformed edge set. -/
def siLikelihood (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) (ε : unitInterval)
    (E : Finset Edge) (ω : Config) : ℝ :=
  ∏ e ∈ E, siEdgeLikelihood F bHi aLo ε (ω e)

/-! ## Original, auxiliary, coupled, and output environments -/

/-- One independent coin and low sample for each edge in the fixed set. -/
@[reducible] def SIAuxiliary (E : Finset Edge) : Type := ↥E → Bool × ℝ≥0

/-- The auxiliary product law: all coins and samples are mutually independent.
The conditional law is normalized by Mathlib's `[| · ]`. -/
def siAuxiliaryLaw (F : Measure ℝ≥0) (aLo : ℝ≥0) (ε : unitInterval)
    (E : Finset Edge) : Measure (SIAuxiliary E) :=
  Measure.pi fun _ : ↥E =>
    (bernoulliMeasure true false ε).prod (F[|Iic aLo])

/-- The original complete environment, together with independent fresh auxiliaries. -/
@[reducible] def SIInput (U : Type*) (E : Finset Edge) : Type _ :=
  (Config × U) × SIAuxiliary E

/-- Explicit independence of the original weights, private inputs, and fresh inputs. -/
def siInputLaw {U : Type*} [MeasurableSpace U] (P : Measure Config) (ν : Measure U)
    (F : Measure ℝ≥0) (aLo : ℝ≥0) (ε : unitInterval) (E : Finset Edge) :
    Measure (SIInput U E) :=
  (P.prod ν).prod (siAuxiliaryLaw F aLo ε E)

/-- The replacement rule. Off `E` the original weight is retained. -/
def siLowered {U : Type*} (bHi : ℝ≥0) (E : Finset Edge)
    (z : SIInput U E) : Config :=
  fun e => if he : e ∈ E then
    if (z.2 ⟨e, he⟩).1 = true ∧ bHi < z.1.1 e then (z.2 ⟨e, he⟩).2 else z.1.1 e
  else z.1.1 e

/-- The changed complete environment; the private input is retained unchanged. -/
def siOutput {U : Type*} (bHi : ℝ≥0) (E : Finset Edge)
    (z : SIInput U E) : Config × U :=
  (siLowered bHi E z, z.1.2)

/-- The actual output marginal on all weights and the preexisting private input. -/
def siOutputLaw {U : Type*} [MeasurableSpace U] (P : Measure Config) (ν : Measure U)
    (F : Measure ℝ≥0) (bHi aLo : ℝ≥0) (ε : unitInterval) (E : Finset Edge) :
    Measure (Config × U) :=
  (siInputLaw P ν F aLo ε E).map (siOutput bHi E)

/-- **The likelihood of the output**: complete output likelihood, exact second moment, exponential
second-moment bound, and transfer of every measurable complete-output event.
The `withDensity` equality states the density without a choice of RN derivative. -/
def si_output_likelihood (P : Measure Config) (F : Measure ℝ≥0)
    (bHi aLo : ℝ≥0) : Prop :=
  ∀ (E : Finset Edge) (ε : unitInterval), 0 < (ε : ℝ) → (ε : ℝ) < 1 →
    ∀ (U : Type) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν],
      let original := P.prod ν
      let coupled := siInputLaw P ν F aLo ε E
      let output := siOutputLaw P ν F bHi aLo ε E
      let density := fun o : Config × U => ENNReal.ofReal (siLikelihood F bHi aLo ε E o.1)
      Measurable (siOutput (U := U) bHi E) ∧
      Measurable (siLikelihood F bHi aLo ε E) ∧
      (∀ ω : Config, 0 ≤ siLikelihood F bHi aLo ε E ω) ∧
      (∀ᵐ z ∂coupled, ∀ e : Edge, siLowered bHi E z e ≤ z.1.1 e) ∧
      (∀ z : SIInput U E,
        (∀ e : Edge, e ∉ E → siLowered bHi E z e = z.1.1 e) ∧
        (siOutput bHi E z).2 = z.1.2) ∧
      output = original.withDensity density ∧
      (∫⁻ o, density o ^ 2 ∂original) =
        ENNReal.ofReal ((1 + siChiSquare F bHi aLo * (ε : ℝ) ^ 2) ^ E.card) ∧
      (∫⁻ o, density o ^ 2 ∂original) ≤
        ENNReal.ofReal (Real.exp (siChiSquare F bHi aLo * E.card * (ε : ℝ) ^ 2)) ∧
      ∀ A : Set (Config × U), MeasurableSet A →
        output A ^ 2 ≤
          ENNReal.ofReal (Real.exp (siChiSquare F bHi aLo * E.card * (ε : ℝ) ^ 2)) *
            original A

/-! ## The deterministic region, selected path, and original exceptional event -/

/-- Exactly the lattice edges with both endpoints in `S`.
`S.sym2` includes all unordered endpoint pairs;
the subtype keeps precisely those which are edges of the existing grid. -/
def siRegionEdges (S : Finset (ℤ × ℤ)) : Finset Edge :=
  S.sym2.subtype (fun e => e ∈ grid.edgeSet)

/-- A finite lattice walk with its endpoints, allowing the endpoints to depend
on the original input. -/
structure SIPath where
  start : ℤ × ℤ
  finish : ℤ × ℤ
  walk : grid.Walk start finish

/-- A self-avoiding crossing of length at least `m`, chosen measurably from
the original inputs only. Fibre measurability is the discrete, countable
walk-space formulation, as in the selector of `MILength`. -/
def si_selected_crossing {U : Type*} [MeasurableSpace U] (E : Finset Edge) (m : ℕ)
    (ρ : Config × U → SIPath) : Prop :=
  (∀ path : SIPath, MeasurableSet {o | ρ o = path}) ∧
    ∀ o : Config × U, (ρ o).walk.IsPath ∧ m ≤ (ρ o).walk.length ∧
      ∀ d ∈ (ρ o).walk.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E

/-- Number of high edge occurrences, using the exact filter in
`measure_longPaths_fewHigh_le`. For self-avoiding paths these edges
are distinct. -/
def siHighEdgeCount (bHi : ℝ≥0) (ω : Config) {x y : ℤ × ℤ}
    (path : grid.Walk x y) : ℕ :=
  (path.darts.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length

/-- The exceptional event of the estimate on paths with few high edges, independent of the
selection rule and of all auxiliary/private inputs. It tests every path
length at least `m`, with threshold `θ` times that path's own length. -/
def siFewHighEvent (bHi : ℝ≥0) (θ : ℝ) (S : Finset (ℤ × ℤ)) (m : ℕ) : Set Config :=
  {ω | ∃ x ∈ S, ∃ y : ℤ × ℤ, ∃ path : grid.Walk x y,
    path.IsPath ∧ m ≤ path.length ∧ (siHighEdgeCount bHi ω path : ℝ) < θ * path.length}

/-- **The saving statement**, including the level data and complete-output likelihood.
All constants are chosen from `F` before the region,
scale, private law, or crossing rule. The exceptional event is fixed before
the universal quantifier over crossing rules. Conditional saving is the
auxiliary-fibre probability at each original input outside that event.
The final a.e. assertion controls every finite walk simultaneously, with
traversals counted by the existing `walkCost`. -/
def si_saving (F : Measure ℝ≥0) [IsProbabilityMeasure F] : Prop :=
  ∃ bHi : ℝ≥0, weightEssInf F < bHi ∧ F (Iic bHi) < (1 / 2 : ℝ≥0∞) ∧
    ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
      ∀ aLo : ℝ≥0, si_low_level F bHi aLo →
        0 < siLowMass F aLo ∧ 0 < siGap bHi aLo ∧
        ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
          si_output_likelihood P F bHi aLo ∧
          ∀ (U : Type) [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
              (S : Finset (ℤ × ℤ)) (C_V : ℝ) (n m : ℕ) (H : ℝ) (ε : unitInterval),
            1 ≤ m → 0 < H → 2 * H < (n : ℝ) → (ε : ℝ) = H / n →
            (S.card : ℝ) ≤ C_V * (n : ℝ) ^ 2 →
              let E := siRegionEdges S
              let failure := {o : Config × U | o.1 ∈ siFewHighEvent bHi θ S m}
              MeasurableSet failure ∧
              (P.prod ν) failure ≤
                ENNReal.ofReal (C * C_V * (n : ℝ) ^ 2 * Real.exp (-c * m)) ∧
              (∀ ρ : Config × U → SIPath, si_selected_crossing E m ρ →
                ∀ o : Config × U, o ∉ failure →
                  θ * m ≤ (siHighEdgeCount bHi o.1 (ρ o).walk : ℝ) ∧
                  ENNReal.ofReal (1 - Real.exp (-θ * m * H / n)) ≤
                    (siAuxiliaryLaw F aLo ε E)
                      {a | (walkCost (siLowered bHi E (o, a)) (ρ o).walk : ℝ) ≤
                        (walkCost o.1 (ρ o).walk : ℝ) - siGap bHi aLo}) ∧
              ∀ᵐ z ∂(siInputLaw P ν F aLo ε E),
                ∀ (x y : ℤ × ℤ) (path : grid.Walk x y),
                  walkCost (siLowered bHi E z) path ≤ walkCost z.1.1 path

end AhlbergHoffman.Strict
