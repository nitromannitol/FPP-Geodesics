/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P027
public import AhlbergHoffman.Strict.R415.Closure.Defs.SideFormula

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Side
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.RoadReuse
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Measurable
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Tracking
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Periods
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Arms
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Switches
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.CrossingLower
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Baseline
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.PrimaryMinimum

/-! # The primary slot on the aligned realization

Statements about the aligned recipes of `Realization.lean` and the current
row-equivariant per-offset product-kernel gauge `phasedGauge`.

Every estimate has the form `∃ C : StructuralConstant μ, ∀ S I, Side I → …`: the constant depends
only on the face, `H` and `Cnet`, never on the request, menu, `δ`, `n` or the road law.
None of these statements is a hypothesis anywhere.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Finite-cell comparison of the row-equivariant gauge.** For two labels of one world
whose PHASED registrations are neighbours in every offset mesh at every sample, the difference of
their phased gauges approximates the potential difference in `L¹` with error `K β`, `K`
structural. The proof is a three-term decomposition, with offset averaging at fixed phases.
The comparison hypothesis at radius `H + 3` around the phased registration follows from
`LocalComparison.localComparisonInputs` (radius `H` around the phase-free
registration, which is at most one cell away), telescoping through at most three reference
labels (error `3 Cnet β`); hence the window radius `phasedRadius = 8(H+3)+20`. Uses
`Access.signedKernel_ae_condExp`. -/
theorem gauge_label_comparison : ∃ K : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
    (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
      |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
    Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
      (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
        (I.Q F) ∧
    (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
      (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
        ∂I.Q F) ≤ K.at I * I.β := by
  simpa only [Closure.side_iff_formula] using
    (Closure.phase_average_gauge_comparison hPF hp hMoment hμ @Closure.gauge_increment_mean)

/-- The corrected marked period `k` of the road of copy `c`, labeled in world `w`, with that
label's own gauges: `C_k = Q(k,k+1) − g_{k+1} + g_k`.
Costs, road and gauges are those of the SAME label road `Gauges.road I w c`. -/
def labelPeriodCost {S : Schedule μ} (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (k : ℤ) (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
    (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) k

/-- **Corrected periods, for every label road.** Every corrected marked
period of every labeled road copy, in every comparison world, has `L¹` norm at most `Cg β`,
uniformly in the random phases. Instances: the primary walls, the baselines, the transition-world
walls and baselines (translated starts), and the spare periods. The proof uses additivity and
nonnegativity of the defect; every label denotes a marked cut of an admissible translated input road
in its own world; an inserted baseline has expected period defect
at most `β` in every world retaining its tube; fixed-phase defects are then mixed over the
phases. Uses the finite-cell comparison and the proved `LocalComparison.spatialMeasurable_phasePeriodDefect`,
`LocalComparison.phasePeriodDefect_moments`. -/
theorem labelPeriod_bound : ∃ Cg : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (labelPeriodCost hPF hp hMoment hμ I w c k) (I.Q F) ∧
      (∫ ω, |labelPeriodCost hPF hp hMoment hμ I w c k ω| ∂I.Q F) ≤ Cg.at I * I.β := by
  exact Proofs.PilotPrimary.labelPeriod_bound_of hPF hp hMoment hμ
    (gauge_label_comparison hPF hp hMoment hμ)

/-- **Inserted baselines are the label roads.** Under the side conditions, the label road of
the common primary baseline in the primary world and in every transition world, and of the common
spare baseline in every transition world, is the baseline generated in its own completion
(the whole tracking tube is retained in both worlds, so `Gauges.inputWorld` reuses the
completion). Deterministic, for every sample (insert the same path with the same private inputs). -/
theorem road_reuse (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) (ω : I.Ω) :
    Gauges.road I (primaryKey o) (baselineCopy I o) ω = baselineRoad I o ω ∧
      ∀ side i, Gauges.road I (transitionKey I o side i) (baselineCopy I o) ω = baselineRoad I o ω ∧
        Gauges.road I (transitionKey I o side i) (spareCopy I o) ω = spareRoad I o ω := by
  exact Proofs.PilotPrimary.road_reuse I hI o ω

/-- **Label switches at the cuts.** The baseline-to-wall gauge switch at every primary cut
has `L¹` norm at most `Cs β`; the switch is read at the canonical meeting, selected after
inspecting the environment, so the closed-window envelope is needed. Switches are at a common
physical vertex, so calibrations cancel. Uses the finite-cell comparison, the corrected-period bound,
the identification of baselines with label roads and the meeting statement for the canonical cuts. -/
theorem switch_bound : ∃ Cs : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (i : ℤ),
      Integrable (switchCost hPF hp hMoment hμ I o i) (I.Q F) ∧
      (∫ ω, |switchCost hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ Cs.at I * I.β := by
  exact Proofs.PilotPrimary.switch_bound_of hPF hp hMoment hμ
    (gauge_label_comparison hPF hp hMoment hμ)

/-- **Lower envelope of the physical crossing.** There is a local nonnegative variable
`U` with mean `≤ CN β` bounding the corrected crossing cost `L_i β` from below, simultaneously for
every competitor (calibration domination, then endpoint corrections). Uses the finite-cell
comparison, the corrected-period bound and the meeting statement for the canonical cuts. -/
theorem crossing_lower : ∃ CN : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (i : ℤ), ∃ U : I.Ω → ℝ, Integrable U (I.Q F) ∧ (∀ ω, 0 ≤ U ω) ∧
      (∫ ω, U ω ∂I.Q F) ≤ CN.at I * I.β ∧
      ∀ᵐ ω ∂I.Q F, -U ω ≤ crossing hPF hp hMoment hμ I o i ω * I.β := by
  exact Proofs.PilotPrimary.crossing_lower_of hPF hp hMoment hμ
    (gauge_label_comparison hPF hp hMoment hμ)

include hPF in
/-- **Canonical cuts are actual meetings.** Almost surely, for every slot, the primary
baseline meets primary wall `i` in the closed `8r × (1+s)8r` window, so `c_i` is a physical
common vertex (input tracking transferred through the world's measure-preserving inputs; planar
rectangle crossing). -/
theorem ae_cutHit (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ i, CutHit I o i ω := by
  exact Proofs.PilotPrimary.ae_cutHit I hPF hI o

/-- **Measurability of the aligned fields.** Every aligned slot field is measurable on the
world (measurable local extrema and selectors; roads with phase-dependent shifts). Uses the measurability of the gauges
and of the links (a countable-code argument); the transition links need the same countable-code argument
at arbitrary rows and translated starts. -/
theorem measurable_fields (S : Schedule μ) (I : Run P p S) (o : Fin 2) (i : ℤ) :
    Measurable (baseline hPF hp hMoment hμ I o i) ∧ Measurable (error hPF hp hMoment hμ I o i) ∧
      Measurable (cutGauge hPF hp hMoment hμ I o i) ∧ Measurable (spare hPF hp hMoment hμ I o i) ∧
      (∀ side, Measurable (transition hPF hp hMoment hμ I o side i)) ∧
      ∀ side j, Measurable (transitionLink hPF hp hMoment hμ I o side i j) := by
  exact Proofs.PilotPrimary.measurable_fields hPF hp hMoment hμ I o i

/-- **The residual arms.** `E|E_i| ≤ C₁ s`: the two signed wall
movements from the cuts to the link centers have nominal length `O(s)` in a bounded number of
wall periods; linear interpolation bounds them by `O(s)` times corrected periods. Uses the
corrected-period bound, the meeting statement and measurability. -/
theorem error_bound : ∃ C₁ : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (i : ℤ),
      Integrable (error hPF hp hMoment hμ I o i) (I.Q F) ∧
      (∫ ω, |error hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ C₁.at I * (I.request.s : ℝ) := by
  exact Proofs.PilotPrimary.error_bound_of hPF hp hMoment hμ (labelPeriod_bound hPF hp hMoment hμ)

/-- **The baseline competitor.** `E|B_i| ≤ C_B`: a corrected baseline window of nominal
length `1 ± 16r` (three corrected periods) plus the two cut switches. Uses the corrected-period bound, the identification of baselines with label roads,
the switch bound, the meeting statement and measurability. -/
theorem baseline_bound : ∃ CB : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (i : ℤ),
      Integrable (baseline hPF hp hMoment hμ I o i) (I.Q F) ∧
      (∫ ω, |baseline hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ CB.at I := by
  exact Proofs.PilotPrimary.baseline_bound_of hPF hp hMoment hμ
    (labelPeriod_bound hPF hp hMoment hμ) (switch_bound hPF hp hMoment hμ)

/-- **The primary minimum.** `E|Z_i| ≤ C₀` for
`Z_i = min(B_i, X_i/β + E_i)`: positive tail by the baseline competitor, negative tail by
the crossing envelope. -/
theorem primaryMinimum_bound : ∃ C₀ : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Side I → ∀ (o : Fin 2) (i : ℤ),
      Integrable (primaryMinimum hPF hp hMoment hμ I o i) (I.Q F) ∧
      (∫ ω, |primaryMinimum hPF hp hMoment hμ I o i ω| ∂I.Q F) ≤ C₀.at I := by
  exact Proofs.PilotPrimary.primaryMinimum_bound_of hPF hp hMoment hμ
    (crossing_lower hPF hp hMoment hμ) (baseline_bound hPF hp hMoment hμ)

end AhlbergHoffman.Strict.R415.Closure.Improvement
