/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.Transitions
public import AhlbergHoffman.Strict.R415.Recipes.Output.Foreign
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WallShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.RoadShiftCov
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.Reindex
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.InfimumShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.PrimaryShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.GaugeShift

/-! # Covariance of the current fields under the slot shift

Seven covariance statements (walls, roads, gauges, crossing infima, the primary minimum, the
transition costs and the spare period), and the definition `RoadShift`. Slot covariance
(`slot_covariant`, in `Replacement.lean`) is then proved from them and from the almost-sure
meeting events (`ae_cutHit`, `ae_transitionHit`). The transition costs read `baselineRoad` and
`spareRoad` directly, so the identification of baselines with label roads is not used. The default
`(0, 0)` of `meetPair` is not covariant, which is why the statements for the primary minimum and
the transition costs assume the meetings.

Notation: `θ = slotShift I o k` (the world shift by `δ = k • I.periods o`, translating only the
transition world starts), `κ = transitionKeyShift.act δ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Improvement

open Integrator Recipes Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- `R'` is `R` reindexed by some `m`, translated by `-z`, with nominal clock lowered by `c`: the
conclusion shape of `AdmissibleRoad.covariance`. -/
def RoadShift (R R' : ParametrizedWalk) (z : ℤ × ℤ) (c : ℤ) : Prop :=
  ∃ m : ℤ, (∀ i : ℤ, R.1.1 (i + m) = R'.1.1 i + z) ∧ ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c

/-- **Exact wall covariance.** Wall `j` of an orientation-`o` world after the slot shift is wall
`j + k` of the shifted key, translated back by the slot displacement, with the same occurrence labels and
nominal clock (copies, seeds and phases move with the spatial index). -/
theorem wall_slotShift {S : Schedule μ} (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j : ℤ) (ω : I.Ω) :
    Links.wall I w j (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (transitionKeyShift.act (k • I.periods o) w) (j + k) ω)
        (-(k • I.periods o)) := by
  exact Proofs.PilotReplacement.wall_slotShift_eq I o k w hw j ω

include hPF in
/-- **Almost sure covariance of the baseline and spare roads** along the slot displacement
(rule covariance); compare the proved `LocalComparison.ae_worldRoad_covariance`. -/
theorem ae_road_slotShift (S : Schedule μ) (I : Run P p S) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F,
      RoadShift (baselineRoad I o ω) (baselineRoad I o (slotShift I o k ω)) (k • I.periods o) k ∧
        RoadShift (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k := by
  exact Proofs.PilotReplacement.ae_road_slotShift_eq hPF S I o k

/-- **Almost sure covariance of the phased gauges.** Every marked wall gauge of an orientation-`o` world,
and the spare gauge, is covariant under the slot shift (the spare marked cuts move by `k`).
Uses the wall covariance and the covariance of the roads. -/
theorem ae_phasedGauge_slotShift (S : Schedule μ) (I : Run P p S) (hI : Side I) (o : Fin 2)
    (k : ℤ) :
    ∀ᵐ ω ∂I.Q F,
      (∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
        phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
          phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
            ω K) ∧
        ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
          spareGauge hPF hp hMoment hμ I o (K + k) ω := by
  exact Proofs.PilotReplacement.ae_phasedGauge_slotShift_eq hPF hp hMoment hμ I hI o k

/-- **Covariance of the crossing infima** (deterministic given the gauge identities at `ω`). The row
moves by `k s` in a world with a fixed key and by `0` in a translated (transition) world. Uses the wall covariance. -/
theorem phasedInfimum_slotShift {S : Schedule μ} (I : Run P p S) (_hI : Side I) (o : Fin 2) (k : ℤ)
    (ω : I.Ω)
    (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K)
    (w : WorldKey) (hw : Gauges.orientation w = o) (j : ℤ) (row : ℝ) :
    phasedInfimum hPF hp hMoment hμ I w j row (slotShift I o k ω) =
      phasedInfimum hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
        (row + ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ)) ω := by
  exact Proofs.PilotReplacement.phasedInfimum_slotShift_eq hPF hp hMoment hμ I o k ω hg w hw j row

/-- **Covariance of the primary minimum** (deterministic given the baseline relation and the gauge identities at
`ω`, on the event that both cuts of slot `j + k` are actual meetings).
Uses the wall covariance and the covariance of the crossing infima. -/
theorem primaryMinimum_slotShift {S : Schedule μ} (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ)
    (ω : I.Ω)
    (hb : RoadShift (baselineRoad I o ω) (baselineRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K)
    (j : ℤ) (hcut : CutHit I o (j + k) ω ∧ CutHit I o (j + k + 1) ω) :
    primaryMinimum hPF hp hMoment hμ I o (j + k) ω =
      primaryMinimum hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  exact Proofs.PilotReplacement.primaryMinimum_slotShift_eq hPF hp hMoment hμ I hI o k ω hb hg j hcut

/-- **Covariance of the transition costs** (deterministic given the road relations and the gauge identities at
`ω`, on the event that the cuts and both transition meetings are actual meetings). Uses the wall covariance and the covariance of the crossing infima. -/
theorem transition_slotShift {S : Schedule μ} (I : Run P p S) (_hI : Side I) (o : Fin 2) (k : ℤ)
    (ω : I.Ω)
    (hb : RoadShift (baselineRoad I o ω) (baselineRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hs : RoadShift (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K)
    (hsg : ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
      spareGauge hPF hp hMoment hμ I o (K + k) ω)
    (side : Fin 2) (j : ℤ) (hcut : CutHit I o (j + k) ω ∧ CutHit I o (j + k + 1) ω)
    (htr : TransitionHit I o side (j + k) ω) :
    transition hPF hp hMoment hμ I o side (j + k) ω =
      transition hPF hp hMoment hμ I o side j (slotShift I o k ω) := by
  exact Proofs.PilotReplacement.transition_slotShift_eq hPF hp hMoment hμ I o k ω hg hb hs hsg side j
    hcut htr.1 htr.2

/-- **Covariance of the spare period** (deterministic given the spare road relation and the spare gauge identity
at `ω`). -/
theorem spare_slotShift {S : Schedule μ} (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hs : RoadShift (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hsg : ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
      spareGauge hPF hp hMoment hμ I o (K + k) ω)
    (j : ℤ) :
    spare hPF hp hMoment hμ I o (j + k) ω = spare hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  exact Proofs.PilotReplacement.spare_slotShift_eq hPF hp hMoment hμ I o k ω hs hsg j

end AhlbergHoffman.Strict.R415.Closure.Improvement
