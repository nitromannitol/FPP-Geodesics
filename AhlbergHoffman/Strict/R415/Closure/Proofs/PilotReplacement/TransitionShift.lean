/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.PrimaryShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TLocal
import Mathlib.Tactic

/-! # The transition costs under the slot shift

The slot shift maps the transition world of slot `j` to that of slot `j + k` (its key is translated
by `δ`), with no column offset: walls, centers, wall heights, marked gauges and crossing infima of
wall `j'` at `θ ω` are those of wall `j' + k` at `ω`, and the rows are translation invariant
(`transitionRow_add`). The baseline and spare relations (`RoadShiftCov`) move the transition meetings by the
roads' index shifts when the meetings exist (`transitionMeeting_slotShift`), and the spare cuts by
the spare shift (`spareCut_slotShift`). `transition_slotShift_eq` is the slot shift of the transition costs; its meeting hypotheses
are `TransitionHit` unfolded.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The transition worlds under the slot shift -/

theorem kT_mem (side : Fin 2) : kT side ∈ transKinds := by
  unfold kT
  split_ifs <;> decide

theorem transitionKey_slotShift (I : Run P p S) (o side : Fin 2) (k j : ℤ) :
    transitionKeyShift.act (k • I.periods o) (transitionKey I o side j) =
      transitionKey I o side (j + k) := by
  rw [transitionKey_eq', transitionKey_eq', keyShift_worldKey, ite_eq_left (kT_mem side), add_zsmul]

theorem orientation_transitionKey (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Gauges.orientation (transitionKey I o side i) = o := by
  rw [transitionKey_eq']
  exact Gauges.orientation_worldKey _ _ _

theorem originColumn_transitionKey (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Gauges.originColumn I (transitionKey I o side i) = i := by
  rw [transitionKey_eq']
  exact Gauges.originColumn_worldKey_period I _ o i

/-- Transition worlds have no column offset under the slot shift. -/
theorem transOffset (I : Run P p S) (o side : Fin 2) (k j : ℤ) :
    ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o)
      (transitionKey I o side j)) - Gauges.originColumn I (transitionKey I o side j))) = 0 := by
  rw [transitionKey_slotShift, originColumn_transitionKey, originColumn_transitionKey]
  push_cast
  ring

theorem wall_trans_slotShift (I : Run P p S) (o side : Fin 2) (k j j' : ℤ) (ω : I.Ω) :
    Links.wall I (transitionKey I o side j) j' (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (transitionKey I o side (j + k)) (j' + k) ω)
        (-(k • I.periods o)) := by
  have h := wall_slotShift_eq I o k (transitionKey I o side j)
    (orientation_transitionKey I o side j) j' ω
  rw [transitionKey_slotShift] at h
  exact h

theorem environment_trans_slotShift (I : Run P p S) (o side : Fin 2) (k j : ℤ) (ω : I.Ω) :
    Gauges.environment I (transitionKey I o side j) (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (Gauges.environment I (transitionKey I o side (j + k)) ω) := by
  have h := environment_slotShift' I o k (transitionKey I o side j)
    (orientation_transitionKey I o side j) ω
  rw [transitionKey_slotShift] at h
  exact h

theorem center_trans_slotShift (I : Run P p S) (o side : Fin 2) (k j j' : ℤ) (y : ℝ) (ω : I.Ω) :
    Links.center I (transitionKey I o side j) j' y (slotShift I o k ω) =
      Links.center I (transitionKey I o side (j + k)) (j' + k) y ω := by
  have h := center_slotShift I o k (transitionKey I o side j)
    (orientation_transitionKey I o side j) j' y ω
  rw [transOffset, zero_mul, add_zero, transitionKey_slotShift] at h
  exact h

theorem wallHeight_trans_slotShift (I : Run P p S) (o side : Fin 2) (k j j' : ℤ) (ω : I.Ω) :
    Closure.Improvement.wallHeight I (transitionKey I o side (j + k)) (j' + k) ω =
      Closure.Improvement.wallHeight I (transitionKey I o side j) j' (slotShift I o k ω) := by
  have h := wallHeight_slotShift I o k (transitionKey I o side j)
    (orientation_transitionKey I o side j) j' ω
  rw [transOffset, zero_mul, add_zero, transitionKey_slotShift] at h
  exact h

theorem transitionStart_add (side : Fin 2) (j k : ℤ) :
    transitionStart side (j + k) = transitionStart side j + k := by
  unfold transitionStart
  split_ifs <;> ring

theorem transitionRow_add (I : Run P p S) (side : Fin 2) (j k j' : ℤ) :
    transitionRow I side (j + k) (j' + k) = transitionRow I side j j' := by
  unfold transitionRow transitionRowAbs
  split_ifs <;> simp only [Deterministic.Slots.incomingRow, Deterministic.Slots.outgoingRow] <;>
    push_cast <;> ring

theorem transitionCenter_slotShift (I : Run P p S) (o side : Fin 2) (k j j' : ℤ) (y : ℝ)
    (ω : I.Ω) :
    transitionCenter I o side j j' y (slotShift I o k ω) =
      transitionCenter I o side (j + k) (j' + k) y ω :=
  center_trans_slotShift I o side k j j' y ω

theorem rawOccurrenceCost_translateRoad (h : Plane →L[ℝ] ℝ) (env : Config) (V : ParametrizedWalk)
    (z : ℤ × ℤ) (u v : ℝ) :
    P2.rawOccurrenceCost h (Shape.shift z env) (P1.translateRoad V (-z)) u v =
      P2.rawOccurrenceCost h env V u v := by
  refine (rawOccurrenceCost_translate h env z (V := V) (W := P1.translateRoad V (-z)) ?_ u v).symm
  intro i
  exact (neg_add_cancel_right _ _).symm

/-- **Transition meetings move by the road's index shift** (when the meeting exists). -/
theorem transitionMeeting_slotShift (I : Run P p S) (o side : Fin 2) (k : ℤ) (ω : I.Ω)
    {R R' : ParametrizedWalk} (m : ℤ) (hv : ∀ i, R.1.1 (i + m) = R'.1.1 i + k • I.periods o)
    (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + k) (lift : ℝ) (j j' J : ℤ) (hJ : J = j' + k)
    (hex : ∃ a b, P1.windowMeeting ((J : ℝ) - Recipes.Primary.cutRadius I)
      ((J : ℝ) + Recipes.Primary.cutRadius I)
      (((J - (j + k) : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
        Closure.Improvement.wallHeight I (transitionKey I o side (j + k)) J ω -
          Recipes.Primary.heightRadius I)
      (((J - (j + k) : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
        Closure.Improvement.wallHeight I (transitionKey I o side (j + k)) J ω +
          Recipes.Primary.heightRadius I)
      (R, Links.wall I (transitionKey I o side (j + k)) J ω) a b) :
    transitionMeeting I o side (j + k) R lift J ω =
      transitionMeeting I o side j R' lift j' (slotShift I o k ω) + (m, 0) := by
  subst hJ
  have hh := wallHeight_trans_slotShift I o side k j j' ω
  have e1 : ((j' + k : ℤ) : ℝ) - Recipes.Primary.cutRadius I =
      ((j' : ℝ) - Recipes.Primary.cutRadius I) + (k : ℝ) := by push_cast; ring
  have e2 : ((j' + k : ℤ) : ℝ) + Recipes.Primary.cutRadius I =
      ((j' : ℝ) + Recipes.Primary.cutRadius I) + (k : ℝ) := by push_cast; ring
  have e0 : j' + k - (j + k) = j' - j := by ring
  rw [e0, hh, e1, e2] at hex
  unfold transitionMeeting wallMeeting
  rw [e0, hh, e1, e2, wall_trans_slotShift I o side k j j' ω]
  exact meetPair_reindex_translate _ m (k • I.periods o) k hv hc _ _ _ _ hex

theorem spareCut_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (m : ℤ)
    (hc : ∀ t : ℝ, (spareRoad I o ω).1.2 (t + m) = (spareRoad I o (slotShift I o k ω)).1.2 t + k)
    (K : ℤ) :
    spareCut I o (K + k) ω = spareCut I o K (slotShift I o k ω) + m := by
  unfold spareCut
  rw [← cutParameter_reindex m k hc, Int.cast_add]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
  (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
    phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
        ω K)

include hg in
theorem markedGauge_trans_slotShift (side : Fin 2) (j j' : ℤ) :
    phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side j) j' (slotShift I o k ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side (j + k)) (j' + k) ω := by
  funext K
  have h := hg (transitionKey I o side j) (orientation_transitionKey I o side j) j' K
  rw [transitionKey_slotShift] at h
  exact h

include hg in
theorem transitionLink_slotShift (side : Fin 2) (j j' : ℤ) :
    transitionLink hPF hp hMoment hμ I o side j j' (slotShift I o k ω) =
      transitionLink hPF hp hMoment hμ I o side (j + k) (j' + k) ω := by
  unfold transitionLink
  have h := phasedInfimum_slotShift_eq hPF hp hMoment hμ I o k ω hg (transitionKey I o side j)
    (orientation_transitionKey I o side j) j' (transitionRow I side j j')
  rw [transOffset, zero_mul, add_zero, transitionKey_slotShift] at h
  rw [h, transitionRow_add]

include hg in
theorem transitionCenterGauge_slotShift (side : Fin 2) (j j' : ℤ) (y : ℝ) :
    transitionCenterGauge hPF hp hMoment hμ I o side j j' y (slotShift I o k ω) =
      transitionCenterGauge hPF hp hMoment hμ I o side (j + k) (j' + k) y ω := by
  unfold transitionCenterGauge phasedInterpolatedGauge
  rw [markedGauge_trans_slotShift hPF hp hMoment hμ I o k ω hg, environment_trans_slotShift,
    wall_trans_slotShift, transitionCenter_slotShift, interpolatedGauge_translateRoad]

include hg in
theorem chainInterior_slotShift (side : Fin 2) (j : ℤ) :
    chainInterior hPF hp hMoment hμ I o side j (slotShift I o k ω) =
      chainInterior hPF hp hMoment hμ I o side (j + k) ω := by
  have e1 : ∀ t : ℕ, transitionStart side (j + k) + 1 + (t : ℤ) =
      transitionStart side j + 1 + t + k := by
    intro t; rw [transitionStart_add]; ring
  have e2 : ∀ t : ℕ, transitionStart side (j + k) + 2 + (t : ℤ) =
      transitionStart side j + 2 + t + k := by
    intro t; rw [transitionStart_add]; ring
  simp only [chainInterior, transitionEnvironment, transitionWall, e1, e2, transitionRow_add,
    transitionLink_slotShift hPF hp hMoment hμ I o k ω hg,
    markedGauge_trans_slotShift hPF hp hMoment hμ I o k ω hg, environment_trans_slotShift,
    wall_trans_slotShift, transitionCenter_slotShift, correctedOccurrenceCost_translateRoad]

include hg in
theorem chainEnds_slotShift (side : Fin 2) (j first last : ℤ) :
    chainEnds hPF hp hMoment hμ I o side j first last (slotShift I o k ω) =
      chainEnds hPF hp hMoment hμ I o side (j + k) first last ω := by
  have e1 : transitionStart side (j + k) + 1 = transitionStart side j + 1 + k := by
    rw [transitionStart_add]; ring
  have e62 : transitionStart side (j + k) + 62 = transitionStart side j + 62 + k := by
    rw [transitionStart_add]; ring
  have e63 : transitionStart side (j + k) + 63 = transitionStart side j + 63 + k := by
    rw [transitionStart_add]; ring
  simp only [chainEnds, transitionEnvironment, transitionWall, e1, e62, e63, transitionRow_add,
    transitionCenterGauge_slotShift hPF hp hMoment hμ I o k ω hg, environment_trans_slotShift,
    wall_trans_slotShift, transitionCenter_slotShift, rawOccurrenceCost_translateRoad]

include hg in
theorem incomingRaw_slotShift (m m' : ℤ)
    (hv : ∀ i, (baselineRoad I o ω).1.1 (i + m) =
      (baselineRoad I o (slotShift I o k ω)).1.1 i + k • I.periods o)
    (hv' : ∀ i, (spareRoad I o ω).1.1 (i + m') =
      (spareRoad I o (slotShift I o k ω)).1.1 i + k • I.periods o)
    (hc' : ∀ t : ℝ, (spareRoad I o ω).1.2 (t + m') =
      (spareRoad I o (slotShift I o k ω)).1.2 t + k)
    (j : ℤ) (h0 : (cutPair I o (j + k) ω).1 = (cutPair I o j (slotShift I o k ω)).1 + m)
    (hB : transitionMeeting I o 0 (j + k) (baselineRoad I o ω) 0 (j + k + 1) ω =
      transitionMeeting I o 0 j (baselineRoad I o (slotShift I o k ω)) 0 (j + 1)
        (slotShift I o k ω) + (m, 0))
    (hS : transitionMeeting I o 0 (j + k) (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j + k + 63) ω =
      transitionMeeting I o 0 j (spareRoad I o (slotShift I o k ω)) (10 * Recipes.Primary.slope I)
        (j + 63) (slotShift I o k ω) + (m', 0)) :
    incomingRaw hPF hp hMoment hμ I o j (slotShift I o k ω) =
      incomingRaw hPF hp hMoment hμ I o (j + k) ω := by
  have hcut : spareCut I o (j + k + 64) ω = spareCut I o (j + 64) (slotShift I o k ω) + m' := by
    rw [show j + k + 64 = j + 64 + k by ring]
    exact spareCut_slotShift I o k ω m' hc' (j + 64)
  unfold incomingRaw
  rw [hB, hS, h0, hcut, chainEnds_slotShift hPF hp hMoment hμ I o k ω hg,
    chainInterior_slotShift hPF hp hMoment hμ I o k ω hg]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, transitionEnvironment,
    environment_trans_slotShift]
  rw [← rawOccurrenceCost_reindex' I.f.h _ m (k • I.periods o) hv,
    ← rawOccurrenceCost_reindex' I.f.h _ m' (k • I.periods o) hv']

include hg in
theorem outgoingRaw_slotShift (m m' : ℤ)
    (hv : ∀ i, (baselineRoad I o ω).1.1 (i + m) =
      (baselineRoad I o (slotShift I o k ω)).1.1 i + k • I.periods o)
    (hv' : ∀ i, (spareRoad I o ω).1.1 (i + m') =
      (spareRoad I o (slotShift I o k ω)).1.1 i + k • I.periods o)
    (hc' : ∀ t : ℝ, (spareRoad I o ω).1.2 (t + m') =
      (spareRoad I o (slotShift I o k ω)).1.2 t + k)
    (j : ℤ)
    (h1 : (cutPair I o (j + k + 1) ω).1 = (cutPair I o (j + 1) (slotShift I o k ω)).1 + m)
    (hS : transitionMeeting I o 1 (j + k) (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j + k - 62) ω =
      transitionMeeting I o 1 j (spareRoad I o (slotShift I o k ω)) (10 * Recipes.Primary.slope I)
        (j - 62) (slotShift I o k ω) + (m', 0))
    (hB : transitionMeeting I o 1 (j + k) (baselineRoad I o ω) 0 (j + k) ω =
      transitionMeeting I o 1 j (baselineRoad I o (slotShift I o k ω)) 0 j
        (slotShift I o k ω) + (m, 0)) :
    outgoingRaw hPF hp hMoment hμ I o j (slotShift I o k ω) =
      outgoingRaw hPF hp hMoment hμ I o (j + k) ω := by
  have hcut : spareCut I o (j + k - 63) ω = spareCut I o (j - 63) (slotShift I o k ω) + m' := by
    rw [show j + k - 63 = j - 63 + k by ring]
    exact spareCut_slotShift I o k ω m' hc' (j - 63)
  unfold outgoingRaw
  rw [hB, hS, h1, hcut, chainEnds_slotShift hPF hp hMoment hμ I o k ω hg,
    chainInterior_slotShift hPF hp hMoment hμ I o k ω hg]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add, transitionEnvironment,
    environment_trans_slotShift]
  rw [← rawOccurrenceCost_reindex' I.f.h _ m (k • I.periods o) hv,
    ← rawOccurrenceCost_reindex' I.f.h _ m' (k • I.periods o) hv']

include hg in
/-- **The transition costs under the slot shift.** The meeting hypotheses are the two halves of `TransitionHit` unfolded. -/
theorem transition_slotShift_eq
    (hb : RoadShiftRel (baselineRoad I o ω) (baselineRoad I o (slotShift I o k ω))
      (k • I.periods o) k)
    (hs : RoadShiftRel (spareRoad I o ω) (spareRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hsg : ∀ K : ℤ, spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
      spareGauge hPF hp hMoment hμ I o (K + k) ω)
    (side : Fin 2) (j : ℤ) (hcut : CutHit I o (j + k) ω ∧ CutHit I o (j + k + 1) ω)
    (hm1 : ∃ a b, P1.windowMeeting
      (((transitionStart side (j + k) + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side (j + k) + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side (j + k) + 1 - (j + k) : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        Closure.Improvement.wallHeight I (transitionKey I o side (j + k))
          (transitionStart side (j + k) + 1) ω - Recipes.Primary.heightRadius I)
      (((transitionStart side (j + k) + 1 - (j + k) : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        Closure.Improvement.wallHeight I (transitionKey I o side (j + k))
          (transitionStart side (j + k) + 1) ω + Recipes.Primary.heightRadius I)
      ((if side = 0 then baselineRoad I o ω else spareRoad I o ω),
        Links.wall I (transitionKey I o side (j + k)) (transitionStart side (j + k) + 1) ω) a b)
    (hm2 : ∃ a b, P1.windowMeeting
      (((transitionStart side (j + k) + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side (j + k) + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side (j + k) + 63 - (j + k) : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        Closure.Improvement.wallHeight I (transitionKey I o side (j + k))
          (transitionStart side (j + k) + 63) ω - Recipes.Primary.heightRadius I)
      (((transitionStart side (j + k) + 63 - (j + k) : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        Closure.Improvement.wallHeight I (transitionKey I o side (j + k))
          (transitionStart side (j + k) + 63) ω + Recipes.Primary.heightRadius I)
      ((if side = 0 then spareRoad I o ω else baselineRoad I o ω),
        Links.wall I (transitionKey I o side (j + k)) (transitionStart side (j + k) + 63) ω) a b) :
    transition hPF hp hMoment hμ I o side (j + k) ω =
      transition hPF hp hMoment hμ I o side j (slotShift I o k ω) := by
  obtain ⟨m, hv, hc⟩ := hb
  obtain ⟨m', hv', hc'⟩ := hs
  have hgp : ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k) ω K := by
    intro j K
    have := hg (primaryKey o) (orientation_primaryKey o) j K
    rw [primaryKey_fixed] at this
    exact this
  have c0 := cutPair_slotShift I o k ω m hv hc j hcut.1
  have c1 : cutPair I o (j + k + 1) ω = cutPair I o (j + 1) (slotShift I o k ω) + (m, 0) := by
    rw [show j + k + 1 = j + 1 + k by ring]
    have h2 : CutHit I o (j + 1 + k) ω := by
      rw [show j + 1 + k = j + k + 1 by ring]
      exact hcut.2
    exact cutPair_slotShift I o k ω m hv hc (j + 1) h2
  have c0f : (cutPair I o (j + k) ω).1 = (cutPair I o j (slotShift I o k ω)).1 + m := by
    rw [c0]; rfl
  have c1f : (cutPair I o (j + k + 1) ω).1 = (cutPair I o (j + 1) (slotShift I o k ω)).1 + m := by
    rw [c1]; rfl
  have c0s : (cutPair I o (j + k) ω).2 = (cutPair I o j (slotShift I o k ω)).2 := by
    simp only [c0, Prod.snd_add, add_zero]
  have c1s : (cutPair I o (j + k + 1) ω).2 = (cutPair I o (j + 1) (slotShift I o k ω)).2 := by
    simp only [c1, Prod.snd_add, add_zero]
  obtain rfl | rfl : side = 0 ∨ side = 1 := by fin_cases side <;> simp
  · have ts : transitionStart 0 (j + k) = j + k := ite_eq_left rfl
    rw [ts, ite_eq_left (rfl : (0 : Fin 2) = 0), ite_eq_left (rfl : (0 : Fin 2) = 0)] at hm1 hm2
    have hB := transitionMeeting_slotShift I o 0 k ω m hv hc 0 j (j + 1) (j + k + 1) (by ring) hm1
    have hS := transitionMeeting_slotShift I o 0 k ω m' hv' hc' (10 * Recipes.Primary.slope I) j
      (j + 63) (j + k + 63) (by ring) hm2
    have hsg' : spareGauge hPF hp hMoment hμ I o (j + 64) (slotShift I o k ω) =
        spareGauge hPF hp hMoment hμ I o (j + k + 64) ω := by
      rw [hsg, show j + 64 + k = j + k + 64 by ring]
    simp only [transition, ↓reduceIte]
    rw [incomingRaw_slotShift hPF hp hMoment hμ I o k ω hg m m' hv hv' hc' j c0f hB hS, hsg',
      cutGauge_slotShift hPF hp hMoment hμ I o k ω hgp j c0s]
  · have ts : transitionStart 1 (j + k) = j + k - 63 := ite_eq_right (by decide)
    rw [ts, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      show j + k - 63 + 1 = j + k - 62 by ring] at hm1
    rw [ts, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      show j + k - 63 + 63 = j + k by ring] at hm2
    have hS := transitionMeeting_slotShift I o 1 k ω m' hv' hc' (10 * Recipes.Primary.slope I) j
      (j - 62) (j + k - 62) (by ring) hm1
    have hB := transitionMeeting_slotShift I o 1 k ω m hv hc 0 j j (j + k) rfl hm2
    have hsg' : spareGauge hPF hp hMoment hμ I o (j - 63) (slotShift I o k ω) =
        spareGauge hPF hp hMoment hμ I o (j + k - 63) ω := by
      rw [hsg, show j - 63 + k = j + k - 63 by ring]
    have g1 : cutGauge hPF hp hMoment hμ I o (j + 1) (slotShift I o k ω) =
        cutGauge hPF hp hMoment hμ I o (j + k + 1) ω := by
      rw [show j + k + 1 = j + 1 + k by ring]
      exact cutGauge_slotShift hPF hp hMoment hμ I o k ω hgp (j + 1)
        (by rw [show j + 1 + k = j + k + 1 by ring]; exact c1s)
    simp only [transition, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rw [outgoingRaw_slotShift hPF hp hMoment hμ I o k ω hg m m' hv hv' hc' j c1f hS hB, hsg', g1]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
