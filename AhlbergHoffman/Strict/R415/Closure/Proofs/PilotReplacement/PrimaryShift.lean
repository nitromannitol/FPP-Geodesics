/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.InfimumShift
import Mathlib.Tactic

/-! # The primary minimum under the slot shift

A canonical window meeting of a reindexed, translated road with a translated wall is the reindexed
meeting, provided a meeting exists (`meetPair_reindex`; the default `(0, 0)` is not covariant).
The primary world has a fixed key, so its walls, centers, wall heights and environment move by
exactly one slot per period (`*_primary_slotShift`). With the baseline relation (`RoadShiftCov`) the cuts
move by the baseline's index shift (`cutPair_slotShift`), and every term of
`Z_i = min(B_i, X_i/β + E_i)` is covariant (`primaryMinimum_slotShift_eq`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Canonical meetings of reindexed roads -/

theorem windowMeeting_reindex {R R' W W' : ParametrizedWalk} (m : ℤ) (z : ℤ × ℤ) (c : ℤ)
    (hv : ∀ i, R.1.1 (i + m) = R'.1.1 i + z) (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c)
    (hw : ∀ i, W.1.1 i = W'.1.1 i + z) (hwc : W.1.2 = W'.1.2) (a b e f : ℝ) (i j : ℤ) :
    P1.windowMeeting (a + c) (b + c) e f (R, W) (i + m) j ↔
      P1.windowMeeting a b e f (R', W') i j := by
  have hci : R.1.2 ((i + m : ℤ) : ℝ) = R'.1.2 (i : ℝ) + c := by
    have := hc (i : ℝ)
    push_cast
    exact this
  simp only [P1.windowMeeting, hci, hv, hw, hwc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by linarith, by linarith, h3, h4, add_right_cancel h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by linarith, by linarith, h3, h4, by rw [h5]⟩

/-- **The canonical meeting of a reindexed road is reindexed** (when a meeting exists). -/
theorem meetPair_reindex {R R' W W' : ParametrizedWalk} (m : ℤ) (z : ℤ × ℤ) (c : ℤ)
    (hv : ∀ i, R.1.1 (i + m) = R'.1.1 i + z) (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c)
    (hw : ∀ i, W.1.1 i = W'.1.1 i + z) (hwc : W.1.2 = W'.1.2) (a b e f : ℝ)
    (hex : ∃ i j, P1.windowMeeting (a + c) (b + c) e f (R, W) i j) :
    Recipes.Primary.meetPair R W (a + c) (b + c) e f =
      Recipes.Primary.meetPair R' W' a b e f + (m, 0) := by
  have hiff := windowMeeting_reindex m z c hv hc hw hwc a b e f
  have hex' : ∃ i j, P1.windowMeeting a b e f (R', W') i j := by
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨i - m, j, (hiff (i - m) j).mp ?_⟩
    rwa [sub_add_cancel]
  unfold Recipes.Primary.meetPair
  simp only [hex, hex', ↓reduceDIte]
  set q := P1.canonicalWindowPair a b e f ⟨(R', W'), hex'⟩ with hq
  obtain ⟨hE, hfst, hsnd⟩ := P1.canonicalWindowPair_spec a b e f ⟨(R', W'), hex'⟩
  rw [P1.canonicalWindowPair_eq_iff]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  refine ⟨(hiff _ _).mpr hE, ?_, ?_⟩
  · intro k l hkl
    have := hfst (k - m) l ((hiff (k - m) l).mp (by rwa [sub_add_cancel]))
    change q.1 + m ≤ k
    linarith
  · intro l hl
    exact hsnd l ((hiff q.1 l).mp hl)

/-- `meetPair_reindex` for a wall translated back by `z`. -/
theorem meetPair_reindex_translate {R R' : ParametrizedWalk} (W : ParametrizedWalk) (m : ℤ)
    (z : ℤ × ℤ) (c : ℤ) (hv : ∀ i, R.1.1 (i + m) = R'.1.1 i + z)
    (hc : ∀ t : ℝ, R.1.2 (t + m) = R'.1.2 t + c) (a b e f : ℝ)
    (hex : ∃ i j, P1.windowMeeting (a + c) (b + c) e f (R, W) i j) :
    Recipes.Primary.meetPair R W (a + c) (b + c) e f =
      Recipes.Primary.meetPair R' (P1.translateRoad W (-z)) a b e f + (m, 0) :=
  meetPair_reindex (W' := P1.translateRoad W (-z)) m z c hv hc
    (fun _ => (neg_add_cancel_right _ _).symm) rfl a b e f hex

/-! ### The primary world under the slot shift -/

theorem primaryKey_fixed (I : Run P p S) (o : Fin 2) (k : ℤ) :
    transitionKeyShift.act (k • I.periods o) (primaryKey o) = primaryKey o :=
  keyShift_fixed _ (by decide) o 0 _

theorem orientation_primaryKey (o : Fin 2) : Gauges.orientation (primaryKey o) = o :=
  Gauges.orientation_worldKey _ _ _

theorem wallHeight_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (w : WorldKey)
    (hw : Gauges.orientation w = o) (j : ℤ) (ω : I.Ω) :
    Closure.Improvement.wallHeight I (transitionKeyShift.act (k • I.periods o) w) (j + k) ω =
      Closure.Improvement.wallHeight I w j (slotShift I o k ω) +
        ((k : ℝ) - (Gauges.originColumn I (transitionKeyShift.act (k • I.periods o) w) -
          Gauges.originColumn I w)) * (I.plan.g.s : ℝ) := by
  unfold Closure.Improvement.wallHeight
  rw [displacement_wall_slotShift I o k w hw j ω, R418.toPlane_add,
    coordinates_slotShift I o k w hw]

theorem wallHeight_primary_slotShift (I : Run P p S) (o : Fin 2) (k j : ℤ) (ω : I.Ω) :
    Closure.Improvement.wallHeight I (primaryKey o) (j + k) ω =
      Closure.Improvement.wallHeight I (primaryKey o) j (slotShift I o k ω) +
        (k : ℝ) * (I.plan.g.s : ℝ) := by
  have h := wallHeight_slotShift I o k (primaryKey o) (orientation_primaryKey o) j ω
  rw [primaryKey_fixed, sub_self, sub_zero] at h
  exact h

theorem center_primary_slotShift (I : Run P p S) (o : Fin 2) (k j : ℤ) (y : ℝ) (ω : I.Ω) :
    Links.center I (primaryKey o) j y (slotShift I o k ω) =
      Links.center I (primaryKey o) (j + k) (y + (k : ℝ) * (I.plan.g.s : ℝ)) ω := by
  have h := center_slotShift I o k (primaryKey o) (orientation_primaryKey o) j y ω
  rw [primaryKey_fixed, sub_self, sub_zero] at h
  exact h

theorem wall_primary_slotShift (I : Run P p S) (o : Fin 2) (k j : ℤ) (ω : I.Ω) :
    Links.wall I (primaryKey o) j (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (primaryKey o) (j + k) ω) (-(k • I.periods o)) := by
  have h := wall_slotShift_eq I o k (primaryKey o) (orientation_primaryKey o) j ω
  rw [primaryKey_fixed] at h
  exact h

theorem environment_primary_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    Gauges.environment I (primaryKey o) (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (Gauges.environment I (primaryKey o) ω) := by
  have h := environment_slotShift' I o k (primaryKey o) (orientation_primaryKey o) ω
  rw [primaryKey_fixed] at h
  exact h

theorem primaryEnvironment_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) :
    primaryEnvironment I o (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (primaryEnvironment I o ω) :=
  environment_primary_slotShift I o k ω

theorem primaryRow_add (I : Run P p S) (j k : ℤ) :
    Recipes.Primary.primaryRow I j + (k : ℝ) * (I.plan.g.s : ℝ) =
      Recipes.Primary.primaryRow I (j + k) := by
  simp only [Recipes.Primary.primaryRow, Recipes.Primary.slope]
  push_cast
  ring

/-- **The primary cuts move by the baseline's index shift.** -/
theorem cutPair_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (m : ℤ)
    (hv : ∀ i, (baselineRoad I o ω).1.1 (i + m) =
      (baselineRoad I o (slotShift I o k ω)).1.1 i + k • I.periods o)
    (hc : ∀ t : ℝ, (baselineRoad I o ω).1.2 (t + m) =
      (baselineRoad I o (slotShift I o k ω)).1.2 t + k)
    (j : ℤ) (hcut : CutHit I o (j + k) ω) :
    cutPair I o (j + k) ω = cutPair I o j (slotShift I o k ω) + (m, 0) := by
  have hh := wallHeight_primary_slotShift I o k j ω
  have e1 : ((j + k : ℤ) : ℝ) - Recipes.Primary.cutRadius I =
      ((j : ℝ) - Recipes.Primary.cutRadius I) + (k : ℝ) := by push_cast; ring
  have e2 : ((j + k : ℤ) : ℝ) + Recipes.Primary.cutRadius I =
      ((j : ℝ) + Recipes.Primary.cutRadius I) + (k : ℝ) := by push_cast; ring
  have e3 : ((j + k : ℤ) : ℝ) * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (primaryKey o) (j + k) ω - Recipes.Primary.heightRadius I =
      (j : ℝ) * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (primaryKey o) j (slotShift I o k ω) -
          Recipes.Primary.heightRadius I := by
    rw [hh]
    simp only [Recipes.Primary.slope]
    push_cast
    ring
  have e4 : ((j + k : ℤ) : ℝ) * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (primaryKey o) (j + k) ω + Recipes.Primary.heightRadius I =
      (j : ℝ) * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (primaryKey o) j (slotShift I o k ω) +
          Recipes.Primary.heightRadius I := by
    rw [hh]
    simp only [Recipes.Primary.slope]
    push_cast
    ring
  unfold CutHit at hcut
  unfold cutPair wallMeeting
  rw [e1, e2, e3, e4] at hcut ⊢
  rw [wall_primary_slotShift I o k j ω]
  exact meetPair_reindex_translate _ m (k • I.periods o) k hv hc _ _ _ _ hcut

/-! ### Corrected costs of translated roads -/

theorem correctedOccurrenceCost_translate (h : Plane →L[ℝ] ℝ) (env : Config)
    {V W : ParametrizedWalk} (z : ℤ × ℤ) (hv : ∀ i, V.1.1 i = W.1.1 i + z) (hc : V.1.2 = W.1.2)
    (g : ℤ → ℝ) (u v : ℝ) :
    correctedOccurrenceCost h env V g u v = correctedOccurrenceCost h (Shape.shift z env) W g u v := by
  simp only [correctedOccurrenceCost, rawOccurrenceCost_translate h env z hv,
    interpolatedGauge_translate h env z hv hc]

theorem interpolatedGauge_translateRoad (h : Plane →L[ℝ] ℝ) (env : Config) (V : ParametrizedWalk)
    (z : ℤ × ℤ) (g : ℤ → ℝ) (u : ℝ) :
    P2.interpolatedGauge h (Shape.shift z env) (P1.translateRoad V (-z)) g u =
      P2.interpolatedGauge h env V g u := by
  refine (interpolatedGauge_translate h env z (V := V) (W := P1.translateRoad V (-z)) ?_ rfl g u).symm
  intro i
  exact (neg_add_cancel_right _ _).symm

theorem correctedOccurrenceCost_translateRoad (h : Plane →L[ℝ] ℝ) (env : Config)
    (V : ParametrizedWalk) (z : ℤ × ℤ) (g : ℤ → ℝ) (u v : ℝ) :
    correctedOccurrenceCost h (Shape.shift z env) (P1.translateRoad V (-z)) g u v =
      correctedOccurrenceCost h env V g u v := by
  refine (correctedOccurrenceCost_translate h env z (V := V) (W := P1.translateRoad V (-z)) ?_ rfl
    g u v).symm
  intro i
  exact (neg_add_cancel_right _ _).symm

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem baselineCost_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (m : ℤ)
    (hv : ∀ i, (baselineRoad I o ω).1.1 (i + m) =
      (baselineRoad I o (slotShift I o k ω)).1.1 i + k • I.periods o)
    (j : ℤ) (h0 : (cutPair I o (j + k) ω).1 = (cutPair I o j (slotShift I o k ω)).1 + m)
    (h1 : (cutPair I o (j + k + 1) ω).1 = (cutPair I o (j + 1) (slotShift I o k ω)).1 + m) :
    baselineCost I o j (slotShift I o k ω) = baselineCost I o (j + k) ω := by
  unfold baselineCost
  rw [primaryEnvironment_slotShift,
    ← rawOccurrenceCost_reindex' I.f.h (primaryEnvironment I o ω) m (k • I.periods o) hv, h0, h1,
    Int.cast_add, Int.cast_add]

theorem cutGauge_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hg : ∀ j K : ℤ, phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j (slotShift I o k ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k) ω K)
    (j : ℤ) (h2 : (cutPair I o (j + k) ω).2 = (cutPair I o j (slotShift I o k ω)).2) :
    cutGauge hPF hp hMoment hμ I o j (slotShift I o k ω) =
      cutGauge hPF hp hMoment hμ I o (j + k) ω := by
  unfold cutGauge phasedInterpolatedGauge
  rw [show phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j (slotShift I o k ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k) ω from funext (hg j),
    environment_primary_slotShift, wall_primary_slotShift I o k j ω, h2,
    interpolatedGauge_translateRoad]

theorem residualArms_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hg : ∀ j K : ℤ, phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j (slotShift I o k ω) K =
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k) ω K)
    (j : ℤ) (h2 : (cutPair I o (j + k) ω).2 = (cutPair I o j (slotShift I o k ω)).2)
    (h2' : (cutPair I o (j + k + 1) ω).2 = (cutPair I o (j + 1) (slotShift I o k ω)).2) :
    residualArms hPF hp hMoment hμ I o j (slotShift I o k ω) =
      residualArms hPF hp hMoment hμ I o (j + k) ω := by
  have e1 : j + 1 + k = j + k + 1 := by ring
  have g0 : phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j (slotShift I o k ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k) ω := funext (hg j)
  have g1 : phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + 1) (slotShift I o k ω) =
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k + 1) ω := by
    rw [← e1]; exact funext (hg (j + 1))
  have w1 : Links.wall I (primaryKey o) (j + 1) (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (primaryKey o) (j + k + 1) ω) (-(k • I.periods o)) := by
    rw [← e1]; exact wall_primary_slotShift I o k (j + 1) ω
  have c1 : ∀ y, Links.center I (primaryKey o) (j + 1) y (slotShift I o k ω) =
      Links.center I (primaryKey o) (j + k + 1) (y + (k : ℝ) * (I.plan.g.s : ℝ)) ω := by
    intro y; rw [← e1]; exact center_primary_slotShift I o k (j + 1) y ω
  unfold residualArms primaryCenter primaryWall primaryEnvironment
  rw [g0, g1, environment_primary_slotShift, wall_primary_slotShift I o k j ω, w1,
    center_primary_slotShift I o k j _ ω, c1, h2, h2', primaryRow_add,
    correctedOccurrenceCost_translateRoad, correctedOccurrenceCost_translateRoad]

theorem phasedX_slotShift (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K)
    (j : ℤ) :
    phasedX hPF hp hMoment hμ I (Links.primaryLink I o) j (slotShift I o k ω) =
      phasedX hPF hp hMoment hμ I (Links.primaryLink I o) (j + k) ω := by
  unfold phasedX
  rw [Recipes.Integrator.templateOrientation_primaryLink I hI.two_links o]
  have h := phasedInfimum_slotShift_eq hPF hp hMoment hμ I o k ω hg (primaryKey o)
    (orientation_primaryKey o) j (((j : ℝ) + 1 / 2) * (I.plan.g.s : ℝ))
  rw [primaryKey_fixed, sub_self, sub_zero] at h
  have hr : ((j : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) + (k : ℝ) * (I.plan.g.s : ℝ) =
      (((j + k : ℤ) : ℝ) + 1 / 2) * (I.plan.g.s : ℝ) := by push_cast; ring
  rw [hr] at h
  change (phasedInfimum hPF hp hMoment hμ I (primaryKey o) j
      (((j : ℝ) + 1 / 2) * (I.plan.g.s : ℝ)) (slotShift I o k ω)).toReal =
    (phasedInfimum hPF hp hMoment hμ I (primaryKey o) (j + k)
      ((((j + k : ℤ) : ℝ) + 1 / 2) * (I.plan.g.s : ℝ)) ω).toReal
  rw [h]

/-- **The primary minimum under the slot shift.** -/
theorem primaryMinimum_slotShift_eq (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) (ω : I.Ω)
    (hb : RoadShiftRel (baselineRoad I o ω) (baselineRoad I o (slotShift I o k ω))
      (k • I.periods o) k)
    (hg : ∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (transitionKeyShift.act (k • I.periods o) w) (j + k)
          ω K)
    (j : ℤ) (hcut : CutHit I o (j + k) ω ∧ CutHit I o (j + k + 1) ω) :
    primaryMinimum hPF hp hMoment hμ I o (j + k) ω =
      primaryMinimum hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  obtain ⟨m, hv, hc⟩ := hb
  have e1 : j + 1 + k = j + k + 1 := by ring
  have hgp : ∀ j K : ℤ,
      phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) j (slotShift I o k ω) K =
        phasedMarkedGauge hPF hp hMoment hμ I (primaryKey o) (j + k) ω K := by
    intro j K
    have := hg (primaryKey o) (orientation_primaryKey o) j K
    rw [primaryKey_fixed] at this
    exact this
  have c0 := cutPair_slotShift I o k ω m hv hc j hcut.1
  have c1 : cutPair I o (j + k + 1) ω = cutPair I o (j + 1) (slotShift I o k ω) + (m, 0) := by
    rw [← e1]
    exact cutPair_slotShift I o k ω m hv hc (j + 1) (by rw [e1]; exact hcut.2)
  have c0f : (cutPair I o (j + k) ω).1 = (cutPair I o j (slotShift I o k ω)).1 + m := by
    rw [c0]; rfl
  have c1f : (cutPair I o (j + k + 1) ω).1 = (cutPair I o (j + 1) (slotShift I o k ω)).1 + m := by
    rw [c1]; rfl
  have c0s : (cutPair I o (j + k) ω).2 = (cutPair I o j (slotShift I o k ω)).2 := by
    simp only [c0, Prod.snd_add, add_zero]
  have c1s : (cutPair I o (j + k + 1) ω).2 = (cutPair I o (j + 1) (slotShift I o k ω)).2 := by
    simp only [c1, Prod.snd_add, add_zero]
  have g1 : cutGauge hPF hp hMoment hμ I o (j + 1) (slotShift I o k ω) =
      cutGauge hPF hp hMoment hμ I o (j + k + 1) ω := by
    rw [← e1]
    exact cutGauge_slotShift hPF hp hMoment hμ I o k ω hgp (j + 1) (by rw [e1]; exact c1s)
  simp only [primaryMinimum, baseline, error]
  rw [baselineCost_slotShift I o k ω m hv j c0f c1f,
    cutGauge_slotShift hPF hp hMoment hμ I o k ω hgp j c0s, g1,
    residualArms_slotShift hPF hp hMoment hμ I o k ω hgp j c0s c1s,
    phasedX_slotShift hPF hp hMoment hμ I hI o k ω hg j]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
