/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.OutputShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.SelectedShift
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Covariance
import Mathlib.Tactic

/-! # Joint covariance of the aligned output record under the slot shift

* `outputCarrier_covariance`: for two output records whose clocks are the block clocks of the
  horizontal coordinate, shifted flags and pieces give one occurrence shift `l` for the block anchors,
  the vertices and the clock (`Recipes.Output.covariance_of_blockClocks` with the explicit shift of
  `WalkChain.withClock_covariance`).
* `cutGauge_slotShift`: the cut gauge of slot `j + k` is the cut gauge of slot `j` at the shifted
  point, from the covariance of the marked gauges (`Closure.Improvement.ae_phasedGauge_slotShift`),
  of the baseline (with re-indexed canonical meetings `meetPair_snd_rebase`), and the deterministic
  shifts of the primary walls, environment and wall heights (`WallShift.lean`).
* The charge is covariant by `slotCharge_translate` and `Closure.Improvement.slot_covariant`; the
  partition by `replacementPartition_translate_block` and the shifted flags and tests.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes Recipes.Output Deterministic.Replacement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### One occurrence shift for anchors, vertices and clock -/

/-- **Covariance of two block-clocked output records from shifted flags and pieces**, with one explicit
occurrence shift for the block anchors and the improved road. -/
theorem outputCarrier_covariance (I : Run P p S) (o : Fin 2) {R : ℕ} {hR : 64 ≤ R}
    {F Um Up F' Um' Up' : ℤ → Prop} (D : OutputCarrier R hR F Um Up)
    (D' : OutputCarrier R hR F' Um' Up') {i : ℤ} {z : ℤ × ℤ} {m : ℤ}
    (hF : ∀ j, F' j ↔ F (j + i)) (hS : PiecesShift D.pieces D'.pieces i z m)
    (hclock : ∀ k, D.clock k = blockClock (horizontal I o D.chain) (D.chain.starts k)
      (D.chain.starts (k + 1)) ((outputPartition R F Um Up).boundary k : ℝ)
      ((outputPartition R F Um Up).boundary (k + 1) : ℝ))
    (hclock' : ∀ k, D'.clock k = blockClock (horizontal I o D'.chain) (D'.chain.starts k)
      (D'.chain.starts (k + 1)) ((outputPartition R F' Um' Up').boundary k : ℝ)
      ((outputPartition R F' Um' Up').boundary (k + 1) : ℝ))
    (hz : (Primary.geometry I o).frame ((1 / (I.n : ℝ)) • toPlane z) 0 = i) :
    ∃ l : ℤ, (∀ j, D.anchor (j + (outputPartition R F Um Up).index i) = D'.anchor j + l) ∧
      (∀ j, D.walk.1.1 (j + l) = D'.walk.1.1 j + z) ∧
      ∀ u : ℝ, D.walk.1.2 (u + l) = D'.walk.1.2 u + i := by
  have hpath := outputChain_walkShift (L := clusterLength R) D.pieces D'.pieces hS hF
    (clusterGap_ge R) one_le_transitionLength (transitionLength_lt_clusterMargin hR)
    (clusterMargin_pos R).le (clusterLength_nonneg R) D.injective D'.injective
  set kb := (outputPartition R F Um Up).index i with hkb
  have hl : ∀ j, D.chain.lengths (j + kb) = D'.chain.lengths j := fun j => PNat.eq (hpath j).1
  have hp : ∀ j mm, (D.chain.path (j + kb)).getVert mm = (D'.chain.path j).getVert mm + z :=
    fun j mm => (hpath j).2 mm
  have hP : ∀ j, (outputPartition R F Um Up).boundary (j + kb) =
      (outputPartition R F' Um' Up').boundary j + i :=
    fun j => replacementPartition_boundary_shift hF hS.Um_iff hS.Up_iff _ _ _ j
  have hvert (q : ℤ) : D.chain.vertex (q + Roads.blockStart D.chain.lengths kb) =
      D'.chain.vertex q + z :=
    D.chain.vertex_rebase D'.chain kb z hl hp q
  have hxx (v : ℝ) : horizontal I o D.chain (v + Roads.blockStart D.chain.lengths kb) =
      horizontal I o D'.chain v + i := by
    change Roads.interpolateSequence (fun j => (Primary.geometry I o).frame
        ((1 / (I.n : ℝ)) • toPlane (D.chain.vertex j)) 0) (v + Roads.blockStart D.chain.lengths kb) =
      Roads.interpolateSequence (fun j => (Primary.geometry I o).frame
        ((1 / (I.n : ℝ)) • toPlane (D'.chain.vertex j)) 0) v + i
    refine Roads.interpolateSequence_reindex _ _ _ _ (fun q => ?_) v
    rw [hvert, R418.toPlane_add, smul_add, map_add, Pi.add_apply, hz]
  have hstarts (j : ℤ) : D.chain.starts (j + kb) =
      D'.chain.starts j + Roads.blockStart D.chain.lengths kb := by
    change (Roads.blockStart D.chain.lengths (j + kb) : ℝ) =
      (Roads.blockStart D'.chain.lengths j : ℝ) + _
    exact_mod_cast Roads.blockStart_reindex kb hl j
  have hc (u : ℝ) : D.physicalClock (u + Roads.blockStart D.chain.lengths kb) =
      D'.physicalClock u + i := by
    refine chainClock_shift D.chain D'.chain (outputPartition R F Um Up)
      (outputPartition R F' Um' Up') D.clock D'.clock D.clock_start D.clock_end D'.clock_start
      D'.clock_end kb i hl (fun j v _ => ?_) u
    rw [hclock, hclock', show j + kb + 1 = (j + 1) + kb by ring, hstarts, hstarts, hP, hP]
    push_cast
    exact blockClock_shift _ _ _ _ hxx _ _ _ _ v
  set nA := D.chain.origin D.physicalClock D.physicalClock_monotone D.physicalClock_proper.1
    D.physicalClock_proper.2 with hnA
  set nS := D'.chain.origin D'.physicalClock D'.physicalClock_monotone
    D'.physicalClock_proper.1 D'.physicalClock_proper.2 with hnS
  refine ⟨Roads.blockStart D.chain.lengths kb + nS - nA, fun j => ?_, fun j => ?_, fun u => ?_⟩
  · change (Roads.blockStart D.chain.lengths (j + kb) : ℝ) - nA =
      (Roads.blockStart D'.chain.lengths j : ℝ) - nS +
        ((Roads.blockStart D.chain.lengths kb + nS - nA : ℤ) : ℝ)
    rw [Roads.blockStart_reindex kb hl j]
    push_cast
    ring
  · change D.chain.vertex (j + (Roads.blockStart D.chain.lengths kb + nS - nA) + nA) =
      D'.chain.vertex (j + nS) + z
    rw [show j + (Roads.blockStart D.chain.lengths kb + nS - nA) + nA =
      (j + nS) + Roads.blockStart D.chain.lengths kb by omega]
    exact hvert _
  · change D.physicalClock (u + ((Roads.blockStart D.chain.lengths kb + nS - nA : ℤ) : ℝ) +
        (nA : ℝ)) = D'.physicalClock (u + nS) + i
    have he : u + ((Roads.blockStart D.chain.lengths kb + nS - nA : ℤ) : ℝ) + (nA : ℝ) =
        (u + nS) + Roads.blockStart D.chain.lengths kb := by
      push_cast
      ring
    rw [he, hc]

/-! ### Canonical meetings of a re-indexed road with a translated wall -/

/-- The wall occurrence of the canonical meeting is unchanged when the road is re-indexed by `m`
and translated with its clock raised by `e`, and the wall is translated with the same clock. -/
theorem meetPair_snd_rebase (R W R' W' : ParametrizedWalk) (m : ℤ) (z : ℤ × ℤ) (e : ℝ)
    (hvR : ∀ i : ℤ, R.1.1 (i + m) = R'.1.1 i + z) (hcR : ∀ u : ℝ, R.1.2 (u + m) = R'.1.2 u + e)
    (hvW : ∀ i : ℤ, W.1.1 i = W'.1.1 i + z) (hcW : ∀ u : ℝ, W.1.2 u = W'.1.2 u)
    (a b c d : ℝ) :
    (Primary.meetPair R W (a + e) (b + e) c d).2 = (Primary.meetPair R' W' a b c d).2 := by
  have hiff : ∀ i j : ℤ, P1.windowMeeting (a + e) (b + e) c d (R, W) (i + m) (j + 0) ↔
      P1.windowMeeting a b c d (R', W') i j := by
    intro i j
    simp only [P1.windowMeeting, add_zero, Int.cast_add, hvR, hvW, hcR, hcW,
      add_le_add_iff_right, add_left_inj]
  have hex : (∃ i j, P1.windowMeeting (a + e) (b + e) c d (R, W) i j) ↔
      ∃ i j, P1.windowMeeting a b c d (R', W') i j := by
    constructor
    · rintro ⟨i, j, h⟩
      refine ⟨i - m, j, (hiff (i - m) j).mp ?_⟩
      simpa only [sub_add_cancel, add_zero] using h
    · rintro ⟨i, j, h⟩
      exact ⟨i + m, j + 0, (hiff i j).mpr h⟩
  unfold Primary.meetPair
  by_cases h : ∃ i j, P1.windowMeeting a b c d (R', W') i j
  · rw [dite_eq_left (hex.mpr h), dite_eq_left h]
    have hs := (P1.canonicalWindowPair_spec a b c d ⟨(R', W'), h⟩).translate m 0 hiff
    have heq := (P1.canonicalWindowPair_eq_iff (a + e) (b + e) c d ⟨(R, W), hex.mpr h⟩
      ((P1.canonicalWindowPair a b c d ⟨(R', W'), h⟩).1 + m,
        (P1.canonicalWindowPair a b c d ⟨(R', W'), h⟩).2 + 0)).mpr hs
    rw [heq, add_zero]
  · rw [dite_eq_right (mt hex.mp h), dite_eq_right h]

/-- The interpolated gauge of a translated walk in the translated environment. -/
theorem interpolatedGauge_shift (h : Plane →L[ℝ] ℝ) (c : Config) (W : ParametrizedWalk)
    (z : ℤ × ℤ) (g : ℤ → ℝ) (u : ℝ) :
    P2.interpolatedGauge h (Shape.shift z c) (P1.translateRoad W (-z)) g u =
      P2.interpolatedGauge h c W g u := by
  unfold P2.interpolatedGauge P2.gaugeInPeriod P2.correctedPeriod
  simp only [rawOccurrenceCost_shift, P1.cutParameter_translate, P1.translateRoad_clock]

/-! ### The primary world under the slot shift -/

section Primary

variable (I : Run P p S) (o : Fin 2) (k : ℤ)

theorem keyShift_primaryKey :
    keyShift I o k (Closure.Improvement.primaryKey o) = Closure.Improvement.primaryKey o :=
  transitionKeyShift_global WorldKind.primary (by decide) o 0 _

theorem orientation_primaryKey :
    Gauges.orientation (Closure.Improvement.primaryKey o) = o :=
  Gauges.orientation_worldKey _ _ _

theorem primaryWall_slotShift (j : ℤ) (ω : I.Ω) :
    Links.wall I (Closure.Improvement.primaryKey o) j (slotShift I o k ω) =
      P1.translateRoad (Links.wall I (Closure.Improvement.primaryKey o) (j + k) ω)
        (-(k • I.periods o)) := by
  have hkey := keyShift_primaryKey I o k
  have ho := orientation_primaryKey o
  have h := wall_slotShift I o k k ho (by rw [hkey]; exact ho)
    (by rw [hkey, sub_self, zero_smul, add_zero]) (by rw [hkey]) j ω
  rw [hkey] at h
  exact h

theorem primaryEnvironment_slotShift (ω : I.Ω) :
    Gauges.environment I (Closure.Improvement.primaryKey o) (slotShift I o k ω) =
      Shape.shift (k • I.periods o) (Gauges.environment I (Closure.Improvement.primaryKey o) ω) := by
  have hkey := keyShift_primaryKey I o k
  have ho := orientation_primaryKey o
  have h := environment_gauges_slotShift I o k k ho (by rw [hkey]; exact ho)
    (by rw [hkey, sub_self, zero_smul, add_zero]) (by rw [hkey]) ω
  rw [hkey] at h
  exact h

theorem primaryWallHeight_slotShift (j : ℤ) (ω : I.Ω) :
    Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) j (slotShift I o k ω) =
      Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) (j + k) ω -
        Primary.slope I * k := by
  have hkey := keyShift_primaryKey I o k
  have ho := orientation_primaryKey o
  have hd := displacement_wallCopy_slotShift I o k ho (by rw [hkey]; exact ho) j ω
  rw [hkey] at hd
  have hc := coordinates_shift I o k k ho ho (by rw [sub_self, zero_smul, add_zero])
    (toPlane (Gauges.displacement I (Gauges.wallCopy I (Closure.Improvement.primaryKey o) j)
      (slotShift I o k ω)))
  unfold Closure.Improvement.wallHeight
  rw [hd, R418.toPlane_add, hc]
  simp only [Prod.snd_add]
  unfold Primary.slope
  ring

/-- The wall occurrence of the primary cut of slot `j + k` is that of slot `j` at the shifted
point, when the baseline at the shifted point is the re-indexed translate. -/
theorem cutPair_snd_slotShift (ω : I.Ω) (mB : ℤ)
    (hvB : ∀ q : ℤ, (Closure.Improvement.baselineRoad I o ω).1.1 (q + mB) =
      (Closure.Improvement.baselineRoad I o (slotShift I o k ω)).1.1 q + k • I.periods o)
    (hcB : ∀ t : ℝ, (Closure.Improvement.baselineRoad I o ω).1.2 (t + mB) =
      (Closure.Improvement.baselineRoad I o (slotShift I o k ω)).1.2 t + k)
    (j : ℤ) :
    (Closure.Improvement.cutPair I o (j + k) ω).2 =
      (Closure.Improvement.cutPair I o j (slotShift I o k ω)).2 := by
  unfold Closure.Improvement.cutPair Closure.Improvement.wallMeeting
  rw [primaryWall_slotShift I o k j ω, primaryWallHeight_slotShift I o k j ω]
  have e1 : ((j + k : ℤ) : ℝ) - Primary.cutRadius I = ((j : ℝ) - Primary.cutRadius I) + k := by
    push_cast
    ring
  have e2 : ((j + k : ℤ) : ℝ) + Primary.cutRadius I = ((j : ℝ) + Primary.cutRadius I) + k := by
    push_cast
    ring
  have e3 : ((j + k : ℤ) : ℝ) * Primary.slope I -
      Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) (j + k) ω -
        Primary.heightRadius I =
      (j : ℝ) * Primary.slope I -
        (Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) (j + k) ω -
          Primary.slope I * k) - Primary.heightRadius I := by
    push_cast
    ring
  have e4 : ((j + k : ℤ) : ℝ) * Primary.slope I -
      Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) (j + k) ω +
        Primary.heightRadius I =
      (j : ℝ) * Primary.slope I -
        (Closure.Improvement.wallHeight I (Closure.Improvement.primaryKey o) (j + k) ω -
          Primary.slope I * k) + Primary.heightRadius I := by
    push_cast
    ring
  rw [e1, e2, e3, e4]
  exact meetPair_snd_rebase (Closure.Improvement.baselineRoad I o ω)
    (Links.wall I (Closure.Improvement.primaryKey o) (j + k) ω)
    (Closure.Improvement.baselineRoad I o (slotShift I o k ω))
    (P1.translateRoad (Links.wall I (Closure.Improvement.primaryKey o) (j + k) ω)
      (-(k • I.periods o))) mB (k • I.periods o) k hvB hcB
    (fun q => (neg_add_cancel_right _ _).symm) (fun u => rfl) _ _ _ _

end Primary

/-! ### Cut gauges, charges and the assembly -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The cut gauges are covariant** given the baseline and marked-gauge covariance. -/
theorem cutGauge_slotShift (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (mB : ℤ)
    (hvB : ∀ q : ℤ, (Closure.Improvement.baselineRoad I o ω).1.1 (q + mB) =
      (Closure.Improvement.baselineRoad I o (slotShift I o k ω)).1.1 q + k • I.periods o)
    (hcB : ∀ t : ℝ, (Closure.Improvement.baselineRoad I o ω).1.2 (t + mB) =
      (Closure.Improvement.baselineRoad I o (slotShift I o k ω)).1.2 t + k)
    (hg : ∀ j K : ℤ, Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
        (Closure.Improvement.primaryKey o) j (slotShift I o k ω) K =
      Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
        (Closure.Improvement.primaryKey o) (j + k) ω K) (j : ℤ) :
    Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + k) ω =
      Closure.Improvement.cutGauge hPF hp hMoment hμ I o j (slotShift I o k ω) := by
  unfold Closure.Improvement.cutGauge Closure.Improvement.phasedInterpolatedGauge
  rw [cutPair_snd_slotShift I o k ω mB hvB hcB j, primaryWall_slotShift I o k j ω,
    primaryEnvironment_slotShift I o k ω,
    show Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
        (Closure.Improvement.primaryKey o) j (slotShift I o k ω) =
      Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
        (Closure.Improvement.primaryKey o) (j + k) ω from funext (hg j),
    interpolatedGauge_shift]

theorem toPlane_zsmul_period (I : Run P p S) (o : Fin 2) (k : ℤ) :
    toPlane (k • I.periods o) = (I.n : ℝ) • ((k : ℝ) • outputDirection I.plan.g o) := by
  have hd : (if o = 0 then Roads.directionA I.plan.g else Roads.directionB I.plan.g) =
      outputDirection I.plan.g o := by
    fin_cases o <;> rfl
  rw [R418.toPlane_zsmul, toPlane_period, hd, smul_comm]

/-- The exact statement of `Closure.Improvement.slot_covariant`. -/
abbrev I22Statement : Prop :=
  ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I → ∀ (o : Fin 2) (k : ℤ),
    ∀ᵐ ω ∂I.Q F, ∀ j,
      Closure.Improvement.primaryMinimum hPF hp hMoment hμ I o (j + k) ω =
          Closure.Improvement.primaryMinimum hPF hp hMoment hμ I o j (slotShift I o k ω) ∧
        Closure.Improvement.transition hPF hp hMoment hμ I o 0 (j + k) ω =
          Closure.Improvement.transition hPF hp hMoment hμ I o 0 j (slotShift I o k ω) ∧
        Closure.Improvement.transition hPF hp hMoment hμ I o 1 (j + k) ω =
          Closure.Improvement.transition hPF hp hMoment hμ I o 1 j (slotShift I o k ω) ∧
        Closure.Improvement.spare hPF hp hMoment hμ I o (j + k) ω =
          Closure.Improvement.spare hPF hp hMoment hμ I o j (slotShift I o k ω)

/-- The exact statement of `Closure.Improvement.ae_phasedGauge_slotShift`. -/
abbrev I22cStatement : Prop :=
  ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I → ∀ (o : Fin 2) (k : ℤ),
    ∀ᵐ ω ∂I.Q F,
      (∀ w : WorldKey, Gauges.orientation w = o → ∀ j K : ℤ,
        Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I w j (slotShift I o k ω) K =
          Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
            (transitionKeyShift.act (k • I.periods o) w) (j + k) ω K) ∧
        ∀ K : ℤ, Closure.Improvement.spareGauge hPF hp hMoment hμ I o K (slotShift I o k ω) =
          Closure.Improvement.spareGauge hPF hp hMoment hμ I o (K + k) ω

/-- **Joint covariance under the slot shift.** The aligned output record's partition, block anchors,
output walk and clock, cut gauges and charges are almost surely jointly covariant under the slot
shift. -/
theorem carrier_covariant_of (hU12 : U12Statement hPF hp hMoment hμ)
    (hI22 : I22Statement hPF hp hMoment hμ)
    (hI22b : ∀ (S : Schedule μ) (I : Run P p S) (o : Fin 2) (k : ℤ),
      ∀ᵐ ω ∂I.Q F,
        Closure.Improvement.RoadShift (Closure.Improvement.baselineRoad I o ω)
            (Closure.Improvement.baselineRoad I o (slotShift I o k ω)) (k • I.periods o) k ∧
          Closure.Improvement.RoadShift (Closure.Improvement.spareRoad I o ω)
            (Closure.Improvement.spareRoad I o (slotShift I o k ω)) (k • I.periods o) k)
    (hI22c : I22cStatement hPF hp hMoment hμ) (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (R : ℕ) (hR : 64 ≤ R) (M : ℝ) (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F, ∃ l : ℤ, ∃ z : ℤ × ℤ,
      World.weights (slotShift I o k ω) = Shape.shift z (World.weights ω) ∧
      (∀ j, (Closure.Output.carrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).partition.block
          j =
        (((Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).partition.block (j + k)).1 - k,
          ((Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).partition.block (j + k)).2 -
            k)) ∧
      (∀ j, (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).anchor
          (j + (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).partition.index k) =
        (Closure.Output.carrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).anchor j + l) ∧
      (∀ j, (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.1 (j + l) =
        (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).1.1 j +
          z) ∧
      (∀ u : ℝ, (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o ω).1.2 (u + l) =
        (Closure.Output.alignedOutput hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).1.2 u +
          (k : ℝ)) ∧
      (∀ j, Closure.Improvement.cutGauge hPF hp hMoment hμ I o (j + k) ω =
        Closure.Improvement.cutGauge hPF hp hMoment hμ I o j (slotShift I o k ω)) ∧
      (∀ j, Closure.Output.alignedCharge hPF hp hMoment hμ R I M o (j + k) ω =
        Closure.Output.alignedCharge hPF hp hMoment hμ R I M o j (slotShift I o k ω)) := by
  have hzk := toPlane_zsmul_period I o k
  filter_upwards [hU12 S I hI M o, hI22 S I hI o k, hI22b S I o k, hI22c S I hI o k] with
    ω h12 h22 h22b h22c
  obtain ⟨hF, m, hS⟩ := h12 k (k • I.periods o) hzk
  obtain ⟨l, hanchor, hv, hc⟩ := outputCarrier_covariance I o
    (Closure.Output.carrier hPF hp hMoment hμ R hR I M o ω).carrier
    (Closure.Output.carrier hPF hp hMoment hμ R hR I M o (slotShift I o k ω)).carrier
    hF hS (fun _ => rfl) (fun _ => rfl) (frame_period_coordinate I o k _ hzk)
  obtain ⟨⟨mB, hvB, hcB⟩, -⟩ := h22b
  have hg : ∀ j K : ℤ, Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
      (Closure.Improvement.primaryKey o) j (slotShift I o k ω) K =
      Closure.Improvement.phasedMarkedGauge hPF hp hMoment hμ I
        (Closure.Improvement.primaryKey o) (j + k) ω K := by
    intro j K
    have h := h22c.1 (Closure.Improvement.primaryKey o) (orientation_primaryKey o) j K
    rwa [show transitionKeyShift.act (k • I.periods o) (Closure.Improvement.primaryKey o) =
      Closure.Improvement.primaryKey o from keyShift_primaryKey I o k] at h
  refine ⟨l, k • I.periods o, weights_slotShift I o k ω, fun j => ?_, hanchor, hv, hc,
    cutGauge_slotShift hPF hp hMoment hμ I o k ω mB hvB hcB hg, fun j => ?_⟩
  · have hFe : carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o
        (slotShift I o k ω) =
        fun j => carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o ω (j + k) :=
      funext fun j => propext (hF j)
    have hUm : Closure.Output.incomingTest hPF hp hMoment hμ I o (slotShift I o k ω) =
        fun j => Closure.Output.incomingTest hPF hp hMoment hμ I o ω (j + k) :=
      funext fun j => propext (hS.Um_iff j)
    have hUp : Closure.Output.outgoingTest hPF hp hMoment hμ I o (slotShift I o k ω) =
        fun j => Closure.Output.outgoingTest hPF hp hMoment hμ I o ω (j + k) :=
      funext fun j => propext (hS.Up_iff j)
    change (outputPartition R
      (carrierFlag I (Closure.Output.alignedZ hPF hp hMoment hμ I) M o (slotShift I o k ω))
      (Closure.Output.incomingTest hPF hp hMoment hμ I o (slotShift I o k ω))
      (Closure.Output.outgoingTest hPF hp hMoment hμ I o (slotShift I o k ω))).block j = _
    rw [hFe, hUm, hUp]
    exact replacementPartition_translate_block _ _ _ _ _ _ k _ _ _ j
  · have h := slotCharge_translate
      (fun j => Closure.Output.alignedZ hPF hp hMoment hμ I o j ω)
      (fun j => Closure.Improvement.transition hPF hp hMoment hμ I o 0 j ω)
      (fun j => Closure.Improvement.transition hPF hp hMoment hμ I o 1 j ω)
      (fun j => Closure.Improvement.spare hPF hp hMoment hμ I o j ω) I.plan.Kδ M R j k
    simp only [Closure.Output.alignedCharge, charge]
    rw [← h]
    congr 1
    · funext j'
      exact (h22 j').1
    · funext j'
      exact (h22 j').2.1
    · funext j'
      exact (h22 j').2.2.1
    · funext j'
      exact (h22 j').2.2.2

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
