/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Output.Carrier
public import AhlbergHoffman.Strict.R415.Recipes.Output.CrossingExistence
public import AhlbergHoffman.Strict.R415.Recipes.Output.Foreign
public import AhlbergHoffman.Strict.R415.Recipes.Output.ClockMeasurability
import Mathlib.Tactic

/-! # H7 and H8 for the output on the world roads

`outputOnWorld` (`Carrier.lean`) is the output built from the actual world roads. This file
proves facts about it that the world-level road properties (H7) and the block accounting (H8)
use:
* `outputDirection_period_lattice`: the nominal period of each output is a lattice vector
  (from the input roads);
* `measurable_roadRecord_of_agree`: the record of a measurable world road on a window is
  measurable for the observation of any set of primitives that determines it;
* `OutputCarrier.disp_le_of_tracking`: on a tracking carrier walk, the displacements within a
  replacement block are at most `dispBound`;
* `integrable_roadPeriodCost_of_whole`: the period costs of a measurable walk are integrable
  when the whole-block identity holds almost surely with integrable charges and gauges, the
  blocks have bounded span, and the displacements are almost surely bounded.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Output

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots Deterministic.Replacement Recipes.Primary

variable {P : Measure Config} [IsProbabilityMeasure P]
  {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}

/-! ### The selected primary link -/

/-! ### H7 for the output on the world roads -/

/-- The nominal period of output `o` is a lattice vector (from the input roads). -/
theorem outputDirection_period_lattice {S : Schedule μ} (I : Run P p S) (o : Fin 2) :
    ∃ z : ℤ × ℤ, toPlane z = (I.n : ℝ) • outputDirection I.plan.g o := by
  refine ⟨improvedPeriod I o, ?_⟩
  rw [toPlane_improvedPeriod]
  congr 1
  fin_cases o
  · rfl
  · exact directionA_swapGeometry I.plan.g

/-- The record of a measurable world road on a window is measurable for the observation of
any set of primitives that determines it. -/
theorem measurable_roadRecord_of_agree {U : PrivateField} {d : Fin 2 → ℤ × ℤ} {m : ℕ+}
    {R : World U d m → ParametrizedWalk} (hR : Measurable fun ω => (R ω).1)
    (T : Set (Primitive U d m)) (a b : ℝ) (hab : a ≤ b)
    (hagree : ∀ ω ω' : World U d m, (∀ q ∈ T, ω q = ω' q) →
      roadRecord (R ω) a b hab = roadRecord (R ω') a b hab) :
    Measurable[World.observation T, borel _] (fun ω => roadRecord (R ω) a b hab) := by
  have hBorel : (borel P10.RoadRecord) = (inferInstance : MeasurableSpace P10.RoadRecord) :=
    (@BorelSpace.measurable_eq P10.RoadRecord _ _ inferInstance).symm
  rw [hBorel]
  exact measurable_observation_of_agree T
    ((P1.measurable_roadRecord a b hab).comp (hR.subtype_mk (h := fun ω => (R ω).2))) hagree

/-! ### H8 for the output on the world roads -/

/-! ### Displacement within a block from tracking -/

/-- Two points of a tracking walk are at distance at most `n (2‖frame⁻¹‖ r + T ‖dir‖)` when
their clocks differ by at most `T`. -/
theorem norm_walkPoint_sub_le_of_tracking (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℝ}
    (hn : 0 < n) (dir : Plane) (r : ℝ) (W : ParametrizedWalk)
    (htr : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint W u - W.1.2 u • dir)‖ ≤ r) (u₁ u₂ T : ℝ)
    (hT : |W.1.2 u₁ - W.1.2 u₂| ≤ T) :
    ‖walkPoint W u₁ - walkPoint W u₂‖ ≤
      n * (2 * ‖(frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * r + T * ‖dir‖) := by
  set e₁ := frame ((1 / n) • walkPoint W u₁ - W.1.2 u₁ • dir) with he₁
  set e₂ := frame ((1 / n) • walkPoint W u₂ - W.1.2 u₂ • dir) with he₂
  have hw (u : ℝ) : walkPoint W u =
      n • (frame.symm (frame ((1 / n) • walkPoint W u - W.1.2 u • dir)) + W.1.2 u • dir) := by
    rw [frame.symm_apply_apply, sub_add_cancel, smul_smul, mul_one_div_cancel hn.ne', one_smul]
  have hdiff : walkPoint W u₁ - walkPoint W u₂ =
      n • (frame.symm e₁ - frame.symm e₂ + (W.1.2 u₁ - W.1.2 u₂) • dir) := by
    rw [hw u₁, hw u₂, ← he₁, ← he₂]
    module
  have hA : ‖frame.symm e₁‖ ≤ ‖(frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * r :=
    ((frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm e₁).trans
      (mul_le_mul_of_nonneg_left (htr u₁) (norm_nonneg _))
  have hB : ‖frame.symm e₂‖ ≤ ‖(frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * r :=
    ((frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm e₂).trans
      (mul_le_mul_of_nonneg_left (htr u₂) (norm_nonneg _))
  have hC : ‖(W.1.2 u₁ - W.1.2 u₂) • dir‖ ≤ T * ‖dir‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hn.le]
  apply mul_le_mul_of_nonneg_left _ hn.le
  have hsum : ‖frame.symm e₁ - frame.symm e₂ + (W.1.2 u₁ - W.1.2 u₂) • dir‖ ≤
      ‖frame.symm e₁‖ + ‖frame.symm e₂‖ + ‖(W.1.2 u₁ - W.1.2 u₂) • dir‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

/-- The displacement bound within a replacement block. -/
def dispBound (R : ℕ) (h : Plane →L[ℝ] ℝ) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n : ℝ)
    (dir : Plane) (r : ℝ) : ℝ :=
  ‖h‖ * (n * (2 * ‖(frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * r +
    ((clusterLength R + 2 * clusterMargin R + 1 : ℤ) : ℝ) * ‖dir‖))

/-- **Displacement within a block from tracking**: on a tracking carrier walk, the
`h`-displacement between the anchors of the block of a cut, and between the cut and the
block's start, is at most `dispBound` (anchor clocks are the block levels, blocks span at most
`L + 2B + 1` slots). -/
theorem OutputCarrier.disp_le_of_tracking {R : ℕ} {hR : 64 ≤ R} {F Um Up : ℤ → Prop}
    (D : OutputCarrier R hR F Um Up) (h : Plane →L[ℝ] ℝ) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    {n : ℝ} (hn : 0 < n) (dir : Plane) (r : ℝ)
    (htr : ∀ u : ℝ, ‖frame ((1 / n) • walkPoint D.walk u - D.walk.1.2 u • dir)‖ ≤ r) (i : ℤ) :
    |h (walkPoint D.walk (D.anchor (cutBlock (outputPartition R F Um Up) i + 1)) -
        walkPoint D.walk (D.anchor (cutBlock (outputPartition R F Um Up) i)))| ≤
      dispBound R h frame n dir r ∧
    |h (walkPoint D.walk (cutParameter D.walk i) -
        walkPoint D.walk (D.anchor (cutBlock (outputPartition R F Um Up) i)))| ≤
      dispBound R h frame n dir r := by
  have key (u₁ u₂ : ℝ) (hT : |D.walk.1.2 u₁ - D.walk.1.2 u₂| ≤
      ((clusterLength R + 2 * clusterMargin R + 1 : ℤ) : ℝ)) :
      |h (walkPoint D.walk u₁ - walkPoint D.walk u₂)| ≤ dispBound R h frame n dir r := by
    have hw := norm_walkPoint_sub_le_of_tracking frame hn dir r D.walk htr u₁ u₂ _ hT
    calc |h (walkPoint D.walk u₁ - walkPoint D.walk u₂)| ≤
          ‖h‖ * ‖walkPoint D.walk u₁ - walkPoint D.walk u₂‖ := by
          simpa only [Real.norm_eq_abs] using h.le_opNorm _
      _ ≤ dispBound R h frame n dir r := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have hb := cutBlock_bounds (outputPartition R F Um Up) i
  have hl := cutBlock_left (outputPartition R F Um Up) i
  have hr := cutBlock_right (outputPartition R F Um Up) i
  have hspan := outputPartition_span R F Um Up (i - 1)
  have hc0 := D.clock_anchor (cutBlock (outputPartition R F Um Up) i)
  have hc1 := D.clock_anchor (cutBlock (outputPartition R F Um Up) i + 1)
  have hcut := P1.clock_cutParameter D.walk (i : ℝ)
  have hb' : (outputPartition R F Um Up).boundary (cutBlock (outputPartition R F Um Up) i + 1) -
      (outputPartition R F Um Up).boundary (cutBlock (outputPartition R F Um Up) i) ≤
        clusterLength R + 2 * clusterMargin R + 1 := by
    rw [hl, hr]
    exact hspan
  set P := outputPartition R F Um Up
  set c := cutBlock P i
  have r0 : (P.boundary c : ℝ) < (i : ℝ) := by exact_mod_cast hb.1
  have r1 : (i : ℝ) ≤ (P.boundary (c + 1) : ℝ) := by exact_mod_cast hb.2
  have r2 : (P.boundary (c + 1) : ℝ) - (P.boundary c : ℝ) ≤
      ((clusterLength R + 2 * clusterMargin R + 1 : ℤ) : ℝ) := by exact_mod_cast hb'
  constructor
  · apply key
    rw [hc1, hc0, abs_of_nonneg (by linarith)]
    exact r2
  · apply key
    rw [hcut, hc0, abs_of_pos (by linarith)]
    linarith

/-! ### Finite period means from the block accounting -/

/-- The period cost of a measurable walk is measurable. -/
theorem measurable_roadPeriodCost_of_walk {Ω : Type*} [MeasurableSpace Ω] {env : Ω → Config}
    {R : Ω → ParametrizedWalk} (he : Measurable env) (hR : Measurable R) (i : ℤ) :
    Measurable (fun ω => roadPeriodCost (env ω) (R ω) i) := by
  have hm := Primary.measurable_rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) he hR
    (Primary.measurable_cutParameter_int hR (measurable_const (a := i)))
    (Primary.measurable_cutParameter_succ hR (measurable_const (a := i)))
  have heq : (fun ω => roadPeriodCost (env ω) (R ω) i) = fun ω =>
      P2.rawOccurrenceCost (0 : Plane →L[ℝ] ℝ) (env ω) (R ω) (cutParameter (R ω) i)
        (cutParameter (R ω) ((i : ℝ) + 1)) := by
    funext ω
    rw [P2.rawOccurrenceCost_eq _ _ _ (P1.cutParameter_mono _ (by linarith))]
    simp only [roadPeriodCost, Roads.fractionalOccurrenceCost, Roads.occurrenceOverlap,
      _root_.zero_apply, sub_zero]
  rw [heq]
  exact hm

/-- **Finite period means from the block accounting**: the period costs of a measurable walk are
integrable when the whole-block identity holds a.s. with integrable charges and gauges, the
blocks have bounded span, and the displacements within a block and between consecutive cuts are
a.s. bounded (det9's `actualPeriod_eq_charge_add_remainders` and
`abs_endpointRemainder_le_window`). -/
theorem integrable_roadPeriodCost_of_whole {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsFiniteMeasure Q] (h : Plane →L[ℝ] ℝ) (env : Ω → Config) (R : Ω → ParametrizedWalk)
    (P : Ω → SlotPartition) (K g Z : Ω → ℤ → ℝ) (β H H' : ℝ) (D : ℤ)
    (he : Measurable env) (hR : Measurable R)
    (hZ : ∀ j, Integrable (fun ω => Z ω j) Q) (hg : ∀ j, Integrable (fun ω => g ω j) Q)
    (hclock : ∀ ω k, (R ω).1.2 (K ω k) = ((P ω).boundary k : ℝ))
    (hwhole : ∀ᵐ ω ∂Q, ∀ k, P2.rawOccurrenceCost h (env ω) (R ω) (K ω k) (K ω (k + 1)) -
      g ω ((P ω).boundary (k + 1)) + g ω ((P ω).boundary k) =
        β * ∑ j ∈ Finset.Ico ((P ω).boundary k) ((P ω).boundary (k + 1)), Z ω j)
    (hspan : ∀ ω j, ((P ω).block j).2 - ((P ω).block j).1 ≤ D)
    (hdisp : ∀ᵐ ω ∂Q, ∀ i,
      |h (walkPoint (R ω) (K ω (cutBlock (P ω) i + 1)) -
          walkPoint (R ω) (K ω (cutBlock (P ω) i)))| ≤ H ∧
        |h (walkPoint (R ω) (cutParameter (R ω) i) -
          walkPoint (R ω) (K ω (cutBlock (P ω) i)))| ≤ H)
    (hstep : ∀ᵐ ω ∂Q, ∀ i : ℤ, |h (walkPoint (R ω) (cutParameter (R ω) ((i + 1 : ℤ) : ℝ)) -
      walkPoint (R ω) (cutParameter (R ω) i))| ≤ H')
    (i : ℤ) :
    Integrable (fun ω => roadPeriodCost (env ω) (R ω) i) Q := by
  let W (m : ℤ) (ω : Ω) : ℝ := 2 * |β| * (∑ j ∈ Finset.Icc (m - D) (m + D), |Z ω j|) +
    3 * (∑ j ∈ Finset.Icc (m - D) (m + D), |g ω j|) + 2 * H
  have hW (m : ℤ) : Integrable (W m) Q :=
    (((integrable_finsetSum _ fun j _ => (hZ j).abs).const_mul (2 * |β|)).add
      ((integrable_finsetSum _ fun j _ => (hg j).abs).const_mul 3)).add (integrable_const _)
  have hdom : Integrable (fun ω => |β| * |Z ω i| + W (i + 1) ω + W i ω + H') Q :=
    ((((hZ i).abs.const_mul |β|).add (hW (i + 1))).add (hW i)).add (integrable_const _)
  refine hdom.mono' (measurable_roadPeriodCost_of_walk he hR i).aestronglyMeasurable ?_
  filter_upwards [hwhole, hdisp, hstep] with ω hw hd hs
  rw [Real.norm_eq_abs]
  have hid := actualPeriod_eq_charge_add_remainders h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β
    hw i
  have e1 := abs_endpointRemainder_le_window h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β H D
    (hclock ω) hw (hspan ω) (i + 1) (hd (i + 1))
  have e0 := abs_endpointRemainder_le_window h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β H D
    (hclock ω) hw (hspan ω) i (hd i)
  have hcost : roadPeriodCost (env ω) (R ω) i = P10.ruleSignedPeriod h (env ω) (R ω) i +
      h (walkPoint (R ω) (cutParameter (R ω) ((i + 1 : ℤ) : ℝ)) -
        walkPoint (R ω) (cutParameter (R ω) i)) := by
    simp only [P10.ruleSignedPeriod, sub_add_cancel]
  rw [hcost, hid]
  have hβ : |β * Z ω i| = |β| * |Z ω i| := abs_mul _ _
  calc |β * Z ω i + endpointRemainder h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β (i + 1) -
          endpointRemainder h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β i +
          h (walkPoint (R ω) (cutParameter (R ω) ((i + 1 : ℤ) : ℝ)) -
            walkPoint (R ω) (cutParameter (R ω) i))| ≤
        |β * Z ω i| + |endpointRemainder h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β (i + 1)| +
          |endpointRemainder h (env ω) (R ω) (P ω) (K ω) (g ω) (Z ω) β i| +
          |h (walkPoint (R ω) (cutParameter (R ω) ((i + 1 : ℤ) : ℝ)) -
            walkPoint (R ω) (cutParameter (R ω) i))| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ |β| * |Z ω i| + W (i + 1) ω + W i ω + H' := by
        rw [hβ]
        linarith [hs i]

/-! ### Covariance from shifted pieces -/

/-! ### Tube locality from agreeing pieces -/

/-! ### Measurability from measurable pieces -/

end AhlbergHoffman.Strict.R415.Recipes.Output
