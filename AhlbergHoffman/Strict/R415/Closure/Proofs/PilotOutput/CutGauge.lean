/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.VertexLinks
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.Routes
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Primary
import Mathlib.Tactic

/-! # Integrability of the aligned cut gauges

* Every phased gauge is integrable: per offset mesh it is a sum of product kernels of
  integrable potentials (`Recipes.Integrator.integrable_potential`,
  `Access.integrable_signedKernel`), and its window and reference depend on the sample only
  through finitely many phase values.
* The cut gauge is the interpolated wall gauge at the cut occurrence: a convex combination of the
  two marked gauges of its period plus the raw cost from the marked cut to the occurrence, which
  is controlled by the raw period cost (nonnegative weights) and two `h`-displacements inside one
  period. On the wall tracking event the period index ranges over a deterministic finite set and
  the displacements are bounded, so the cut gauge is dominated by finitely many integrable
  marked gauges and raw period costs (corrected periods, plus gauges).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput

open Integrator Recipes

/-! ### Selection by a finite index -/

theorem integrable_comp_fin {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {m : ℕ}
    {ph : Ω → Fin m} (hph : Measurable ph) {f : Fin m → Ω → ℝ} (hf : ∀ b, Integrable (f b) ν) :
    Integrable (fun ω => f (ph ω) ω) ν := by
  have he : (fun ω => f (ph ω) ω) = fun ω => ∑ b : Fin m, Set.indicator {ω | ph ω = b} (f b) ω := by
    funext ω
    rw [Finset.sum_eq_single (ph ω)]
    · exact (Set.indicator_of_mem (show ω ∈ {ω | ph ω = ph ω} from rfl) _).symm
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h => hb h.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [he]
  exact integrable_finsetSum _ fun b _ => (hf b).indicator (hph (measurableSet_singleton b))

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The phased registration as a function of the label's phase. -/
def regOfPhase (I : Run P p S) (a : Fin (I.plan.phaseSize : ℕ)) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  let x := Gauges.meshPoint I (labelWorld l) (toPlane (Gauges.nominalOrigin I l.2.1 +
      Gauges.offsetVector I (I.periods (Gauges.copyOrientation I l.2.1)) b +
      l.2.2.1 • I.periods (Gauges.copyOrientation I l.2.1)))
  (⌈x.1 - 1/2⌉, ⌈x.2 - Gauges.phaseFraction I a - 1/2⌉)

/-- The phased reference label as a function of the reference wall's phase. -/
def refOfPhase (I : Run P p S) (w : WorldKey) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) : I.Λ :=
  (w, Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w),
    ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
      (Gauges.meshPoint I w (toPlane (Gauges.nominalOrigin I
        (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)) +
        Gauges.offsetVector I (I.periods (Gauges.copyOrientation I
          (Gauges.wallCopy I w (z.1 + Gauges.absoluteStartColumn I w)))) b))).2 - 1/2⌉, 0)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- One offset-mesh term of the phased gauge at a fixed mesh index. -/
def gaugeTerm (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ)
    (ω : I.Ω) : ℝ :=
  Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
      (Gauges.potential hPF hp hMoment hμ I l) ω +
    Access.signedKernel (I.Q F)
      ({i | Gauges.cell I (labelWorld l) a i ∈
          Fields.square (Closure.Improvement.phasedRadius I) z} ∪
        Fields.phaseCoordinates (I := I))
      (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
        Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
          (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
            4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω -
    Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
      (fun ω' => Gauges.potential hPF hp hMoment hμ I l ω' -
        Gauges.potential hPF hp hMoment hμ I (Closure.Improvement.phasedReference I
          (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
            4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') ω

theorem integrable_gaugeTerm (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) : Integrable (gaugeTerm hPF hp hMoment hμ I l a z) (I.Q F) := by
  have hV := Recipes.Integrator.integrable_potential hPF hp hMoment hμ I
  have hK (A : Set I.Coord) {f : I.Ω → ℝ} (hf : Integrable f (I.Q F)) :
      Integrable (Access.signedKernel (I.Q F) A f) (I.Q F) :=
    Access.integrable_signedKernel (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A hf
  have hRef : Integrable (fun ω' => Gauges.potential hPF hp hMoment hμ I
      (Closure.Improvement.phasedReference I (labelWorld l) a
        (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
          4 * (Closure.Improvement.phasedRadius I : ℤ))) ω') ω') (I.Q F) :=
    integrable_comp_fin (Gauges.measurable_phase I _)
      (f := fun b ω' => Gauges.potential hPF hp hMoment hμ I
        (refOfPhase I (labelWorld l) a (z + (4 * (Closure.Improvement.phasedRadius I : ℤ),
          4 * (Closure.Improvement.phasedRadius I : ℤ))) b) ω') fun b => hV _
  exact ((hK _ (hV l)).add (hK _ ((hV l).sub hRef))).sub (hK _ ((hV l).sub hRef))

/-- **Every phased gauge is integrable.** -/
theorem integrable_phasedGauge (I : Run P p S) (l : I.Λ) :
    Integrable (Closure.Improvement.phasedGauge hPF hp hMoment hμ I l) (I.Q F) := by
  have h : Integrable (fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
      gaugeTerm hPF hp hMoment hμ I l a (regOfPhase I a l (Gauges.phase I l.2.1 ω)) ω) /
        (I.plan.phaseSize : ℝ)) (I.Q F) :=
    (integrable_finsetSum _ fun a _ => integrable_comp_fin (Gauges.measurable_phase I l.2.1)
      fun b => integrable_gaugeTerm hPF hp hMoment hμ I l a (regOfPhase I a l b)).div_const _
  exact h

end Gauged

/-! ### The cut gauge inside its marked period -/

section Period

variable (h : Plane →L[ℝ] ℝ) (env : Config) (W : ParametrizedWalk) (g : ℤ → ℝ)

theorem monotone_costPrimitive : Monotone (Roads.costPrimitive env W) :=
  monotone_int_of_le_succ fun k => by
    rw [costPrimitive_succ]
    linarith [edgeW_nonneg env W k]

theorem rawOccurrenceCost_eq_roadCost (x y : ℝ) :
    P2.rawOccurrenceCost h env W x y =
      roadCost env W y - roadCost env W x - h (walkPoint W y - walkPoint W x) := by
  unfold P2.rawOccurrenceCost P2.signedOccurrencePrimitive roadCost
  rw [map_sub]
  ring

/-- The gauge inside the marked period `k` is dominated by the two marked gauges, the corrected
period and two `h`-displacements inside the period. -/
theorem abs_gaugeInPeriod_le (k : ℤ) (u : ℝ) (h0 : (k : ℝ) ≤ W.1.2 u) (h1 : W.1.2 u < k + 1) :
    |P2.gaugeInPeriod h env W g k u| ≤
      3 * |g k| + 3 * |g (k + 1)| + 2 * |P2.correctedPeriod h env W g k| +
        |h (walkPoint W (cutParameter W (k + 1)) - walkPoint W (cutParameter W k))| +
        |h (walkPoint W u - walkPoint W (cutParameter W k))| := by
  have hlo : cutParameter W k ≤ u := (Roads.cutParameter_le_iff W _ u).mpr h0
  have hhi : u ≤ cutParameter W (k + 1) := by
    by_contra hcon
    have := (Roads.cutParameter_le_iff W _ u).mp (le_of_lt (lt_of_not_ge hcon))
    linarith
  have hmono := Roads.monotone_interpolateSequence (monotone_costPrimitive env W)
  have hC1 : roadCost env W (cutParameter W k) ≤ roadCost env W u := hmono hlo
  have hC2 : roadCost env W u ≤ roadCost env W (cutParameter W (k + 1)) := hmono hhi
  have hRe := rawOccurrenceCost_eq_roadCost h env W (cutParameter W k) (cutParameter W (k + 1))
  have hAe := rawOccurrenceCost_eq_roadCost h env W (cutParameter W k) u
  have hθ0 : 0 ≤ W.1.2 u - k := by linarith
  have hθ1 : W.1.2 u - k ≤ 1 := by linarith
  unfold P2.gaugeInPeriod P2.correctedPeriod
  generalize W.1.2 u - k = θ at hθ0 hθ1 ⊢
  generalize P2.rawOccurrenceCost h env W (cutParameter W k) (cutParameter W (k + 1)) = R
    at hRe ⊢
  generalize P2.rawOccurrenceCost h env W (cutParameter W k) u = A at hAe ⊢
  generalize h (walkPoint W (cutParameter W (k + 1)) - walkPoint W (cutParameter W k)) = D₁
    at hRe ⊢
  generalize h (walkPoint W u - walkPoint W (cutParameter W k)) = D₂ at hAe ⊢
  generalize g k = a
  generalize g (k + 1) = b
  have hθC : |θ * (R - b + a)| ≤ |R - b + a| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have e1 := le_abs_self (R - b + a)
  have e2 := neg_abs_le (R - b + a)
  have e3 := le_abs_self b
  have e4 := neg_abs_le b
  have e5 := le_abs_self a
  have e6 := neg_abs_le a
  have e7 := le_abs_self D₁
  have e8 := neg_abs_le D₁
  have e9 := le_abs_self D₂
  have e10 := neg_abs_le D₂
  have hA : |A| ≤ |R - b + a| + |b| + |a| + |D₁| + |D₂| := by
    rw [abs_le]
    constructor <;> linarith
  have t1 := abs_sub (a + A) (θ * (R - b + a))
  have t2 := abs_add_le a A
  linarith

/-- The interpolated gauge, in the period of its occurrence. -/
theorem abs_interpolatedGauge_le (u : ℝ) :
    |P2.interpolatedGauge h env W g u| ≤
      3 * |g ⌊W.1.2 u⌋| + 3 * |g (⌊W.1.2 u⌋ + 1)| +
        2 * |P2.correctedPeriod h env W g ⌊W.1.2 u⌋| +
        |h (walkPoint W (cutParameter W (⌊W.1.2 u⌋ + 1)) -
          walkPoint W (cutParameter W ⌊W.1.2 u⌋))| +
        |h (walkPoint W u - walkPoint W (cutParameter W ⌊W.1.2 u⌋))| :=
  abs_gaugeInPeriod_le h env W g ⌊W.1.2 u⌋ u (Int.floor_le _) (Int.lt_floor_add_one _)

end Period

/-! ### Tracked walls: displacement and clock bounds -/

/-- An `h`-displacement over at most one clock unit along a curve tracking a line. -/
theorem abs_h_sub_le_of_track (fr : Plane ≃L[ℝ] (Fin 2 → ℝ)) (hh : Plane →L[ℝ] ℝ) (n : ℝ)
    (hn : 0 < n) (px py d cd : Plane) (tx ty ε : ℝ)
    (hx : ‖fr ((1 / n) • (px - d) - tx • cd)‖ ≤ ε) (hy : ‖fr ((1 / n) • (py - d) - ty • cd)‖ ≤ ε)
    (hxy : |tx - ty| ≤ 1) :
    |hh (px - py)| ≤ n * (‖hh.comp (fr.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * ε + ‖fr cd‖)) := by
  have hv : (1 / n) • (px - py) =
      ((1 / n) • (px - d) - tx • cd) - ((1 / n) • (py - d) - ty • cd) + (tx - ty) • cd := by
    module
  have hfr : ‖fr ((1 / n) • (px - py))‖ ≤ 2 * ε + ‖fr cd‖ := by
    rw [hv, map_add, map_sub, map_smul]
    have t1 := norm_add_le (fr ((1 / n) • (px - d) - tx • cd) - fr ((1 / n) • (py - d) - ty • cd))
      ((tx - ty) • fr cd)
    have t2 := norm_sub_le (fr ((1 / n) • (px - d) - tx • cd)) (fr ((1 / n) • (py - d) - ty • cd))
    have t3 : ‖(tx - ty) • fr cd‖ ≤ ‖fr cd‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hxy
    linarith
  have he : hh (px - py) =
      n * (hh.comp (fr.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (fr ((1 / n) • (px - py))) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, map_smul, smul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hn.ne', one_mul]
  rw [he, abs_mul, abs_of_pos hn]
  apply mul_le_mul_of_nonneg_left _ hn.le
  calc |(hh.comp (fr.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (fr ((1 / n) • (px - py)))|
      = ‖(hh.comp (fr.symm : (Fin 2 → ℝ) →L[ℝ] Plane)) (fr ((1 / n) • (px - py)))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖hh.comp (fr.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖fr ((1 / n) • (px - py))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hfr (norm_nonneg _)

/-- The deterministic bound on the `h`-displacement of a tracked wall over one clock unit. -/
def wallDispBound (I : Run P p S) (w : WorldKey) (J : ℤ) : ℝ :=
  (I.n : ℝ) * (‖I.f.h.comp (I.plan.g.frame.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ *
    (2 * ((I.plan.g.s : ℝ) / 1000) +
      ‖I.plan.g.frame (Recipes.Integrator.copyDirection I (Gauges.wallCopy I w J))‖))

/-- The wall height takes one value per phase. -/
def heightBound (I : Run P p S) (w : WorldKey) (J : ℤ) : ℝ :=
  ∑ a : Fin (I.plan.phaseSize : ℕ), |(Links.coordinates I w (toPlane
    (Gauges.nominalOrigin I (Gauges.wallCopy I w J) + Gauges.offsetVector I
      (I.periods (Gauges.copyOrientation I (Gauges.wallCopy I w J))) a))).2|

theorem abs_wallHeight_le (I : Run P p S) (w : WorldKey) (J : ℤ) (ω : I.Ω) :
    |Closure.Improvement.wallHeight I w J ω| ≤ heightBound I w J :=
  Finset.single_le_sum (f := fun a : Fin (I.plan.phaseSize : ℕ) => |(Links.coordinates I w
    (toPlane (Gauges.nominalOrigin I (Gauges.wallCopy I w J) + Gauges.offsetVector I
      (I.periods (Gauges.copyOrientation I (Gauges.wallCopy I w J))) a))).2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (Gauges.phase I (Gauges.wallCopy I w J) ω))

/-- The clock window of the primary cut of slot `i`. -/
def cutClockBound (I : Run P p S) (o : Fin 2) (i : ℤ) : ℝ :=
  |(i : ℝ) * Recipes.Primary.slope I| + heightBound I (Closure.Improvement.primaryKey o) i +
    |Recipes.Primary.heightRadius I| + 1

/-- The wall clock at a canonical window meeting lies in the wall window; at the default pair
it is the clock at `0`. -/
theorem abs_clock_meetPair_le (R W : ParametrizedWalk) (a b c d X : ℝ) (hX0 : W.1.2 0 ≤ X)
    (hc : -X ≤ c) (hd : d ≤ X) :
    |W.1.2 ((Recipes.Primary.meetPair R W a b c d).2 : ℝ)| ≤ X := by
  unfold Recipes.Primary.meetPair
  split_ifs with hm
  · obtain ⟨-, -, h1, h2, -⟩ := (P1.canonicalWindowPair_spec a b c d ⟨(R, W), hm⟩).1
    exact abs_le.mpr ⟨hc.trans h1, h2.trans hd⟩
  · have h0 : 0 ≤ W.1.2 0 := W.2.2.2.2.2.2.2
    simp only [Int.cast_zero]
    exact abs_le.mpr ⟨by linarith, hX0⟩

theorem floor_mem_Icc {x X : ℝ} (h : |x| ≤ X) :
    ⌊x⌋ ∈ Finset.Icc (-((⌈X⌉₊ : ℤ) + 1)) ((⌈X⌉₊ : ℤ) + 1) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hc := Nat.le_ceil X
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · have hf := Int.floor_le x
    have : ((⌊x⌋ : ℤ) : ℝ) ≤ (((⌈X⌉₊ : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

section Track

variable (I : Run P p S) (ω : I.Ω) (hT : WallsTrack I ω)
include hT

/-- The clock at the first nonnegative occurrence of a tracked wall is at most one. -/
theorem clock_zero_le (hI : Closure.Improvement.Side I) (w : WorldKey) (J : ℤ) :
    (Links.wall I w J ω).1.2 0 ≤ 1 := by
  have hs : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hs4 : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hn : (0 : ℝ) < I.n := by exact_mod_cast I.n.pos
  obtain ⟨h0a, h0b⟩ := abs_le.mp (track_components I ω hT w J 0).1
  obtain ⟨h1a, h1b⟩ := abs_le.mp (track_components I ω hT w J (-1)).1
  have hneg : (Links.wall I w J ω).1.2 (-1) < 0 := (Links.wall I w J ω).2.2.2.2.2.2.1
  obtain ⟨-, hc2⟩ := coordinates_sub I w (walkPoint (Links.wall I w J ω) 0)
    (walkPoint (Links.wall I w J ω) (-1))
  have hstep : ‖walkPoint (Links.wall I w J ω) 0 - walkPoint (Links.wall I w J ω) (-1)‖ ≤ 1 := by
    have e0 : walkPoint (Links.wall I w J ω) 0 =
        toPlane ((Links.wall I w J ω).1.1 ((-1 : ℤ) + 1)) := by
      rw [← Roads.walkPoint_int]
      norm_num
    have e1 : walkPoint (Links.wall I w J ω) (-1) =
        toPlane ((Links.wall I w J ω).1.1 (-1)) := by
      rw [← Roads.walkPoint_int]
      norm_num
    rw [e0, e1]
    exact (Roads.norm_toPlane_sub_of_adj ((Links.wall I w J ω).2.1 (-1))).le
  set Y := I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) 0 -
    walkPoint (Links.wall I w J ω) (-1))) with hYdef
  have hY : ‖Y‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
    calc ‖Y‖ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ *
          ‖(1 / (I.n : ℝ)) • (walkPoint (Links.wall I w J ω) 0 -
            walkPoint (Links.wall I w J ω) (-1))‖ :=
          (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm _
      _ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * (1 / (I.n : ℝ)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact mul_le_of_le_one_right (by positivity) hstep
      _ = ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (I.n : ℝ) := by ring
      _ ≤ (I.plan.g.s : ℝ) / 1000 := hI.fine
  obtain ⟨hYa, hYb⟩ := abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm Y
    (Gauges.transverse (Gauges.orientation w))).trans hY)
  linarith

/-- The `h`-displacement between two occurrences of a tracked wall within one clock unit. -/
theorem abs_h_wall_sub_le (w : WorldKey) (J : ℤ) (x y : ℝ)
    (hxy : |(Links.wall I w J ω).1.2 x - (Links.wall I w J ω).1.2 y| ≤ 1) :
    |I.f.h (walkPoint (Links.wall I w J ω) x - walkPoint (Links.wall I w J ω) y)| ≤
      wallDispBound I w J :=
  abs_h_sub_le_of_track I.plan.g.frame I.f.h (I.n : ℝ) (by exact_mod_cast I.n.pos) _ _ _ _ _ _ _
    (hT w J x) (hT w J y) hxy

/-- The interpolated gauge of a tracked wall. -/
theorem abs_interpolatedGauge_wall_le (w : WorldKey) (J : ℤ) (g : ℤ → ℝ) (u : ℝ) :
    |P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Links.wall I w J ω) g u| ≤
      3 * |g ⌊(Links.wall I w J ω).1.2 u⌋| + 3 * |g (⌊(Links.wall I w J ω).1.2 u⌋ + 1)| +
        2 * |P2.correctedPeriod I.f.h (Gauges.environment I w ω) (Links.wall I w J ω) g
          ⌊(Links.wall I w J ω).1.2 u⌋| + 2 * wallDispBound I w J := by
  have hmain := abs_interpolatedGauge_le I.f.h (Gauges.environment I w ω) (Links.wall I w J ω) g u
  have hD1 := abs_h_wall_sub_le I ω hT w J
    (cutParameter (Links.wall I w J ω) (⌊(Links.wall I w J ω).1.2 u⌋ + 1))
    (cutParameter (Links.wall I w J ω) ⌊(Links.wall I w J ω).1.2 u⌋) (by
      rw [Roads.clock_cutParameter, Roads.clock_cutParameter]
      norm_num)
  have hD2 := abs_h_wall_sub_le I ω hT w J u
    (cutParameter (Links.wall I w J ω) ⌊(Links.wall I w J ω).1.2 u⌋) (by
      rw [Roads.clock_cutParameter, abs_le]
      constructor <;> linarith [Int.floor_le ((Links.wall I w J ω).1.2 u),
        Int.lt_floor_add_one ((Links.wall I w J ω).1.2 u)])
  linarith

/-- The clock of the primary cut occurrence on its wall. -/
theorem abs_clock_cutPair_le (hI : Closure.Improvement.Side I) (o : Fin 2) (i : ℤ) :
    |(Links.wall I (Closure.Improvement.primaryKey o) i ω).1.2
        ((Closure.Improvement.cutPair I o i ω).2 : ℝ)| ≤ cutClockBound I o i := by
  obtain ⟨hHa, hHb⟩ := abs_le.mp (abs_wallHeight_le I (Closure.Improvement.primaryKey o) i ω)
  have h0 := clock_zero_le I ω hT hI (Closure.Improvement.primaryKey o) i
  have e1 := neg_abs_le ((i : ℝ) * Recipes.Primary.slope I)
  have e2 := le_abs_self ((i : ℝ) * Recipes.Primary.slope I)
  have e3 := neg_abs_le (Recipes.Primary.heightRadius I)
  have e4 := le_abs_self (Recipes.Primary.heightRadius I)
  apply abs_clock_meetPair_le <;> unfold cutClockBound <;> linarith

end Track

/-! ### Domination and integrability -/

section Main

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The exact statement of I2 (`Closure.Improvement.labelPeriod_bound`). -/
abbrev I2Statement : Prop :=
  ∃ Cg : Closure.Improvement.StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
    Closure.Improvement.Side I → ∀ (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
      (k : ℤ),
      Integrable (Closure.Improvement.labelPeriodCost hPF hp hMoment hμ I w c k) (I.Q F) ∧
      (∫ ω, |Closure.Improvement.labelPeriodCost hPF hp hMoment hμ I w c k ω| ∂I.Q F) ≤
        Cg.at I * I.β

/-- The gauge and corrected-period part of the dominating function at the marked period `k`. -/
def periodTerm (I : Run P p S) (o : Fin 2) (i k : ℤ) (ω : I.Ω) : ℝ :=
  3 * |Closure.Improvement.phasedGauge hPF hp hMoment hμ I (Closure.Improvement.primaryKey o,
      Gauges.wallCopy I (Closure.Improvement.primaryKey o) i, k, 0) ω| +
    3 * |Closure.Improvement.phasedGauge hPF hp hMoment hμ I (Closure.Improvement.primaryKey o,
      Gauges.wallCopy I (Closure.Improvement.primaryKey o) i, k + 1, 0) ω| +
    2 * |Closure.Improvement.labelPeriodCost hPF hp hMoment hμ I (Closure.Improvement.primaryKey o)
      (Gauges.wallCopy I (Closure.Improvement.primaryKey o) i) k ω|

theorem periodTerm_nonneg (I : Run P p S) (o : Fin 2) (i k : ℤ) (ω : I.Ω) :
    0 ≤ periodTerm hPF hp hMoment hμ I o i k ω := by
  unfold periodTerm
  positivity

theorem integrable_periodTerm (hI2 : I2Statement hPF hp hMoment hμ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (o : Fin 2) (i k : ℤ) :
    Integrable (periodTerm hPF hp hMoment hμ I o i k) (I.Q F) := by
  obtain ⟨Cg, hCg⟩ := hI2
  have h1 := (integrable_phasedGauge hPF hp hMoment hμ I (Closure.Improvement.primaryKey o,
    Gauges.wallCopy I (Closure.Improvement.primaryKey o) i, k, 0)).abs.const_mul 3
  have h2 := (integrable_phasedGauge hPF hp hMoment hμ I (Closure.Improvement.primaryKey o,
    Gauges.wallCopy I (Closure.Improvement.primaryKey o) i, k + 1, 0)).abs.const_mul 3
  have h3 := (hCg S I hI (Closure.Improvement.primaryKey o)
    (Gauges.wallCopy I (Closure.Improvement.primaryKey o) i) k).1.abs.const_mul 2
  unfold periodTerm
  exact (h1.add h2).add h3

/-- **Pointwise domination** of the cut gauge on the wall tracking event. -/
theorem abs_cutGauge_le (I : Run P p S) (hI : Closure.Improvement.Side I) (ω : I.Ω)
    (hT : WallsTrack I ω) (o : Fin 2) (i : ℤ) :
    |Closure.Improvement.cutGauge hPF hp hMoment hμ I o i ω| ≤
      ∑ k ∈ Finset.Icc (-((⌈cutClockBound I o i⌉₊ : ℤ) + 1)) ((⌈cutClockBound I o i⌉₊ : ℤ) + 1),
        periodTerm hPF hp hMoment hμ I o i k ω +
      2 * wallDispBound I (Closure.Improvement.primaryKey o) i := by
  have hK := floor_mem_Icc (abs_clock_cutPair_le I ω hT hI o i)
  have hsum := Finset.single_le_sum (f := fun k => periodTerm hPF hp hMoment hμ I o i k ω)
    (fun k _ => periodTerm_nonneg hPF hp hMoment hμ I o i k ω) hK
  have hmain := abs_interpolatedGauge_wall_le I ω hT (Closure.Improvement.primaryKey o) i
    (fun k => Closure.Improvement.phasedGauge hPF hp hMoment hμ I
      (Closure.Improvement.primaryKey o, Gauges.wallCopy I (Closure.Improvement.primaryKey o) i,
        k, 0) ω)
    ((Closure.Improvement.cutPair I o i ω).2 : ℝ)
  exact hmain.trans (add_le_add hsum le_rfl)

/-- **The aligned cut gauges are integrable.** -/
theorem integrable_cutGauge_of (hI2 : I2Statement hPF hp hMoment hμ)
    (hI7 : I7Statement hPF hp hMoment hμ) (S : Schedule μ) (I : Run P p S)
    (hI : Closure.Improvement.Side I) (o : Fin 2) (j : ℤ) :
    Integrable (Closure.Improvement.cutGauge hPF hp hMoment hμ I o j) (I.Q F) := by
  have hS := integrable_finsetSum (μ := I.Q F)
    (Finset.Icc (-((⌈cutClockBound I o j⌉₊ : ℤ) + 1)) ((⌈cutClockBound I o j⌉₊ : ℤ) + 1))
    (f := fun k => periodTerm hPF hp hMoment hμ I o j k)
    fun k _ => integrable_periodTerm hPF hp hMoment hμ hI2 I hI o j k
  have hG := hS.add (integrable_const (μ := I.Q F)
    (2 * wallDispBound I (Closure.Improvement.primaryKey o) j))
  refine hG.mono' (hI7 S I o j).2.2.1.aestronglyMeasurable ?_
  filter_upwards [ae_wallsTrack hPF I] with ω hT
  rw [Real.norm_eq_abs]
  exact abs_cutGauge_le hPF hp hMoment hμ I hI ω hT o j

end Main

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput
