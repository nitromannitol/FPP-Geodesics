/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Periods

/-! # Interpolated gauges against the calibration; neighbouring labels of two roads

* `roadPotential`, `roadDefect`: the calibration potential along a road (minus its linear part)
  and the signed defect between two parameters; `interpolatedGauge_eq` is the interpolation error
  identity `[g(t) − P(t)] − [g_i − P(i)] = D(i, t) − (t − i) C_i` with `0 ≤ D(i, t) ≤ D(i, i+1)`,
  and `roadDefect_cut_bounds` bounds the defect from the marked cut before `u` to `u` by the period
  defect on the calibration's domination event (`ae_defect_nonneg`, which holds almost surely in
  every world). The switches at a common physical vertex are treated in the same way.
* The phased nominal points of the labels of the primary baseline, the spare baseline and the
  walls, in every world of orientation `o` with start `i' • period`, have mesh points
  `(j − i', 0)`, `(j − i', 10 s)` and `(j − i', φ_j/m + k)`; hence the label of a road with mesh
  height `h` at column `j` and the label `⌊h⌋` of wall `j` are phased neighbours in every mesh at
  every sample (`registration_neighbours`), which is what the label comparison compares.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Registrations of neighbouring mesh points -/

/-- Two points whose mesh points have the same first coordinate and second coordinates within
less than one are registered as neighbours in every mesh. -/
theorem registration_neighbours {x y : ℝ × ℝ} (f : ℝ) (h1 : x.1 = y.1) (h2 : |x.2 - y.2| < 1) :
    |⌈x.1 - 1 / 2⌉ - ⌈y.1 - 1 / 2⌉| + |⌈x.2 - f - 1 / 2⌉ - ⌈y.2 - f - 1 / 2⌉| ≤ 1 := by
  rw [h1, sub_self, abs_zero, zero_add]
  have hu := Int.ceil_lt_add_one (x.2 - f - 1 / 2)
  have hv := Int.ceil_lt_add_one (y.2 - f - 1 / 2)
  have hu' := Int.le_ceil (x.2 - f - 1 / 2)
  have hv' := Int.le_ceil (y.2 - f - 1 / 2)
  have hxy := abs_lt.mp h2
  have hlo : (-2 : ℝ) < (⌈x.2 - f - 1 / 2⌉ : ℝ) - ⌈y.2 - f - 1 / 2⌉ := by linarith
  have hhi : (⌈x.2 - f - 1 / 2⌉ : ℝ) - ⌈y.2 - f - 1 / 2⌉ < 2 := by linarith
  have hlo' : -2 < ⌈x.2 - f - 1 / 2⌉ - ⌈y.2 - f - 1 / 2⌉ := by exact_mod_cast hlo
  have hhi' : ⌈x.2 - f - 1 / 2⌉ - ⌈y.2 - f - 1 / 2⌉ < 2 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> omega

theorem abFrame_periods_vec (I : Run P p S) (o : Fin 2) (t : ℤ) :
    abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (t • I.periods o)) = (t : ℝ) • Pi.single o 1 := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  rw [R418.toPlane_zsmul, toPlane_periods, smul_smul, smul_smul, map_smul,
    abFrame_improvedDirection]
  congr 1
  field_simp

theorem abFrame_directionB_geometry (I : Run P p S) (o : Fin 2) :
    abFrame I.plan.g (Roads.directionB (Recipes.Primary.geometry I o)) =
      Pi.single (Gauges.transverse o) 1 := by
  fin_cases o
  · simp only [Recipes.Primary.geometry, Fin.zero_eta, ↓reduceIte, abFrame_directionB]
    rfl
  · simp only [Recipes.Primary.geometry, Fin.mk_one, one_ne_zero, ↓reduceIte,
      Recipes.Primary.directionB_swapGeometry, abFrame_directionA]
    rfl

/-- The mesh point of a point in a world of orientation `o` with start `i' • period`. -/
theorem meshPoint_worldKey_period (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o)) x =
      (abFrame I.plan.g ((1 / (I.n : ℝ)) • x) o - i',
        abFrame I.plan.g ((1 / (I.n : ℝ)) • x) (Gauges.transverse o)) := by
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey, smul_sub,
    map_sub, Pi.sub_apply, abFrame_periods_vec, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (transverse_ne_self o), smul_eq_mul, mul_one, mul_zero, sub_zero]

/-- The mesh point of the label of marked cut `j` of the primary baseline. -/
theorem meshPoint_baselineLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' j : ℤ)
    (ω : I.Ω) :
    Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
        (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), baselineCopy I o, j, 0)
          ω) = ((j : ℝ) - i', 0) := by
  have hp : phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), baselineCopy I o, j,
      0) ω = toPlane (j • I.periods o) := by
    unfold phasedNominalPoint Gauges.displacement
    simp only [baselineCopy_phase, offsetVector_zero, nominalOrigin_baselineCopy_eq,
      copyOrientation_baselineCopy, add_zero, zero_add]
  rw [hp, meshPoint_worldKey_period, abFrame_periods_vec]
  simp [Pi.single_eq_of_ne (transverse_ne_self o)]

/-- The mesh point of the label of marked cut `j` of the spare baseline (height `10 s`). -/
theorem meshPoint_spareLabel (I : Run P p S) (hI : Closure.Improvement.Side I) (kind : WorldKind)
    (o : Fin 2) (i' j : ℤ) (ω : I.Ω) :
    Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
        (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), spareCopy I o, j, 0)
          ω) = ((j : ℝ) - i', 10 * Recipes.Primary.slope I) := by
  have hp : phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), spareCopy I o, j,
      0) ω = toPlane (spareOrigin I o + j • I.periods o) := by
    unfold phasedNominalPoint Gauges.displacement
    simp only [spareCopy_phase, offsetVector_zero, nominalOrigin_spareCopy_eq I hI,
      copyOrientation_spareCopy, add_zero]
  rw [hp, meshPoint_worldKey_period, R418.toPlane_add, smul_add, map_add, toPlane_spareOrigin I hI o,
    map_smul, abFrame_directionB_geometry, abFrame_periods_vec]
  simp [Pi.single_eq_of_ne (transverse_ne_self o), Pi.single_eq_of_ne (transverse_ne_self o).symm]

/-- The mesh point of the label of marked cut `k` of wall `j`: `(j − i', φ_j/m + k)`. -/
theorem meshPoint_wallLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' j k : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (ω : I.Ω) :
    Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
        (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0) ω) =
      ((j : ℝ) - i',
        ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω :
          ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) + k) := by
  have hn : (I.n : ℝ) ≠ 0 := by
    have := I.n.pos
    positivity
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  set a := Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω
    with ha
  have hp : phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o),
      Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0) ω =
      toPlane (j • I.periods o + ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o +
        k • Recipes.Primary.wallPeriod I o) := by
    unfold phasedNominalPoint Gauges.displacement
    rw [← ha, wallDisplacement_eq I kind o _ j h a, copyOrientation_wallCopy]
    rfl
  have hB : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (Recipes.Primary.phaseStep I o)) =
      (1 / ((I.plan.phaseSize : ℕ) : ℝ)) • Pi.single (Gauges.transverse o) 1 := by
    rw [Recipes.Primary.toPlane_phaseStep I o h, smul_smul, map_smul, abFrame_directionB_geometry]
    congr 1
    field_simp
  have hW : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (Recipes.Primary.wallPeriod I o)) =
      Pi.single (Gauges.transverse o) 1 := by
    rw [Recipes.Primary.toPlane_wallPeriod, smul_smul, map_smul, abFrame_directionB_geometry,
      show 1 / (I.n : ℝ) * (I.n : ℝ) = 1 by field_simp, one_smul]
  have hvec : abFrame I.plan.g ((1 / (I.n : ℝ)) • toPlane (j • I.periods o +
      ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o + k • Recipes.Primary.wallPeriod I o)) =
      (j : ℝ) • Pi.single o 1 + ((((a : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ)) + k) •
        Pi.single (Gauges.transverse o) 1 := by
    have e1 : (1 / (I.n : ℝ)) • toPlane (j • I.periods o +
        ((a : ℕ) : ℤ) • Recipes.Primary.phaseStep I o + k • Recipes.Primary.wallPeriod I o) =
        (1 / (I.n : ℝ)) • toPlane (j • I.periods o) +
          ((a : ℕ) : ℝ) • ((1 / (I.n : ℝ)) • toPlane (Recipes.Primary.phaseStep I o)) +
          (k : ℝ) • ((1 / (I.n : ℝ)) • toPlane (Recipes.Primary.wallPeriod I o)) := by
      rw [R418.toPlane_add, R418.toPlane_add, R418.toPlane_zsmul (((a : ℕ) : ℤ)),
        R418.toPlane_zsmul k]
      push_cast
      module
    rw [e1, map_add, map_add, map_smul (abFrame I.plan.g) ((a : ℕ) : ℝ),
      map_smul (abFrame I.plan.g) (k : ℝ), abFrame_periods_vec, hB, hW]
    module
  rw [hp, meshPoint_worldKey_period, hvec]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (transverse_ne_self o), Pi.single_eq_of_ne (transverse_ne_self o).symm,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

/-- The label of marked cut `j` of a road with mesh height `h` at column `j`, and the label of
marked cut `⌊h⌋` of wall `j`, are phased neighbours in every mesh at every sample. -/
theorem wall_neighbours (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' j : ℤ)
    (h : Recipes.Primary.PhaseExact I o) (c : RoadCopy I.periods I.plan.phaseSize) (hgt : ℝ)
    (hc : ∀ ω, Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
      (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), c, j, 0) ω) =
        ((j : ℝ) - i', hgt))
    (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    |(phasedRegistration I a (Gauges.worldKey kind o (i' • I.periods o), c, j, 0) ω).1 -
        (phasedRegistration I a (Gauges.worldKey kind o (i' • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, ⌊hgt⌋, 0) ω).1| +
      |(phasedRegistration I a (Gauges.worldKey kind o (i' • I.periods o), c, j, 0) ω).2 -
        (phasedRegistration I a (Gauges.worldKey kind o (i' • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, ⌊hgt⌋, 0) ω).2| ≤ 1 := by
  unfold phasedRegistration
  refine registration_neighbours (Gauges.phaseFraction I a) ?_ ?_
  · change (Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
      (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), c, j, 0) ω)).1 =
      (Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
        (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, ⌊hgt⌋, 0) ω)).1
    rw [hc, meshPoint_wallLabel I kind o i' j _ h]
  · change |(Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
      (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o), c, j, 0) ω)).2 -
      (Gauges.meshPoint I (Gauges.worldKey kind o (i' • I.periods o))
        (phasedNominalPoint I (Gauges.worldKey kind o (i' • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, ⌊hgt⌋, 0) ω)).2| < 1
    rw [hc, meshPoint_wallLabel I kind o i' j _ h]
    dsimp only
    have hm : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
    have hl : ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω :
        ℕ) : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by
      exact_mod_cast (Gauges.phase I
        (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j) ω).2
    have hφ : 0 ≤ ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j)
        ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) ∧
        ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j)
          ω : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) < 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_lt_one hm).mpr hl⟩
    have hf1 := Int.floor_le hgt
    have hf2 := Int.lt_floor_add_one hgt
    rw [abs_lt]
    constructor <;> linarith [hφ.1, hφ.2]

/-! ### The calibration along a road -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The calibration potential along a road, without its linear part: `V_R(t)`. -/
def roadPotential (I : Run P p S) (e : Config) (R : ParametrizedWalk) (t : ℝ) : ℝ :=
  Roads.occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f) e R t -
    I.f.h (walkPoint R t)

/-- The signed calibration defect of a road between two parameters. -/
def roadDefect (I : Run P p S) (e : Config) (R : ParametrizedWalk) (u t : ℝ) : ℝ :=
  P2.rawOccurrenceCost I.f.h e R u t -
    (roadPotential hPF hp hMoment hμ I e R t - roadPotential hPF hp hMoment hμ I e R u)

theorem roadDefect_eq_intervalDefect (I : Run P p S) (e : Config) (R : ParametrizedWalk)
    {u t : ℝ} (hut : u ≤ t) :
    roadDefect hPF hp hMoment hμ I e R u t =
      Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) e R u t := by
  unfold roadDefect roadPotential Roads.intervalDefect
  rw [P2.rawOccurrenceCost_eq _ _ _ hut, map_sub]
  ring

theorem potential_label (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (k : ℤ) (ω : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I (w, c, k, 0) ω =
      roadPotential hPF hp hMoment hμ I (Gauges.environment I w ω) (Gauges.road I w c ω)
        (cutParameter (Gauges.road I w c ω) k) :=
  potential_cut hPF hp hMoment hμ I w c k ω

/-- At a vertex occurrence the road potential depends only on the vertex. -/
theorem roadPotential_int (I : Run P p S) (e : Config) (R : ParametrizedWalk) (n : ℤ) :
    roadPotential hPF hp hMoment hμ I e R n =
      Gauges.calibration hPF hp hMoment hμ I.f e 0 (R.1.1 n) - I.f.h (toPlane (R.1.1 n)) := by
  unfold roadPotential Roads.occurrencePotential
  rw [Roads.interpolateSequence_int, Roads.walkPoint_int]

/-- found:eq-interpolation-error: the interpolated gauge at `u`, in the period
`k = ⌊clock u⌋`, is the label error `g_k − V_k` plus the road potential at `u`, the defect from
the marked cut `k` to `u` and a fraction of the corrected period `k`. -/
theorem interpolatedGauge_eq (I : Run P p S) (e : Config) (R : ParametrizedWalk) (g Vl : ℤ → ℝ)
    (hVl : ∀ k, Vl k = roadPotential hPF hp hMoment hμ I e R (cutParameter R k)) (u : ℝ) :
    P2.interpolatedGauge I.f.h e R g u =
      (g ⌊R.1.2 u⌋ - Vl ⌊R.1.2 u⌋) + roadPotential hPF hp hMoment hμ I e R u +
        roadDefect hPF hp hMoment hμ I e R (cutParameter R ⌊R.1.2 u⌋) u -
        (R.1.2 u - ⌊R.1.2 u⌋) * P2.correctedPeriod I.f.h e R g ⌊R.1.2 u⌋ := by
  unfold P2.interpolatedGauge P2.gaugeInPeriod roadDefect
  rw [hVl]
  ring

theorem cut_floor_le (R : ParametrizedWalk) (u : ℝ) :
    cutParameter R (⌊R.1.2 u⌋ : ℝ) ≤ u :=
  (P1.cutParameter_le_iff R _ u).mpr (Int.floor_le _)

theorem le_cut_floor_succ (R : ParametrizedWalk) (u : ℝ) :
    u ≤ cutParameter R ((⌊R.1.2 u⌋ : ℝ) + 1) :=
  le_of_lt ((P1.lt_cutParameter_iff R _ u).mpr (Int.lt_floor_add_one _))

/-- On the domination event the defect from the marked cut before `u` to `u` lies between `0`
and the defect of the whole period. -/
theorem roadDefect_cut_bounds (I : Run P p S) (e : Config) (R : ParametrizedWalk) (u : ℝ)
    (hdom : ∀ a b : ℝ, a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) e R a b) :
    0 ≤ roadDefect hPF hp hMoment hμ I e R (cutParameter R ⌊R.1.2 u⌋) u ∧
      roadDefect hPF hp hMoment hμ I e R (cutParameter R ⌊R.1.2 u⌋) u ≤
        Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f) e R
          (cutParameter R ⌊R.1.2 u⌋) (cutParameter R ((⌊R.1.2 u⌋ : ℝ) + 1)) := by
  have h1 := cut_floor_le R u
  have h2 := le_cut_floor_succ R u
  rw [roadDefect_eq_intervalDefect hPF hp hMoment hμ I e R h1]
  refine ⟨hdom _ _ h1, ?_⟩
  rw [← Roads.intervalDefect_add _ _ _ h1 h2]
  linarith [hdom _ _ h2]

/-- The calibration's domination holds almost surely in every world environment. -/
theorem ae_defect_nonneg (I : Run P p S) (w : WorldKey) :
    ∀ᵐ ω ∂I.Q F, ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I w ω) R a b :=
  (Recipes.Integrator.measurePreserving_environment hPF I w).quasiMeasurePreserving.ae
    (Roads.ae_all_intervalDefect_nonneg (Gauges.calibration_spec hPF hp hMoment hμ I.f))

end Gauged

/-! ### Small inequalities -/

theorem abs_chain_le {a0 a1 a2 a3 a4 x y : ℝ} (hx : x = a0 ∨ x = a1)
    (hy : y = a2 ∨ y = a3 ∨ y = a4) :
    |x - y| ≤ |a1 - a0| + |a2 - a1| + |a3 - a2| + |a4 - a3| := by
  rcases hx with hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy, abs_le] <;> constructor <;>
    linarith [le_abs_self (a1 - a0), neg_abs_le (a1 - a0), le_abs_self (a2 - a1),
      neg_abs_le (a2 - a1), le_abs_self (a3 - a2), neg_abs_le (a3 - a2), le_abs_self (a4 - a3),
      neg_abs_le (a4 - a3)]

theorem abs_fract_mul_le (x c : ℝ) : |(x - ⌊x⌋) * c| ≤ |c| := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [Int.lt_floor_add_one x])

theorem floor_mem_two {x : ℝ} {i : ℤ} (h1 : (i : ℝ) - 1 ≤ x) (h2 : x < (i : ℝ) + 1) :
    ⌊x⌋ = i - 1 ∨ ⌊x⌋ = i := by
  have a : i - 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; exact h1)
  have b : ⌊x⌋ < i + 1 := Int.floor_lt.mpr (by push_cast; exact h2)
  omega

theorem floor_mem_three {x : ℝ} (h1 : -2 ≤ x) (h2 : x < 1) :
    ⌊x⌋ = 0 ∨ ⌊x⌋ = -1 ∨ ⌊x⌋ = -2 := by
  have a : -2 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; exact h1)
  have b : ⌊x⌋ < 1 := Int.floor_lt.mpr (by push_cast; exact h2)
  omega

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
