/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.TransitionInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGauge
import Mathlib.Tactic

/-! # Tube to spare window inputs

The spare road starts at `(X₀, 10 s)` with `X₀ ∈ [0, 1)` in the comparison frame (`transCoord_spareOrigin`, `slabCoord_spareOrigin`), so its window `[s₀ − 70, s₁ + 70]`
reads within `22` of `(X₀ + t, 10 s)`. The spare gauge at `k` reads (`spareGauge_congr`)
only the cells of its conditioning windows, within `R` of the registration `(⌈X₀ + k − 1/2⌉, ·)`,
and the phase of its reference wall `⌈X₀ + k − 1/2⌉ + 4R`; it does not read the spare copy's own
phase (a spare copy has phase `0`), which the over-approximate support of `GaugeLocality` would include at
column `0`. So every spare input of a slot window within `K` of `[a, b]` lies in the world tube of
radius `K + 5R + 200` (`spareInputs_of_tube`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame comparisonFrame_direction comparisonFrame_transverse comparisonFrame_scaled_period
    comparisonFrame_scaled_transverse comparisonFrame_scaled_smul direction inputRoad)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem spareShift_comparison (I : Run P p S) (hI : Side I) (o : Fin 2) :
    comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 0 ∈ Ico 0 1 ∧
      comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 1 =
        10 * (I.plan.g.s : ℝ) := by
  rw [PilotReplacement.spareShift_eq]
  exact ⟨PilotReplacement.slabCoord_spareOrigin I o, PilotGeometry.transCoord_spareOrigin I hI o⟩

/-- The cell of a primitive in a world started at `0`, at any phase. -/
theorem cell_gen (I : Run P p S) (kind : WorldKind) (o : Fin 2) (a : Fin (I.plan.phaseSize : ℕ))
    (q : I.Coord) :
    Gauges.cell I (Gauges.worldKey kind o 0) a q =
      (⌊comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I q) 0⌋,
        ⌊comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I q) 1 -
          Gauges.phaseFraction I a⌋) := by
  simp only [Gauges.cell, Recipes.Integrator.LinkCoding.MomentEstimates.comparisonFrame_meshPoint]

/-- The phased registration of the spare label `k`: within `3/2` columns of `k`, and its row
plus the mesh offset within `[−1/2, 3)`. -/
theorem spareRegistration_bounds (I : Run P p S) (hI : Side I) (o : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (ω : I.Ω) :
    (k : ℝ) - 1 ≤ (phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω).1 ∧
      ((phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω).1 : ℝ) ≤ k + 2 ∧
      (-1 : ℝ) ≤ (phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω).2 +
        Gauges.phaseFraction I a ∧
      ((phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω).2 : ℝ) +
        Gauges.phaseFraction I a ≤ 3 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨⟨hx0, hx1⟩, hy⟩ := spareShift_comparison I hI o
  have hs0 := PilotGeometry.s_pos' I
  have hs1 := PilotGeometry.s_lt_quarter' I
  have hpt : Gauges.meshPoint I (spareComparisonKey o)
      (phasedNominalPoint I (spareComparisonKey o, spareCopy I o, k, 0) ω) =
      (comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 0 + k,
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 1) := by
    rw [spareComparisonKey, Recipes.Integrator.LinkCoding.MomentEstimates.comparisonFrame_meshPoint]
    simp only [phasedNominalPoint, PilotReplacement.displacement_spareCopy,
      PilotReplacement.copyOrientation_spareCopy, ← PilotReplacement.spareShift_eq,
      R418.toPlane_add, R418.toPlane_zsmul, smul_add, map_add, comparisonFrame_scaled_smul,
      comparisonFrame_scaled_period, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h10, mul_one, mul_zero, add_zero]
  have hreg : phasedRegistration I a (spareComparisonKey o, spareCopy I o, k, 0) ω =
      (⌈comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 0 + k -
          1 / 2⌉,
        ⌈comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 1 -
          Gauges.phaseFraction I a - 1 / 2⌉) := by
    simp only [phasedRegistration, labelWorld, hpt]
  rw [hreg]
  set X₀ := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 0
  set Y₀ := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.spareShift I o)) 1
  have hφ := Gauges.phaseFraction_mem_Ico I a
  have c1 := Int.le_ceil (X₀ + k - 1 / 2)
  have c2 := Int.ceil_lt_add_one (X₀ + k - 1 / 2)
  have c3 := Int.le_ceil (Y₀ - Gauges.phaseFraction I a - 1 / 2)
  have c4 := Int.ceil_lt_add_one (Y₀ - Gauges.phaseFraction I a - 1 / 2)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The spare road agrees on the window `[s₀ − 70, s₁ + 70]` up to an index shift.** -/
theorem spare_window (I : Run P p S) (hI : Side I) (o : Fin 2) {L a b K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hL : K + 150 ≤ L) {s₀ s₁ : ℤ} (hs : s₀ ≤ s₁) (h₀ : a - K ≤ s₀)
    (h₁ : (s₁ : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    ∃ d : ℤ, Output.WindowAgree (spareRoad I o ω) (spareRoad I o ω')
      ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hs0 := PilotGeometry.s_pos' I
  have hs1 := PilotGeometry.s_lt_quarter' I
  obtain ⟨⟨hx0, hx1⟩, hy⟩ := spareShift_comparison I hI o
  have hs' : (s₀ : ℝ) ≤ s₁ := by exact_mod_cast hs
  rw [PilotReplacement.spareRoad_eq_inputRoad, PilotReplacement.spareRoad_eq_inputRoad]
  refine windowAgree_of_shift (road_windowShift_of_tube I hI o o (Gauges.retained I (spareKey o))
    (spareKey o) (Gauges.seedCopy I (spareCopy I o) (PilotReplacement.spareShift I o))
    (PilotReplacement.spareShift I o) (a' := (s₀ : ℝ) - 70) (b' := (s₁ : ℝ) + 70) (K := K + 71)
    (K' := 3) hab (by linarith) (by linarith) (by linarith) ?_ ?_ ω ω' h)
  · intro t ht
    rw [comparisonFrame_direction]
    simp only [Pi.single_eq_same, mul_one]
    constructor <;> linarith [ht.1, ht.2]
  · intro t _
    rw [comparisonFrame_direction, hy]
    simp only [Pi.single_eq_of_ne h10, mul_zero, add_zero]
    rw [abs_of_pos (by positivity)]
    linarith

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The spare gauge at a period near the window agrees.** -/
theorem spareGauge_of_tube (I : Run P p S) (hI : Side I) (o : Fin 2) {L a b K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 60 ≤ L) (k : ℤ) (hk0 : a - K ≤ k)
    (hk1 : (k : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    spareGauge hPF hp hMoment hμ I o k ω = spareGauge hPF hp hMoment hμ I o k ω' := by
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  refine PilotReplacement.spareGauge_congr hPF hp hMoment hμ I o k ?_ ?_
  · rintro q - ⟨a', ha'⟩
    refine h q ?_
    have hb := spareRegistration_bounds I hI o a' k ω
    have hφ := Gauges.phaseFraction_mem_Ico I a'
    change Gauges.cell I (Gauges.worldKey WorldKind.spare o 0) a' q ∈ _ at ha'
    rw [cell_gen] at ha'
    obtain ⟨h1, h2⟩ := ha'
    have hx := floor_bounds (r := phasedRadius I) (by exact_mod_cast h1)
    have hy := floor_bounds (r := phasedRadius I) (by exact_mod_cast h2)
    refine mem_worldTube_of_comparison I o _ hab (K := K + phasedRadius I + 3)
      (K' := phasedRadius I + 5) (by linarith) ?_ ?_ ?_ (by linarith)
    · linarith [hb.1]
    · linarith [hb.2.1]
    · rw [abs_le]; constructor <;> linarith [hb.2.2.1, hb.2.2.2]
  · intro a'
    have hb := spareRegistration_bounds I hI o a' k ω
    have habs : Gauges.absoluteStartColumn I (spareComparisonKey o) = 0 :=
      Gauges.absoluteStartColumn_worldKey_zero I WorldKind.spare o
    have hmem := phaseKey_wall_mem I WorldKind.spare o (L := L) hab (K := K + 4 * phasedRadius I + 3)
      (by linarith) (by linarith)
      ((phasedRegistration I a' (spareComparisonKey o, spareCopy I o, k, 0) ω +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
          Gauges.absoluteStartColumn I (spareComparisonKey o))
      (by
        rw [habs, add_zero, Prod.fst_add]
        push_cast
        linarith [hb.1])
      (by
        rw [habs, add_zero, Prod.fst_add]
        push_cast
        linarith [hb.2.1])
    exact h _ hmem

/-- **Samples agreeing on the world tube agree in the spare inputs of every slot window within
`K` of `[a, b]`.** -/
theorem spareInputs_of_tube (I : Run P p S) (hI : Side I) (o : Fin 2) {L a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 200 ≤ L) {s₀ s₁ : ℤ}
    (hs : s₀ ≤ s₁) (h₀ : a - K ≤ s₀) (h₁ : (s₁ : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    Output.SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ := by
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  refine ⟨spare_window I hI o hab hK (by linarith) hs h₀ h₁ ω ω' h, fun k hk => ?_⟩
  have hk0 : ((s₀ - 70 : ℤ) : ℝ) ≤ k := by exact_mod_cast hk.1
  have hk1 : (k : ℝ) ≤ ((s₁ + 70 : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at hk0 hk1
  exact spareGauge_of_tube hPF hp hMoment hμ I hI o hab (K := K + 70) (by linarith) (by linarith) k
    (by linarith) (by linarith) ω ω' h

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
