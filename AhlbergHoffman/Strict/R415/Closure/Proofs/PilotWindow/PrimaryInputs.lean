/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.TubeReads
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.RouteLabels
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeLocality
import Mathlib.Tactic

/-! # Tube to primary window inputs

In the comparison frame of the primary world, wall `j` starts at `(j, φ_j)` with `φ_j ∈ [0, 1)`
(`comparisonFrame_wallPhaseOrigin'`), its phase is stored at `(j, 0)`, and the gauge at mark `k`
reads cells within `R + 4` of the registration `(j, k)` and the phases of the walls `j` and
`j + 4R + d`, `|d| ≤ 1` (see `GaugeLocality`; `R` the phased radius). The slot box of slot `i`
has comparison coordinates in `[i − 3, i + 4] × [−4, 5]`, and the baseline window `[s₀ − 3, s₁ + 3]`
reads within `22` of the axis. So for walls and slots within `K` of `[a, b]` every input lies in
the world tube of radius `K + 5R + 100`, and the primary inputs agree (`primaryInputs_of_tube`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
  (comparisonFrame comparisonFrame_direction comparisonFrame_transverse comparisonFrame_scaled_period
    comparisonFrame_scaled_transverse comparisonFrame_scaled_smul direction inputRoad wallPhaseOrigin)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem comparison_wallOrigin (I : Run P p S) (o : Fin 2) (c : ℤ) :
    comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (c • I.periods o)) =
      (c : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) := by
  rw [R418.toPlane_zsmul, comparisonFrame_scaled_smul, comparisonFrame_scaled_period]

/-- The phase coordinate of wall `c` of a world started at `0` lies at `(c, 0)`. -/
theorem phaseKey_wall_mem (I : Run P p S) (kind : WorldKind) (o : Fin 2) {L a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hL : K ≤ L) (c : ℤ) (hc0 : a - K ≤ c) (hc1 : (c : ℝ) ≤ b + K) :
    Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I (Gauges.worldKey kind o 0) c)) ∈
      Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
        (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hloc : Gauges.primitiveLocation I (Access.phaseCoord I (Gauges.phaseKey I
      (Gauges.wallCopy I (Gauges.worldKey kind o 0) c))) = toPlane (c • I.periods o) := by
    change toPlane (Gauges.copyOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o 0) c)) = _
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.copyOrigin_wallCopy, Gauges.orientation_worldKey]
  have hcf := comparison_wallOrigin I o c
  refine mem_worldTube_of_comparison I o _ hab hK (K' := 0) ?_ ?_ ?_ (by linarith)
  · rw [hloc, hcf, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; exact hc0
  · rw [hloc, hcf, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; exact hc1
  · rw [hloc, hcf, Pi.smul_apply, Pi.single_eq_of_ne h10, smul_eq_mul, mul_zero, abs_zero]

/-- The registration of the marked label `(w, wall j, k, 0)` in the mesh at phase `0` is `(j, k)`. -/
theorem registration_mark (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2) (j k : ℤ) :
    Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
      (Gauges.worldKey kind o 0, Gauges.wallCopy I (Gauges.worldKey kind o 0) j, k, 0) = (j, k) := by
  have hPE : Recipes.Primary.PhaseExact I o := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have h := PilotCommon.registration_wallLabel I kind o 0 ⟨0, I.plan.phaseSize.pos⟩ j k hPE
  simp only [zero_smul, sub_zero] at h
  rw [h]
  have hf : Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
    simp [Gauges.phaseFraction]
  rw [hf, sub_zero, PilotCommon.ceil_intCast_sub_half]

/-- The cell of a primitive in a world started at `0`, at phase `0`. -/
theorem cell_zero (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : I.Coord) :
    Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i =
      (⌊comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 0⌋,
        ⌊comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I i) 1⌋) := by
  have hf : Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
    simp [Gauges.phaseFraction]
  simp only [Gauges.cell, Recipes.Integrator.LinkCoding.MomentEstimates.comparisonFrame_meshPoint, hf,
    sub_zero]

theorem floor_bounds {x : ℝ} {c : ℤ} {r : ℕ} (h : |⌊x⌋ - c| ≤ (r : ℤ)) :
    (c : ℝ) - r ≤ x ∧ x ≤ (c : ℝ) + r + 1 := by
  have h1 := abs_le.mp h
  have hl : ((c - r : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (by omega : c - r ≤ ⌊x⌋)
  have hu : (⌊x⌋ : ℝ) ≤ ((c + r : ℤ) : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ ≤ c + r)
  push_cast at hl hu
  exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

omit [IsProbabilityMeasure F] in
/-- **The phased support of a marked wall gauge lies in the world tube.** -/
theorem gaugeSupport_mem (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    {L a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 60 ≤ L)
    (j k : ℤ) (hj0 : a - K ≤ j) (hj1 : (j : ℝ) ≤ b + K) (hk : k ∈ Icc (-4 : ℤ) 4) (i : I.Coord)
    (hi : i ∈ Closure.phasedSupport I
      (Gauges.worldKey kind o 0, Gauges.wallCopy I (Gauges.worldKey kind o 0) j, k, 0)) :
    i ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  have hreg := registration_mark I hI kind o j k
  have hk' : (-4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 4 := ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  rcases hi with hsp | hph
  · have hbox := PilotPorts.phasedSpatialSupport_subset_box I _ hsp
    change Gauges.cell I (Gauges.worldKey kind o 0) ⟨0, I.plan.phaseSize.pos⟩ i ∈
      Fields.square (phasedRadius I + 4) (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
        (Gauges.worldKey kind o 0, Gauges.wallCopy I (Gauges.worldKey kind o 0) j, k, 0)) at hbox
    rw [hreg, cell_zero] at hbox
    obtain ⟨h1, h2⟩ := hbox
    have hx := floor_bounds (r := phasedRadius I + 4) (by exact_mod_cast h1)
    have hy := floor_bounds (r := phasedRadius I + 4) (by exact_mod_cast h2)
    push_cast at hx hy
    refine mem_worldTube_of_comparison I o _ hab (K := K + phasedRadius I + 5)
      (K' := phasedRadius I + 9) (by linarith) ?_ ?_ ?_ (by linarith)
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  · obtain ⟨k', hk'', rfl⟩ := hph
    rw [Finset.mem_coe, Closure.phasedPhaseKeys, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image] at hk''
    rcases hk'' with rfl | ⟨d, hd, rfl⟩
    · exact phaseKey_wall_mem I kind o hab hK (by linarith) j hj0 hj1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have hd' : -1 ≤ d ∧ d ≤ 1 := by omega
      have hreg1 : (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
          (Gauges.worldKey kind o 0, Gauges.wallCopy I (Gauges.worldKey kind o 0) j, k, 0)).1 = j := by
        rw [hreg]
      change Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I (Gauges.worldKey kind o 0)
        ((Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
          (Gauges.worldKey kind o 0, Gauges.wallCopy I (Gauges.worldKey kind o 0) j, k, 0)).1 +
          4 * (phasedRadius I : ℤ) + Gauges.absoluteStartColumn I (Gauges.worldKey kind o 0) + d))) ∈ _
      rw [hreg1, Gauges.absoluteStartColumn_worldKey_zero, add_zero]
      have hdR : (-1 : ℝ) ≤ d ∧ (d : ℝ) ≤ 1 := ⟨by exact_mod_cast hd'.1, by exact_mod_cast hd'.2⟩
      refine phaseKey_wall_mem I kind o hab (K := K + 4 * phasedRadius I + 1) (by linarith)
        (by linarith) _ ?_ ?_
      · push_cast; linarith
      · push_cast; linarith

/-- **The inputs of a wall near the window agree.** -/
theorem wallInputs_of_tube (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    {L a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 60 ≤ L)
    (j : ℤ) (hj0 : a - K ≤ j) (hj1 : (j : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    Output.WallInputsAgree hPF hp hMoment hμ I (Gauges.worldKey kind o 0) j ω ω' := by
  have hdiv := hI.local_side.divisible
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set w := Gauges.worldKey kind o 0 with hw
  have hph : Gauges.phase I (Gauges.wallCopy I w j) ω = Gauges.phase I (Gauges.wallCopy I w j) ω' :=
    PilotPorts.phase_eq_of_key I _ ω ω'
      (h _ (phaseKey_wall_mem I kind o hab hK (by linarith) j hj0 hj1))
  refine ⟨?_, ?_, ?_⟩
  · unfold Links.wall Gauges.road
    rw [hph]
    set b' := Gauges.phase I (Gauges.wallCopy I w j) ω'
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.roadAtPhase_wall_eq I kind o j b']
    have hz := PilotGeometry.comparisonFrame_wallPhaseOrigin' I hdiv kind o j b'
    have hφ := Gauges.phaseFraction_mem_Ico I b'
    refine windowAgree_of_shift (road_windowShift_of_tube I hI o (Gauges.transverse o)
      (Gauges.retained I w) w (Gauges.seedCopy I (Gauges.wallCopy I w j) (wallPhaseOrigin I w j b'))
      (wallPhaseOrigin I w j b') (K := K) (K' := 4) hab (by norm_num : (-3 : ℝ) < 3) hK
      (by linarith) ?_ ?_ ω ω' h)
    · intro t _
      rw [hz, comparisonFrame_transverse]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne h01, mul_one, mul_zero, add_zero]
      exact ⟨hj0, hj1⟩
    · intro t ht
      rw [hz, comparisonFrame_transverse]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne h10, mul_one, mul_zero, zero_add]
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, hφ.1, hφ.2]
  · unfold wallHeight Gauges.displacement
    rw [hph]
  · intro k hk
    exact PilotPorts.phasedGauge_dependsOn hPF hp hMoment hμ I hdiv _ ω ω'
      (fun i hi => h i (gaugeSupport_mem I hI kind o hab hK hL j k hj0 hj1 hk i hi))

/-- **The edges of a slot box near the window lie in the world tube.** -/
theorem slotBox_mem (I : Run P p S) (kind : WorldKind) (o : Fin 2) {L a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 10 ≤ L) (i : ℤ) (hi0 : a - K ≤ i)
    (hi1 : (i : ℝ) ≤ b + K) (T : Set Edge) (w' : WorldKey) (e : Edge)
    (he : e ∈ slotBox I (Gauges.worldKey kind o 0) i) :
    World.environmentCoordinate T w' e ∈
      Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
        (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have hs0 := PilotGeometry.s_pos' I
  have hs1 := PilotGeometry.s_lt_quarter' I
  have hsp : 0 < 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  obtain ⟨x, y, hxy⟩ := exists_edge_rep e
  have hmesh (z : Plane) : PilotGeometry.mesh I (Gauges.worldKey kind o 0) z =
      comparisonFrame I o ((1 / (I.n : ℝ)) • z) := by
    simp only [PilotGeometry.mesh, Gauges.origin_worldKey, Gauges.orientation_worldKey,
      PilotGeometry.toPlane_zero, sub_zero]
  have hb := he x y hxy
  simp only [PilotGeometry.coordinates_eq_mesh, hmesh, Links.columnCoordinate_worldKey_zero,
    wallSpacing, Set.mem_Icc] at hb
  obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, ⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩ := hb
  set Xx := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane x) 0
  set Yx := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane x) 1
  set Xy := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane y) 0
  set Yy := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane y) 1
  have hX1 : (i : ℝ) - 3 ≤ Xx := by nlinarith
  have hX2 : Xx ≤ (i : ℝ) + 4 := by nlinarith
  have hX3 : (i : ℝ) - 3 ≤ Xy := by nlinarith
  have hX4 : Xy ≤ (i : ℝ) + 4 := by nlinarith
  have hsX1 : (I.plan.g.s : ℝ) * ((i : ℝ) - 3) ≤ (I.plan.g.s : ℝ) * Xx :=
    mul_le_mul_of_nonneg_left hX1 hs0.le
  have hsX2 : (I.plan.g.s : ℝ) * Xx ≤ (I.plan.g.s : ℝ) * ((i : ℝ) + 4) :=
    mul_le_mul_of_nonneg_left hX2 hs0.le
  have hsX3 : (I.plan.g.s : ℝ) * ((i : ℝ) - 3) ≤ (I.plan.g.s : ℝ) * Xy :=
    mul_le_mul_of_nonneg_left hX3 hs0.le
  have hsX4 : (I.plan.g.s : ℝ) * Xy ≤ (I.plan.g.s : ℝ) * ((i : ℝ) + 4) :=
    mul_le_mul_of_nonneg_left hX4 hs0.le
  have hloc : Gauges.primitiveLocation I (World.environmentCoordinate T w' e) =
      (1 / 2 : ℝ) • (toPlane x + toPlane y) := by
    change Sym2.lift _ e.1 = _
    rw [hxy]
    rfl
  have hlin (c : Fin 2) : comparisonFrame I o ((1 / (I.n : ℝ)) •
      Gauges.primitiveLocation I (World.environmentCoordinate T w' e)) c =
      (comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane x) c +
        comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane y) c) / 2 := by
    rw [hloc]
    have he2 : (1 / (I.n : ℝ)) • ((1 / 2 : ℝ) • (toPlane x + toPlane y)) =
        (1 / 2 : ℝ) • ((1 / (I.n : ℝ)) • toPlane x) + (1 / 2 : ℝ) • ((1 / (I.n : ℝ)) • toPlane y) := by
      module
    rw [he2]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine mem_worldTube_of_comparison I o _ hab (K := K + 4) (K' := 5) (by linarith) ?_ ?_ ?_
    (by linarith)
  · rw [hlin]; linarith
  · rw [hlin]; linarith
  · rw [hlin, abs_le]; constructor <;> nlinarith

/-- **The baseline agrees on the window `[s₀ − 3, s₁ + 3]` up to an index shift.** -/
theorem baseline_window (I : Run P p S) (hI : Side I) (o : Fin 2) {L a b K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hL : K + 50 ≤ L) {s₀ s₁ : ℤ} (hs : s₀ ≤ s₁) (h₀ : a - K ≤ s₀)
    (h₁ : (s₁ : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    ∃ d₀ : ℤ, Output.WindowAgree (baselineRoad I o ω) (baselineRoad I o ω')
      ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [PilotReplacement.baselineRoad_eq_inputRoad, PilotReplacement.baselineRoad_eq_inputRoad]
  have hz : comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (PilotReplacement.baselineShift I o)) =
      0 := by
    rw [PilotReplacement.baselineShift_eq, PilotGeometry.copyOrigin_baselineCopy,
      PilotGeometry.toPlane_zero, smul_zero, map_zero]
  have hs' : (s₀ : ℝ) ≤ s₁ := by exact_mod_cast hs
  refine windowAgree_of_shift (road_windowShift_of_tube I hI o o (Gauges.retained I (baselineKey o))
    (baselineKey o) (Gauges.seedCopy I (baselineCopy I o) (PilotReplacement.baselineShift I o))
    (PilotReplacement.baselineShift I o) (a' := (s₀ : ℝ) - 3) (b' := (s₁ : ℝ) + 3) (K := K + 3)
    (K' := 0) hab (by linarith) (by linarith) (by linarith) ?_ ?_ ω ω' h)
  · intro t ht
    rw [hz, comparisonFrame_direction]
    simp only [Pi.zero_apply, Pi.single_eq_same, mul_one, zero_add]
    constructor <;> linarith [ht.1, ht.2]
  · intro t _
    rw [hz, comparisonFrame_direction]
    simp only [Pi.zero_apply, Pi.single_eq_of_ne h10, mul_zero, add_zero, abs_zero, le_refl]

/-- **Samples agreeing on the world tube agree in the primary inputs of every slot window within
`K` of `[a, b]`.** -/
theorem primaryInputs_of_tube (I : Run P p S) (hI : Side I) (o : Fin 2) {L a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 100 ≤ L) {s₀ s₁ : ℤ}
    (hs : s₀ ≤ s₁) (h₀ : a - K ≤ s₀) (h₁ : (s₁ : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ := by
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  refine ⟨fun j hj => ?_, fun i hi e he => ?_, baseline_window I hI o hab hK (by linarith) hs h₀ h₁
    ω ω' h⟩
  · have hj0 : ((s₀ - 2 : ℤ) : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj1 : (j : ℝ) ≤ ((s₁ + 3 : ℤ) : ℝ) := by exact_mod_cast hj.2
    push_cast at hj0 hj1
    exact wallInputs_of_tube hPF hp hMoment hμ I hI WorldKind.primary o hab (K := K + 3)
      (by linarith) (by linarith) j (by linarith) (by linarith) ω ω' h
  · have hi0 : ((s₀ - 2 : ℤ) : ℝ) ≤ i := by exact_mod_cast hi.1
    have hi1 : (i : ℝ) ≤ ((s₁ + 3 : ℤ) : ℝ) := by exact_mod_cast hi.2
    push_cast at hi0 hi1
    exact h _ (slotBox_mem I WorldKind.primary o hab (K := K + 3) (by linarith) (by linarith) i
      (by linarith) (by linarith) _ _ e he)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
