/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.PrimaryInputs
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionGeometry
import Mathlib.Tactic

/-! # Tube to transition window inputs

The joint world of the transition `(side, i)` starts at `i • period`; its walls are indexed by
absolute columns, so wall `j` starts at `(j, φ_j)` in the absolute comparison frame, exactly as in
the primary world. Mesh coordinates are relative to the start (`mesh_period`), so the registration
of the mark `k` of wall `j` is `(j − i, k)` and the reference walls of the phased gauge are again
`j + 4R + d` (`absoluteStartColumn = i`). The transition box has absolute comparison coordinates
in `[i − 70, i + 70] × [−41, 41]`. With `i ∈ [s₀ − 1, s₁ + 1]` and `j ∈ [i − 70, i + 70]` every input
lies in the world tube of radius `K + 5R + 200` (`transitionInputs_of_tube`).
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

/-- The phase coordinate of wall `c` of any world of orientation `o` lies at `(c, 0)`. -/
theorem phaseKey_wall_mem_gen (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    {L a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : K ≤ L) (c : ℤ) (hc0 : a - K ≤ c)
    (hc1 : (c : ℝ) ≤ b + K) :
    Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I (Gauges.worldKey kind o z) c)) ∈
      Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
        (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hloc : Gauges.primitiveLocation I (Access.phaseCoord I (Gauges.phaseKey I
      (Gauges.wallCopy I (Gauges.worldKey kind o z) c))) = toPlane (c • I.periods o) := by
    change toPlane (Gauges.copyOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) c)) = _
    rw [Recipes.Integrator.LinkCoding.MomentEstimates.copyOrigin_wallCopy, Gauges.orientation_worldKey]
  have hcf := comparison_wallOrigin I o c
  refine mem_worldTube_of_comparison I o _ hab hK (K' := 0) ?_ ?_ ?_ (by linarith)
  · rw [hloc, hcf, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; exact hc0
  · rw [hloc, hcf, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; exact hc1
  · rw [hloc, hcf, Pi.smul_apply, Pi.single_eq_of_ne h10, smul_eq_mul, mul_zero, abs_zero]

theorem comparison_wallPhaseOrigin_gen (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (kind : WorldKind) (o : Fin 2)
    (z : ℤ × ℤ) (j : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) :
    comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane (wallPhaseOrigin I (Gauges.worldKey kind o z) j b)) =
      (j : ℝ) • Pi.single 0 1 + Gauges.phaseFraction I b • Pi.single 1 1 := by
  simp only [wallPhaseOrigin, Recipes.Integrator.LinkCoding.MomentEstimates.nominalOrigin_wallCopy,
    Recipes.Integrator.LinkCoding.MomentEstimates.copyOrientation_wallCopy,
    Gauges.orientation_worldKey, R418.toPlane_add, R418.toPlane_zsmul,
    PilotGeometry.offsetVector_toPlane' I hdiv, smul_add, map_add, comparisonFrame_scaled_smul,
    comparisonFrame_scaled_period, comparisonFrame_scaled_transverse]

/-- Mesh coordinates of a world started at `i' • period`: the absolute ones minus `i'` columns. -/
theorem mesh_period (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) (x : Plane) :
    PilotGeometry.mesh I (Gauges.worldKey kind o (i' • I.periods o)) x =
      comparisonFrame I o ((1 / (I.n : ℝ)) • x) - (i' : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ) := by
  simp only [PilotGeometry.mesh, Gauges.origin_worldKey, Gauges.orientation_worldKey,
    R418.toPlane_zsmul, smul_sub, map_sub]
  rw [comparisonFrame_scaled_smul, comparisonFrame_scaled_period]

theorem registration_mark_gen (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    (i' j k : ℤ) :
    Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
      (Gauges.worldKey kind o (i' • I.periods o),
        Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0) = (j - i', k) := by
  have hPE : Recipes.Primary.PhaseExact I o := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  rw [PilotCommon.registration_wallLabel I kind o i' ⟨0, I.plan.phaseSize.pos⟩ j k hPE]
  have hf : Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
    simp [Gauges.phaseFraction]
  rw [hf, sub_zero, PilotCommon.ceil_intCast_sub_half]

theorem cell_period (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ) (q : I.Coord) :
    Gauges.cell I (Gauges.worldKey kind o (i' • I.periods o)) ⟨0, I.plan.phaseSize.pos⟩ q =
      (⌊comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I q) 0 - i'⌋,
        ⌊comparisonFrame I o ((1 / (I.n : ℝ)) • Gauges.primitiveLocation I q) 1⌋) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf : Gauges.phaseFraction I ⟨0, I.plan.phaseSize.pos⟩ = 0 := by
    simp [Gauges.phaseFraction]
  simp only [Gauges.cell, PilotGeometry.meshPoint_eq_mesh, mesh_period, hf, sub_zero, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne h10, mul_one, mul_zero]

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

omit [IsProbabilityMeasure F] in
/-- The phased support of a marked wall gauge of a world started at `i' • period`. -/
theorem gaugeSupport_mem_gen (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    {L a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 60 ≤ L)
    (j k : ℤ) (hj0 : a - K ≤ j) (hj1 : (j : ℝ) ≤ b + K) (hk : k ∈ Icc (-4 : ℤ) 4) (q : I.Coord)
    (hq : q ∈ Closure.phasedSupport I
      (Gauges.worldKey kind o (i' • I.periods o),
        Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0)) :
    q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  have hreg := registration_mark_gen I hI kind o i' j k
  have hk' : (-4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 4 := ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  rcases hq with hsp | hph
  · have hbox := PilotPorts.phasedSpatialSupport_subset_box I _ hsp
    change Gauges.cell I (Gauges.worldKey kind o (i' • I.periods o)) ⟨0, I.plan.phaseSize.pos⟩ q ∈
      Fields.square (phasedRadius I + 4) (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
        (Gauges.worldKey kind o (i' • I.periods o),
          Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0)) at hbox
    rw [hreg, cell_period] at hbox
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
    · exact phaseKey_wall_mem_gen I kind o _ hab hK (by linarith) j hj0 hj1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have hd' : -1 ≤ d ∧ d ≤ 1 := by omega
      have hreg1 : (Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
          (Gauges.worldKey kind o (i' • I.periods o),
            Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0)).1 = j - i' := by
        rw [hreg]
      change Access.phaseCoord I (Gauges.phaseKey I (Gauges.wallCopy I
        (Gauges.worldKey kind o (i' • I.periods o))
        ((Gauges.registration I ⟨0, I.plan.phaseSize.pos⟩
          (Gauges.worldKey kind o (i' • I.periods o),
            Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, k, 0)).1 +
          4 * (phasedRadius I : ℤ) +
          Gauges.absoluteStartColumn I (Gauges.worldKey kind o (i' • I.periods o)) + d))) ∈ _
      rw [hreg1, PilotCommon.absoluteStartColumn_worldKey]
      have hdR : (-1 : ℝ) ≤ d ∧ (d : ℝ) ≤ 1 := ⟨by exact_mod_cast hd'.1, by exact_mod_cast hd'.2⟩
      refine phaseKey_wall_mem_gen I kind o _ hab (K := K + 4 * phasedRadius I + 1) (by linarith)
        (by linarith) _ ?_ ?_
      · push_cast; linarith
      · push_cast; linarith

/-- **The inputs of a wall of a world started at `i' • period` agree near the window.** -/
theorem wallInputs_of_tube_gen (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    (i' : ℤ) {L a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hL : K + 5 * (phasedRadius I : ℝ) + 60 ≤ L) (j : ℤ) (hj0 : a - K ≤ j)
    (hj1 : (j : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    Output.WallInputsAgree hPF hp hMoment hμ I (Gauges.worldKey kind o (i' • I.periods o)) j ω ω' := by
  have hdiv := hI.local_side.divisible
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set w := Gauges.worldKey kind o (i' • I.periods o) with hw
  have hph : Gauges.phase I (Gauges.wallCopy I w j) ω = Gauges.phase I (Gauges.wallCopy I w j) ω' :=
    PilotPorts.phase_eq_of_key I _ ω ω'
      (h _ (phaseKey_wall_mem_gen I kind o _ hab hK (by linarith) j hj0 hj1))
  refine ⟨?_, ?_, ?_⟩
  · unfold Links.wall Gauges.road
    rw [hph]
    set b' := Gauges.phase I (Gauges.wallCopy I w j) ω'
    rw [PilotReplacement.roadAtPhase_wall_eq' I kind o _ j b']
    have hz := comparison_wallPhaseOrigin_gen I hdiv kind o (i' • I.periods o) j b'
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
      (fun q hq => h q (gaugeSupport_mem_gen I hI kind o i' hab hK hL j k hj0 hj1 hk q hq))

/-- **The edges of a transition box near the window lie in the world tube.** -/
theorem transitionBox_mem (I : Run P p S) (o side : Fin 2) {L a b K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hL : K + 120 ≤ L) (i : ℤ) (hi0 : a - K ≤ i) (hi1 : (i : ℝ) ≤ b + K)
    (T : Set Edge) (w' : WorldKey) (e : Edge) (he : e ∈ transitionBox I o side i) :
    World.environmentCoordinate T w' e ∈
      Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
        (Recipes.Output.outputDirection I.plan.g o) L a b := by
  have hs0 := PilotGeometry.s_pos' I
  have hs1 := PilotGeometry.s_lt_quarter' I
  have hsp : 0 < 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain ⟨x, y, hxy⟩ := exists_edge_rep e
  have hb := he x y hxy
  rw [PilotReplacement.transitionKey_eq] at hb
  simp only [PilotGeometry.coordinates_eq_mesh, mesh_period, wallSpacing, Set.mem_Icc,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne h10, mul_one,
    mul_zero, sub_zero] at hb
  obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, ⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩ := hb
  set Xx := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane x) 0
  set Yx := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane x) 1
  set Xy := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane y) 0
  set Yy := comparisonFrame I o ((1 / (I.n : ℝ)) • toPlane y) 1
  have hX1 : (i : ℝ) - 70 ≤ Xx := by nlinarith
  have hX2 : Xx ≤ (i : ℝ) + 70 := by nlinarith
  have hX3 : (i : ℝ) - 70 ≤ Xy := by nlinarith
  have hX4 : Xy ≤ (i : ℝ) + 70 := by nlinarith
  have hsX1 : (I.plan.g.s : ℝ) * (-70) ≤ (I.plan.g.s : ℝ) * (Xx - i) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hsX2 : (I.plan.g.s : ℝ) * (Xx - i) ≤ (I.plan.g.s : ℝ) * 70 :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hsX3 : (I.plan.g.s : ℝ) * (-70) ≤ (I.plan.g.s : ℝ) * (Xy - i) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hsX4 : (I.plan.g.s : ℝ) * (Xy - i) ≤ (I.plan.g.s : ℝ) * 70 :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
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
  refine mem_worldTube_of_comparison I o _ hab (K := K + 70) (K' := 45) (by linarith) ?_ ?_ ?_
    (by linarith)
  · rw [hlin]; linarith
  · rw [hlin]; linarith
  · rw [hlin, abs_le]; constructor <;> nlinarith

/-- **Samples agreeing on the world tube agree in the transition inputs of every slot window
within `K` of `[a, b]`.** -/
theorem transitionInputs_of_tube (I : Run P p S) (hI : Side I) (o : Fin 2) {L a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hL : K + 5 * (phasedRadius I : ℝ) + 200 ≤ L) {s₀ s₁ : ℤ}
    (h₀ : a - K ≤ s₀) (h₁ : (s₁ : ℝ) ≤ b + K) (ω ω' : I.Ω)
    (h : ∀ q ∈ Recipes.Output.worldTube I.U I.periods I.plan.phaseSize I.n I.plan.g.frame
      (Recipes.Output.outputDirection I.plan.g o) L a b, ω q = ω' q) :
    Output.TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁ := by
  have hR0 : (0 : ℝ) ≤ phasedRadius I := Nat.cast_nonneg _
  refine ⟨fun side i hi j hj => ?_, fun side i hi e he => ?_⟩
  · have hi0 : ((s₀ - 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast hi.1
    have hi1 : (i : ℝ) ≤ ((s₁ + 1 : ℤ) : ℝ) := by exact_mod_cast hi.2
    have hj0 : ((i - 70 : ℤ) : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj1 : (j : ℝ) ≤ ((i + 70 : ℤ) : ℝ) := by exact_mod_cast hj.2
    push_cast at hi0 hi1 hj0 hj1
    rw [PilotReplacement.transitionKey_eq]
    exact wallInputs_of_tube_gen hPF hp hMoment hμ I hI _ o i hab (K := K + 71) (by linarith)
      (by linarith) j (by linarith) (by linarith) ω ω' h
  · have hi0 : ((s₀ - 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast hi.1
    have hi1 : (i : ℝ) ≤ ((s₁ + 1 : ℤ) : ℝ) := by exact_mod_cast hi.2
    push_cast at hi0 hi1
    exact h _ (transitionBox_mem I o side hab (K := K + 1) (by linarith) (by linarith) i
      (by linarith) (by linarith) _ _ e he)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
