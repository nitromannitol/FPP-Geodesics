/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.PhasedLinks
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.HorizontalArc
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.UnmarkedWalls
import Mathlib.Tactic

/-! # The phased link sum of an unmarked piece, for the source data

* On the tracking clause of `regular`, every wall of the access world tracks its nominal line
  in the source frame within `s/500` (`trackedWall_of_tracked`). Its displacement has source
  coordinates `(j, φ_j)` (`PilotCorridors.wallDisplacement_frame`).
* The fine choices give the tolerances `Side` (`source_side`): `σ = 1/m ≤ s/(128·10⁴)`
  because `m = 128 s.den (⌈10⁴/s⌉ + 1)`, `ϱ ≤ s/10⁵`, `H = R/2 < K/10`. The chosen frame has
  `g.s = r.s`.
* For the chosen frame the face endpoint has source coordinates within `1/10⁴` of `(1, −s)/(1 − s²)`, so
  every direction of `Uf` lies in the cone `|x₁| ≤ x₀/2` (`half_cone`).
* The band of an unmarked piece holds at its two cuts (`cut_band`). At a wall occurrence in the
  band, the row center's clock is within `s/25 + 2` of the cell's center level (`row_window`).
* `Closure.source_unmarked_link_sum` assembles `phased_unmarked_piece_link`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

section Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem road_wall_eq (I : Run P p S) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    RealizedAccess.road I o ⟨1, j⟩ ω =
      Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω := by
  simp only [RealizedAccess.road, PilotAccess.copy_of_family_eq I o ⟨1, j⟩ rfl, Links.wall]
  rfl

theorem primaryFrame_symm_A (I : Run P p S) (o : Fin 2) :
    (Recipes.Integrator.PieceLinks.primaryFrame I o).symm (Pi.single 0 1) =
      Roads.directionA (Recipes.Primary.geometry I o) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  funext i
  rw [Recipes.Integrator.PieceLinks.primaryFrame_apply]
  fin_cases i
  · simp [PilotCorridors.abFrame_directionA_geometry_self]
  · simp [PilotCorridors.abFrame_directionA_geometry_transverse]

theorem primaryFrame_symm_B (I : Run P p S) (o : Fin 2) :
    (Recipes.Integrator.PieceLinks.primaryFrame I o).symm (Pi.single 1 1) =
      Roads.directionB (Recipes.Primary.geometry I o) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  funext i
  rw [Recipes.Integrator.PieceLinks.primaryFrame_apply]
  fin_cases i
  · simp [PilotPrimary.abFrame_directionB_geometry_self]
  · simp [PilotCorridors.abFrame_directionB_geometry_transverse]

/-- **Every wall of the access world tracks its nominal line in the source frame.** -/
theorem trackedWall_of_tracked (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (j : ℤ) :
    Recipes.Integrator.PieceLinks.TrackedWall (Recipes.Integrator.PieceLinks.primaryFrame I o) I.n j
      (Gauges.phaseFraction I (Gauges.phase I
        (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω))
      ((I.plan.g.s : ℝ) / 500)
      (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω) := by
  intro u
  have h := hT ⟨1, j⟩ u
  rw [road_wall_eq, PilotAccess.copy_of_family_eq I o ⟨1, j⟩ rfl] at h
  simp only [one_ne_zero, ↓reduceIte] at h
  set F := Recipes.Integrator.PieceLinks.primaryFrame I o with hF
  have hB := primaryFrame_symm_B I o
  have hA := primaryFrame_symm_A I o
  have hdir : Recipes.Output.outputDirection I.plan.g (Gauges.transverse o) =
      F.symm (Pi.single 1 1) := by
    rw [ContinuousLinearEquiv.eq_symm_apply]
    exact (sourceFrame_outputDirection I o).2
  have hdisp := PilotCorridors.wallDisplacement_frame I o
    (Recipes.Primary.phaseExact_of_dvd I hdiv o) j
    (Gauges.phase I (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω)
  have hdisp' : (1 / (I.n : ℝ)) • toPlane (Gauges.displacement I
      (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω) =
      (j : ℝ) • F.symm (Pi.single 0 1) + Gauges.phaseFraction I (Gauges.phase I
        (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω) •
          F.symm (Pi.single 1 1) := by
    rw [hA, hB]
    exact hdisp
  have hE : (1 / (I.n : ℝ)) • walkPoint
      (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω) u -
      ((j : ℝ) • F.symm (Pi.single 0 1) + Gauges.phaseFraction I (Gauges.phase I
        (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω) •
          F.symm (Pi.single 1 1) +
        (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω).1.2 u •
          F.symm (Pi.single 1 1)) =
      (1 / (I.n : ℝ)) • (walkPoint (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o)
        j ω) u - toPlane (Gauges.displacement I
          (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω)) -
      (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω).1.2 u •
        Recipes.Output.outputDirection I.plan.g (Gauges.transverse o) := by
    rw [smul_sub, hdisp', hdir]
    abel
  rw [hE]
  have h2 := Recipes.Integrator.PieceLinks.primaryFrame_norm I o
    ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o)
      j ω) u - toPlane (Gauges.displacement I
        (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω)) -
      (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω).1.2 u •
        Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))
  have h' : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint (Links.wall I
      (Recipes.Integrator.PieceLinks.primaryWorld o) j ω) u - toPlane (Gauges.displacement I
        (Gauges.wallCopy I (Recipes.Integrator.PieceLinks.primaryWorld o) j) ω)) -
      (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω).1.2 u •
        Recipes.Output.outputDirection I.plan.g (Gauges.transverse o))‖ ≤
      (I.plan.g.s : ℝ) / 1000 := h
  linarith

/-- The band of an unmarked piece holds at both of its cuts. -/
theorem cut_band (I : Run P p S) (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    {K H ϱ bb : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates
      (Recipes.Integrator.PieceLinks.primaryFrame I o) I.n γ) K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates
      (Recipes.Integrator.PieceLinks.primaryFrame I o) I.n γ) ϱ 0 γ.length Mf)
    (side : Recipes.Integrator.PieceLinks.Side (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
      bb ϱ K H) {U : Set Plane}
    {i : ℕ} (hi : i < N - 1)
    (hm : i ∉ markedSet cuts fp μ U (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb)
    (k : ℕ) (hk : k = i ∨ k = i + 1) :
    |(Links.coordinates I (Recipes.Integrator.PieceLinks.primaryWorld o)
        (toPlane (γ.getVert (cutVisit cuts k)))).2 -
      ((pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i : ℤ) : ℝ) /
        I.plan.phaseSize| ≤ (I.plan.g.s : ℝ) / 50 := by
  have hab : cutVisit cuts i ≤ cutVisit cuts (i + 1) := (cutVisit_lt cuts (by omega)).le
  have ht : (cutVisit cuts k : ℝ) ∈ Icc (cutVisit cuts i : ℝ) (cutVisit cuts (i + 1)) := by
    rcases hk with rfl | rfl
    · exact ⟨le_rfl, by exact_mod_cast hab⟩
    · exact ⟨by exact_mod_cast hab, le_rfl⟩
  have hh := Recipes.Integrator.PieceLinks.unmarked_band cuts fp side.s_pos.le side.sigma_pos
    side.half_mesh side.radius_nonneg hi hm ht
  rw [Geometry.walkCoordinates_natCast] at hh
  rw [Recipes.Integrator.PieceLinks.primary_coordinates]
  change |(I.plan.g.s : ℝ) * Recipes.Integrator.PieceLinks.primaryFrame I o _ 0 +
    Recipes.Integrator.PieceLinks.primaryFrame I o _ 1 -
    ((pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i : ℤ) : ℝ) /
      I.plan.phaseSize| ≤ _
  change |transverse (I.plan.g.s : ℝ) _ - (1 / (I.plan.phaseSize : ℝ)) * _| ≤ _ at hh
  simpa only [transverse, one_div, div_eq_mul_inv, one_mul, mul_comm] using hh.trans side.band

/-- At a wall occurrence in the band, the row center's clock is near the cell's center level. -/
theorem row_window (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {x : ℤ × ℤ} (j a : ℤ)
    (hx : (Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω).1.1 a = x)
    (row : ℝ)
    (hband : |(Links.coordinates I (Recipes.Integrator.PieceLinks.primaryWorld o)
      (toPlane x)).2 - row| ≤ (I.plan.g.s : ℝ) / 50) :
    |(Links.wall I (Recipes.Integrator.PieceLinks.primaryWorld o) j ω).1.2
        (Links.center I (Recipes.Integrator.PieceLinks.primaryWorld o) j row ω) -
      RealizedAccess.centerLevel I o ⟨1, j⟩ (sourceCell I o x) ω| ≤ (I.plan.g.s : ℝ) / 25 + 2 := by
  obtain ⟨-, hclock⟩ := Recipes.Integrator.PieceLinks.primary_wall_bounds I hdiv o ω
    (trackedWall_of_tracked I o hT hdiv)
  have h1 := hclock j row a (by rw [Roads.walkPoint_int, hx]; exact hband)
  have h2 := (occurrence_near I o hT hdiv ⟨1, j⟩ a).2
  rw [road_wall_eq, hx] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Generic

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **The tolerances `Side` for the source fine choices.** -/
theorem source_side (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) :
    Recipes.Integrator.PieceLinks.Side (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
      (fineAt hPF hp hMoment hμ I o).bb (fineAt hPF hp hMoment hμ I o).ϱ
      (fineAt hPF hp hMoment hμ I o).K (fineAt hPF hp hMoment hμ I o).H := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) < I.plan.g.s := by exact_mod_cast I.plan.g.s_pos
  have hgs : (I.plan.g.s : ℝ) = (I.request.s : ℝ) := by exact_mod_cast hpred.1
  have hbb : (fineAt hPF hp hMoment hμ I o).bb = 1 / (I.plan.phaseSize : ℝ) := rfl
  have hϱ : (fineAt hPF hp hMoment hμ I o).ϱ =
      min ((I.request.s : ℝ) / 100000) ((1 / (I.plan.phaseSize : ℝ)) / 1000) := rfl
  have hH : (fineAt hPF hp hMoment hμ I o).H =
      ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) / 2 := rfl
  have hK : (fineAt hPF hp hMoment hμ I o).K =
      100 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := rfl
  have hm : ((I.plan.phaseSize : ℕ) : ℝ) = 128 * (I.request.s.den : ℝ) *
      ((⌈10000 / (I.request.s : ℝ)⌉₊ : ℝ) + 1) := by
    change ((128 * I.request.s.den * (⌈10000 / (I.request.s : ℝ)⌉₊ + 1) : ℕ) : ℝ) = _
    push_cast
    ring
  have hden : (1 : ℝ) ≤ I.request.s.den := by exact_mod_cast I.request.s.den_pos
  have hceil := Nat.le_ceil (10000 / (I.request.s : ℝ))
  have hrs : (0 : ℝ) < I.request.s := by rw [← hgs]; exact hs0
  have hmbig : 1280000 / (I.plan.g.s : ℝ) ≤ ((I.plan.phaseSize : ℕ) : ℝ) := by
    rw [hm, hgs]
    have h1 : 10000 / (I.request.s : ℝ) ≤ (⌈10000 / (I.request.s : ℝ)⌉₊ : ℝ) + 1 := by linarith
    have h2 : 0 ≤ 10000 / (I.request.s : ℝ) := by positivity
    calc 1280000 / (I.request.s : ℝ) = 128 * 1 * (10000 / (I.request.s : ℝ)) := by ring
      _ ≤ 128 * (I.request.s.den : ℝ) * ((⌈10000 / (I.request.s : ℝ)⌉₊ : ℝ) + 1) := by
        gcongr
  have hmpos : (0 : ℝ) < ((I.plan.phaseSize : ℕ) : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
  have hσ : 1 / (I.plan.phaseSize : ℝ) ≤ (I.plan.g.s : ℝ) / 1280000 := by
    rw [div_le_div_iff₀ hmpos (by norm_num)]
    rw [div_le_iff₀ hs0] at hmbig
    linarith
  have hσ0 : (0 : ℝ) < 1 / (I.plan.phaseSize : ℝ) := by positivity
  have hϱs : (fineAt hPF hp hMoment hμ I o).ϱ ≤ (I.plan.g.s : ℝ) / 100000 := by
    rw [hϱ, hgs]; exact min_le_left _ _
  have hϱ0 : 0 ≤ (fineAt hPF hp hMoment hμ I o).ϱ := by
    rw [hϱ]; exact le_min (by positivity) (by positivity)
  have hR0 : (0 : ℝ) ≤ ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hϱ1 : (fineAt hPF hp hMoment hμ I o).ϱ ≤ 1 := by linarith
  refine ⟨hs0, hs, hσ0, ?_, hϱ0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbb]; linarith
  · rw [hbb]
    have hm1 : ((I.plan.g.s : ℝ) + 1) * (fineAt hPF hp hMoment hμ I o).ϱ ≤
        (5 / 4) * ((I.plan.g.s : ℝ) / 100000) :=
      mul_le_mul (by linarith) hϱs hϱ0 (by norm_num)
    linarith
  · have hm1 : (1 - (I.plan.g.s : ℝ) ^ 2) * (fineAt hPF hp hMoment hμ I o).ϱ ≤
        1 * ((I.plan.g.s : ℝ) / 100000) :=
      mul_le_mul (by nlinarith) hϱs hϱ0 (by norm_num)
    linarith
  · rw [hK]; linarith
  · rw [hK]; linarith
  · rw [hH, hK]; linarith

/-- The face endpoint in source coordinates, with explicit constants. -/
theorem endpoint_source_sharp (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) :
    1 - 1 / 10000 ≤ sourceFrame I o (orientEnd I.f o) 0 ∧
      |sourceFrame I o (orientEnd I.f o) 1| ≤ 3 / 10 := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have hb := sourceFrameBudget_pos I.f
  have hprec := sourceFramePrecision_le hPF hp hMoment hμ I.f I.request
  have hδ : ‖I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o‖ <
      sourceFramePrecision hPF hp hMoment hμ I.f I.request := by
    obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
    · simpa [orientEnd] using hpred.2.1
    · simpa [orientEnd] using hpred.2.2.1
  have hsmall : ‖sourceFrame I o (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)‖ ≤
      1 / 10000 := by
    refine (norm_sourceFrame_le hPF hp hMoment hμ I hpred o _).trans ?_
    have h1 : sourceFrameBudget I.f * ‖I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o‖ ≤
        sourceFrameBudget I.f * sourceFramePrecision hPF hp hMoment hμ I.f I.request :=
      mul_le_mul_of_nonneg_left hδ.le hb.le
    have h2 : sourceFrameBudget I.f * sourceFramePrecision hPF hp hMoment hμ I.f I.request ≤
        sourceFrameBudget I.f * (1 / (10000 * (sourceFrameBudget I.f + 1) ^ 6)) :=
      mul_le_mul_of_nonneg_left hprec hb.le
    have h3 : sourceFrameBudget I.f * (1 / (10000 * (sourceFrameBudget I.f + 1) ^ 6)) ≤
        1 / 10000 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h5 : sourceFrameBudget I.f + 1 ≤ (sourceFrameBudget I.f + 1) ^ 6 :=
        le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    linarith
  have hsplit : orientEnd I.f o = I.plan.g.frame.symm (Pi.single o 1) -
      (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o) := by abel
  obtain ⟨hb0, hb1⟩ := sourceFrame_basis hPF hp hMoment hμ I o
  have hc0 := abs_le.mp ((norm_le_pi_norm (sourceFrame I o
    (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)) 0).trans hsmall)
  have hc1 := abs_le.mp ((norm_le_pi_norm (sourceFrame I o
    (I.plan.g.frame.symm (Pi.single o 1) - orientEnd I.f o)) 1).trans hsmall)
  rw [hsplit, map_sub, Pi.sub_apply, Pi.sub_apply, hb0, hb1]
  have hD : 0 < 1 - (I.plan.g.s : ℝ) ^ 2 := by nlinarith
  have hinv : 1 ≤ 1 / (1 - (I.plan.g.s : ℝ) ^ 2) := by
    rw [le_div_iff₀ hD]; nlinarith
  have hsd : (I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) ≤ 4 / 15 := by
    rw [div_le_iff₀ hD]; nlinarith
  have hsd0 : 0 ≤ (I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) := div_nonneg hs0 hD.le
  have hneg : -(I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2) =
      -((I.plan.g.s : ℝ) / (1 - (I.plan.g.s : ℝ) ^ 2)) := neg_div _ _
  rw [hneg]
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- **Every fine direction lies in the half cone.** -/
theorem half_cone (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I) (o : Fin 2) :
    ∀ x ∈ (fineAt hPF hp hMoment hμ I o).Uf,
      0 ≤ Recipes.Integrator.PieceLinks.primaryFrame I o x 0 ∧
      |Recipes.Integrator.PieceLinks.primaryFrame I o x 1| ≤
        (1 / 2) * Recipes.Integrator.PieceLinks.primaryFrame I o x 0 := by
  intro x hx
  have hb := sourceFrameBudget_pos I.f
  obtain ⟨hA, hB⟩ := endpoint_source_sharp hPF hp hMoment hμ I hpred o
  have hx' : 0 < μ.1 x ∧ ‖(μ.1 x)⁻¹ • x - orientEnd I.f o‖ <
      1 / (100 * (sourceFrameBudget I.f + 1)) := by
    obtain ⟨h1, h2⟩ := hx
    exact ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩
  obtain ⟨hμx, hclose⟩ := hx'
  set y := (μ.1 x)⁻¹ • x with hy
  have hxy : x = μ.1 x • y := by rw [hy, smul_inv_smul₀ hμx.ne']
  have hd : ‖sourceFrame I o (y - orientEnd I.f o)‖ ≤ 1 / 100 := by
    refine (norm_sourceFrame_le hPF hp hMoment hμ I hpred o _).trans ?_
    have h1 : sourceFrameBudget I.f * ‖y - orientEnd I.f o‖ ≤
        sourceFrameBudget I.f * (1 / (100 * (sourceFrameBudget I.f + 1))) :=
      mul_le_mul_of_nonneg_left hclose.le hb.le
    have h2 : sourceFrameBudget I.f * (1 / (100 * (sourceFrameBudget I.f + 1))) ≤ 1 / 100 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hd0 := abs_le.mp ((norm_le_pi_norm (sourceFrame I o (y - orientEnd I.f o)) 0).trans hd)
  have hd1 := abs_le.mp ((norm_le_pi_norm (sourceFrame I o (y - orientEnd I.f o)) 1).trans hd)
  have hsplit : y = orientEnd I.f o + (y - orientEnd I.f o) := by abel
  have hy0 : sourceFrame I o y 0 = sourceFrame I o (orientEnd I.f o) 0 +
      sourceFrame I o (y - orientEnd I.f o) 0 := by
    conv_lhs => rw [hsplit]
    rw [map_add, Pi.add_apply]
  have hy1 : sourceFrame I o y 1 = sourceFrame I o (orientEnd I.f o) 1 +
      sourceFrame I o (y - orientEnd I.f o) 1 := by
    conv_lhs => rw [hsplit]
    rw [map_add, Pi.add_apply]
  have hB' := abs_le.mp hB
  change 0 ≤ sourceFrame I o x 0 ∧ |sourceFrame I o x 1| ≤ (1 / 2) * sourceFrame I o x 0
  rw [hxy, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos hμx]
  constructor
  · exact mul_nonneg hμx.le (by linarith)
  · have hle : |sourceFrame I o y 1| ≤ (1 / 2) * sourceFrame I o y 0 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
