/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.TunnelCharge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.TunnelPath
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.RowBound
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.SelectedVisit
public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
import Mathlib.Tactic

/-! # The data at a cut as transported gauges

* On tracked inputs, a road through a vertex has index equal to the vertex's cell coordinate or
  one more (`label_adjacent`): this is the adjacency of the source test labels.
* At a cut that is an actual candidate (`contact_of_candidates`), each datum is the gauge of a
  road through the cut vertex at that occurrence plus a defect `δ` with `100 |δ| ≤ U_c`: `δ = 0`
  for the reference datum, and for a phased row datum `δ` is the corrected cost from the row
  center to the occurrence (`datum_decomp`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

section Generic

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem index_adjacent_floor {X idx : ℝ} {i : ℤ} (hi : (i : ℝ) = idx) (h : |X - idx| ≤ 1 / 2) :
    0 ≤ i - ⌊X⌋ ∧ i - ⌊X⌋ ≤ 1 := by
  have h1 := Int.floor_le X
  have h2 := Int.lt_floor_add_one X
  have hb := abs_le.mp h
  have hu : ((i - ⌊X⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have hl : (-1 : ℝ) < ((i - ⌊X⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hu' : i - ⌊X⌋ < 2 := by exact_mod_cast hu
  have hl' : -1 < i - ⌊X⌋ := by exact_mod_cast hl
  constructor <;> omega

/-- **A road through a vertex is adjacent to the vertex's cell.** -/
theorem label_adjacent (I : Run P p S) (o : Fin 2) {ω : I.Ω}
    (hT : RoadsTracked I o ω) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (l : RoadLabel) (u : ℤ) :
    0 ≤ l.index - labelCoord l (sourceCell I o ((RealizedAccess.road I o l ω).1.1 u)) ∧
      l.index - labelCoord l (sourceCell I o ((RealizedAccess.road I o l ω).1.1 u)) ≤ 1 := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have htr := source_tracking I o hT l u
  have hY := meshPoint_world_source I o
    (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))
  have hdir := sourceFrame_outputDirection I o
  have hc0 := (norm_le_pi_norm _ 0).trans htr
  have hc1 := (norm_le_pi_norm _ 1).trans htr
  unfold sourceCell labelCoord
  by_cases hf : l.family = 0
  · have hidx := PilotCorridors.meshPoint_comparison I o l hf ω
    rw [hY] at hidx
    dsimp only at hidx
    simp only [hf, ↓reduceIte, hdir.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, Pi.single_apply, one_ne_zero, mul_zero, sub_zero] at hc1 ⊢
    rw [hidx] at hc1
    exact index_adjacent_floor rfl (by linarith)
  · have hf1 : l.family = 1 := by omega
    have hidx := PilotCorridors.meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o)
      l hf1 ω
    rw [hY] at hidx
    dsimp only at hidx
    simp only [hf, ↓reduceIte, hdir.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, Pi.single_apply, zero_ne_one, mul_zero, sub_zero] at hc0 ⊢
    rw [hidx] at hc0
    exact index_adjacent_floor rfl (by linarith)

end Generic

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **An actual candidate cut has a contact.** -/
theorem contact_of_candidates (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hreg : ω ∈ regular hPF hp hMoment hμ I) (i : ℕ) (hi : i < N)
    (hne : (cutCandidates I o (candidatesAt hPF hp hMoment hμ I) γ
      (fineAt hPF hp hMoment hμ I o) fp (marks.time (⟨i, hi⟩ : Fin N).castSucc)
      (marks.time (⟨i, hi⟩ : Fin N).succ) ω).Nonempty) :
    ∃ q : RoadLabel × ℤ, q.1 ∈ nearLabels 4 (vertexCell hPF hp hMoment hμ I o
        (γ.getVert (cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg)
          i))) ∧
      (RealizedAccess.road I o q.1 ω).1.1 q.2 = γ.getVert (cutVisit
        (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i) ∧
      |(RealizedAccess.road I o q.1 ω).1.2 q.2 - RealizedAccess.centerLevel I o q.1
        (vertexCell hPF hp hMoment hμ I o (γ.getVert (cutVisit
          (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i))) ω| ≤ 2 := by
  have hmem := selectedVisit_mem hPF hp hMoment hμ I o _ γ _ fp _ _ ω hne
  have hcv : cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i =
      selectedVisit hPF hp hMoment hμ I o (candidatesAt hPF hp hMoment hμ I) γ
        (fineAt hPF hp hMoment hμ I o) fp (marks.time (⟨i, hi⟩ : Fin N).castSucc)
        (marks.time (⟨i, hi⟩ : Fin N).succ) ω := by
    simp only [cutVisit, hi, ↓reduceDIte]
    exact Int.toNat_natCast _
  rw [← hcv] at hmem
  simp only [cutCandidates, Finset.mem_filter, Finset.mem_range] at hmem
  obtain ⟨-, -, -, -, l, hl, -, u, hu, hclock⟩ := hmem
  exact ⟨(l, u), hl, hu, hclock⟩

/-- A phased row datum taken at a wall occurrence is the gauge there plus a window corrected
cost. -/
theorem effective_decomp (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (x : ℤ × ℤ) (J : ℤ) (r : ℝ) (k : ℤ)
    (hk : (Recipes.Links.wall I (RealizedAccess.world o) J ω).1.1 k = x)
    (hc2 : |(Recipes.Links.wall I (RealizedAccess.world o) J ω).1.2
        (Recipes.Links.center I (RealizedAccess.world o) J r ω) -
      RealizedAccess.centerLevel I o ⟨1, J⟩ (vertexCell hPF hp hMoment hμ I o x) ω| ≤
      ((designAt hPF hp hMoment hμ I o).window : ℝ)) :
    ∃ δ : ℝ, phasedEffectiveGauge hPF hp hMoment hμ I (RealizedAccess.world o) J r ω (k : ℝ) =
        RealizedAccess.gauge hPF hp hMoment hμ I o ⟨1, J⟩ ω k + δ ∧
      100 * |δ| ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o (vertexCell hPF hp hMoment hμ I o x) ω).toReal := by
  have hw : Recipes.Links.wall I (RealizedAccess.world o) J ω =
      RealizedAccess.road I o ⟨1, J⟩ ω := (road_wall_eq I o J ω).symm
  rw [hw] at hk hc2
  obtain ⟨hl, hv⟩ := occurrence_near I o hT hdiv ⟨1, J⟩ k
  rw [hk] at hl hv
  have hv' : |(RealizedAccess.road I o ⟨1, J⟩ ω).1.2 (k : ℝ) -
      RealizedAccess.centerLevel I o ⟨1, J⟩ (vertexCell hPF hp hMoment hμ I o x) ω| ≤ 2 := hv
  have hwin2 : (2 : ℝ) ≤ ((designAt hPF hp hMoment hμ I o).window : ℝ) := by
    have hw : 2 ≤ (designAt hPF hp hMoment hμ I o).window := two_le_sourceDesign_window _ _ _ _ _
    exact_mod_cast hw
  have a1 := abs_le.mp hv'
  have a2 := abs_le.mp hc2
  have hvw : RealizedAccess.InWindow I o (designAt hPF hp hMoment hμ I o).window ⟨1, J⟩
      (vertexCell hPF hp hMoment hμ I o x) ω (k : ℝ) :=
    ⟨by linarith, by linarith⟩
  have huw : RealizedAccess.InWindow I o (designAt hPF hp hMoment hμ I o).window ⟨1, J⟩
      (vertexCell hPF hp hMoment hμ I o x) ω
      (Recipes.Links.center I (RealizedAccess.world o) J r ω) :=
    ⟨by linarith, by linarith⟩
  have hb := mult_abs_correctedCost_le hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
    (vertexCell hPF hp hMoment hμ I o x) ω hl huw hvw
  have hmult : ((designAt hPF hp hMoment hμ I o).mult : ℝ) = 100 := by
    change ((100 : ℕ) : ℝ) = 100
    norm_num
  rw [hmult] at hb
  refine ⟨RealizedAccess.correctedCost hPF hp hMoment hμ I o ⟨1, J⟩ ω
    (Recipes.Links.center I (RealizedAccess.world o) J r ω) (k : ℝ), ?_, hb⟩
  unfold phasedEffectiveGauge RealizedAccess.correctedCost
  rw [phasedInterpolatedGauge_eq_gauge, hw]
  unfold RealizedAccess.environment
  ring

/-- **Each datum at a candidate cut is a transported contact gauge.** -/
theorem datum_decomp (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) {ω : I.Ω}
    (hT : RoadsTracked I o ω) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (x : ℤ × ℤ)
    (hex : ∃ q : RoadLabel × ℤ, q.1 ∈ nearLabels 4 (vertexCell hPF hp hMoment hμ I o x) ∧
      (RealizedAccess.road I o q.1 ω).1.1 q.2 = x ∧
      |(RealizedAccess.road I o q.1 ω).1.2 q.2 -
        RealizedAccess.centerLevel I o q.1 (vertexCell hPF hp hMoment hμ I o x) ω| ≤ 2)
    {g : ℝ} (hg : (∃ row : ℤ, g = phasedRowDatum hPF hp hMoment hμ I o x row ω) ∨
      g = referenceDatum hPF hp hMoment hμ I o x ω) :
    ∃ (l : RoadLabel) (k : ℤ) (δ : ℝ), (RealizedAccess.road I o l ω).1.1 k = x ∧
      g = RealizedAccess.gauge hPF hp hMoment hμ I o l ω k + δ ∧
      100 * |δ| ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ
        (designAt hPF hp hMoment hμ I o) I o (vertexCell hPF hp hMoment hμ I o x) ω).toReal := by
  have href : referenceDatum hPF hp hMoment hμ I o x ω =
      RealizedAccess.gauge hPF hp hMoment hμ I o (Classical.choose hex).1 ω
        ((Classical.choose hex).2 : ℝ) := by
    unfold referenceDatum
    dsimp only
    unfold contactDatum
    rw [dite_eq_left hex]
  have hrefcase : ∀ g' : ℝ, g' = referenceDatum hPF hp hMoment hμ I o x ω →
      ∃ (l : RoadLabel) (k : ℤ) (δ : ℝ), (RealizedAccess.road I o l ω).1.1 k = x ∧
        g' = RealizedAccess.gauge hPF hp hMoment hμ I o l ω k + δ ∧
        100 * |δ| ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ
          (designAt hPF hp hMoment hμ I o) I o (vertexCell hPF hp hMoment hμ I o x) ω).toReal := by
    intro g' hg'
    refine ⟨(Classical.choose hex).1, (Classical.choose hex).2, 0,
      (Classical.choose_spec hex).2.1, ?_, ?_⟩
    · rw [hg', href, add_zero]
    · rw [abs_zero, mul_zero]
      exact ENNReal.toReal_nonneg
  rcases hg with ⟨row, hgr⟩ | hgr
  · subst hgr
    unfold phasedRowDatum
    dsimp only
    split
    · rename_i hc
      obtain ⟨δ, hδ, hδb⟩ := effective_decomp hPF hp hMoment hμ I o hT hdiv x _ _
        (Classical.choose hc.1) (Classical.choose_spec hc.1) hc.2
      refine ⟨⟨1, _⟩, Classical.choose hc.1, δ, ?_, hδ, hδb⟩
      rw [road_wall_eq]
      exact Classical.choose_spec hc.1
    · exact hrefcase _ rfl
  · exact hrefcase g hgr

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
