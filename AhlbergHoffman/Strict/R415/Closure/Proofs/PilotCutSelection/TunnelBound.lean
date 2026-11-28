/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.TunnelData
public import AhlbergHoffman.Strict.R415.Closure.Proofs.Design2.ExteriorFactor
import Mathlib.Tactic

/-! # The tunnel bound of a source piece

Let a piece between two cuts be good (no `h`-drop of `n`) and of diameter at most `Q/4`, and
let the data at its ends be the gauges of roads through the cut vertices plus defects `δ` with
`100|δ| ≤ U`.
* The source inventory contains the type with in-cell the first cut's cell, out-cell the
  second's, and the two road labels. The lifted piece is one of its tunnel paths, so
  `−u ≤ (rawCost + C₋ + g₋ + C₊ − g₊)/β`, where `C±` are the corrected costs of the two arms
  (`piece_improvement`).
* The charge is `(K_𝒟 U₋ + K_𝒟 U₊)/β`. Since `K_𝒟 U + U ≤ W ≤ β·objective ≤ β E`, the charge
  absorbs the four defects, and `−(Y + E₋ + E₊) ≤ (rawCost − g' + g)/β`
  (`piece_tunnel_core`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

theorem siteVec_siteOf (w : Fin 2 → ℝ) : siteVec (siteOf w) = (⌊w 0⌋, ⌊w 1⌋) := by
  simp [siteVec, siteOf, siteCoord_siteOfInt]

/-- The size of the source test grid. -/
abbrev sourceQ (p : ℝ) : ℕ := 10000 * (candidateRadius 66 (sourceCandidates p) + 1)

theorem floor_sub_abs_le {a b B : ℝ} (h : |a - b| ≤ B) (hB : 1 ≤ B) :
    |⌊a⌋ - ⌊b⌋| ≤ 2 * B := by
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have hb := abs_le.mp h
  have e : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ 2 * B := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rw [Int.cast_abs]
  exact e

/-- Every source test index is a type of the source design. -/
theorem sourceDesign_type_exists {μ' : PlaneNorm} {f : FlatFace μ'} (p : ℝ) (g : RoadGeometry f) (o : Fin 2)
    (H m : ℕ) (i : TestIndex (10000 * (candidateRadius H m + 1))) :
    ∃ t' : Fin (sourceDesign p g o H m).τ,
      (sourceDesign p g o H m).type t' = sourceType g o (10000 * (candidateRadius H m + 1)) i := by
  unfold sourceDesign
  dsimp only
  exact ⟨Fintype.equivFin _ i, by rw [Equiv.symm_apply_apply]⟩

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

theorem sourceQ_ge (p : ℝ) : (10000 : ℝ) ≤ (sourceQ p : ℝ) := by
  unfold sourceQ
  push_cast
  have : (0 : ℝ) ≤ (candidateRadius 66 (sourceCandidates p) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **The improvement of the piece's test** is at most its normalized center-label cost. -/
theorem piece_improvement (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (hpred : FramePred hPF hp hMoment hμ I)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {ω : I.Ω} (hT : RoadsTracked I o ω)
    {z₀ : ℤ × ℤ} (γ : grid.Walk 0 z₀) {va vb : ℕ} (hab : va ≤ vb) (hvb : vb ≤ γ.length)
    (hdiam : ∀ k, va ≤ k → k ≤ vb →
      ‖sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) -
        sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va))‖ ≤ (sourceQ p : ℝ) / 4)
    (hgood : ∀ k k', va ≤ k → k ≤ k' → k' ≤ vb →
      -((I.n : ℕ) : ℝ) < I.f.h (toPlane (γ.getVert k') - toPlane (γ.getVert k)))
    {lm lp : RoadLabel} {km kp : ℤ}
    (hm : (RealizedAccess.road I o lm ω).1.1 km = γ.getVert va)
    (hp' : (RealizedAccess.road I o lp ω).1.1 kp = γ.getVert vb)
    {cx cy : ℤ × ℤ} (hcx : vertexCell hPF hp hMoment hμ I o (γ.getVert va) = cx)
    (hcy : vertexCell hPF hp hMoment hμ I o (γ.getVert vb) = cy)
    {z : Site} (hz : siteVec z = cx) :
    ∃ t' : Fin (designAt hPF hp hMoment hμ I o).τ,
      ((designAt hPF hp hMoment hμ I o).type t').inCell + siteVec z = cx ∧
      ((designAt hPF hp hMoment hμ I o).type t').outCell + siteVec z = cy ∧
      cx - (((designAt hPF hp hMoment hμ I o).supportRadius : ℤ),
        ((designAt hPF hp hMoment hμ I o).supportRadius : ℤ)) ∉
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t') z ∧
      cy + (((designAt hPF hp hMoment hμ I o).supportRadius : ℤ),
        ((designAt hPF hp hMoment hμ I o).supportRadius : ℤ)) ∉
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t') z ∧
      -RealizedAccess.improvement hPF hp hMoment hμ I o
          ((designAt hPF hp hMoment hμ I o).type t') z ω ≤
        (rawCost (RealizedAccess.environment I o ω) I.f.h γ va vb +
          RealizedAccess.correctedCost hPF hp hMoment hμ I o lm ω
            (RealizedAccess.center I o lm cx ω) km +
          RealizedAccess.gauge hPF hp hMoment hμ I o lm ω km +
          RealizedAccess.correctedCost hPF hp hMoment hμ I o lp ω kp
            (RealizedAccess.center I o lp cy ω) -
          RealizedAccess.gauge hPF hp hMoment hμ I o lp ω kp) / I.β ∧
      100 * |RealizedAccess.correctedCost hPF hp hMoment hμ I o lm ω
          (RealizedAccess.center I o lm cx ω) km| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o cx
          ω).toReal ∧
      100 * |RealizedAccess.correctedCost hPF hp hMoment hμ I o lp ω kp
          (RealizedAccess.center I o lp cy ω)| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o cy
          ω).toReal := by
  have hD : designAt hPF hp hMoment hμ I o = sourceDesign p I.plan.g o 66 (sourceCandidates p) :=
    rfl
  rw [hD]
  obtain ⟨ha, hb, hab3, hab12⟩ := face_coeffs hPF hp hMoment hμ I hpred o
  have hQ := sourceQ_ge p
  -- the cells as floors
  have hcx' : cx = (⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)) 0⌋,
      ⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)) 1⌋) := hcx.symm
  have hcy' : cy = (⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert vb)) 0⌋,
      ⌊sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert vb)) 1⌋) := hcy.symm
  -- the labels are adjacent to the cells
  have hadjm := label_adjacent I o hT hdiv lm km
  have hadjp := label_adjacent I o hT hdiv lp kp
  rw [hm] at hadjm
  rw [hp'] at hadjp
  have hsx : sourceCell I o (γ.getVert va) = cx := hcx
  have hsy : sourceCell I o (γ.getVert vb) = cy := hcy
  rw [hsx] at hadjm
  rw [hsy] at hadjp
  -- the out-cell is in the grid
  have hdy := hdiam vb hab le_rfl
  have e0 := (norm_le_pi_norm (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert vb)) -
    sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va))) 0).trans hdy
  have e1 := (norm_le_pi_norm (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert vb)) -
    sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va))) 1).trans hdy
  simp only [Pi.sub_apply, Real.norm_eq_abs] at e0 e1
  have hd1 : |cy.1 - cx.1| ≤ (sourceQ p : ℤ) := by
    rw [hcx', hcy']
    have h := floor_sub_abs_le e0 (by linarith)
    have h' : (2 * ((sourceQ p : ℝ) / 4)) ≤ ((sourceQ p : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h.trans h'
  have hd2 : |cy.2 - cx.2| ≤ (sourceQ p : ℤ) := by
    rw [hcx', hcy']
    have h := floor_sub_abs_le e1 (by linarith)
    have h' : (2 * ((sourceQ p : ℝ) / 4)) ≤ ((sourceQ p : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h.trans h'
  -- the test type
  obtain ⟨idx, hin, hout, hlm, hlp⟩ := exists_sourceType I.plan.g o (sourceQ p) z hz
    hadjm.1 hadjm.2 hadjp.1 hadjp.2 hd1 hd2
  obtain ⟨t', hty⟩ := sourceDesign_type_exists p I.plan.g o 66 (sourceCandidates p) idx
  refine ⟨t', ?_⟩
  rw [hty]
  have hlow := sourceType_slabLow I.plan.g o (sourceQ p) idx
  have hhigh := sourceType_slabHigh I.plan.g o (sourceQ p) idx
  have hwin := sourceType_window I.plan.g o (sourceQ p) idx
  have hbox := sourceType_box I.plan.g o (sourceQ p) idx
  set ty := sourceType I.plan.g o (sourceQ p) idx with htydef
  have hcin : ty.inCell + siteVec z = cx := by rw [hin, hz, zero_add]
  have hcout : ty.outCell + siteVec z = cy := by rw [hout, hz, sub_add_cancel]
  have hS : ((sourceDesign p I.plan.g o 66 (sourceCandidates p)).margin : ℝ) + 100 ≤
      (sourceDesign p I.plan.g o 66 (sourceCandidates p)).supportRadius := by
    change ((100 * (8 * 66 + 21) : ℕ) : ℝ) + 100 ≤
      ((100 * (8 * 66 + 20 + 4 + cutWindow 66 + 1) : ℕ) : ℝ)
    norm_num [cutWindow]
  set A := I.f.h (Output.outputDirection I.plan.g o) with hAdef
  set B := I.f.h (Output.outputDirection I.plan.g (Gauges.transverse o)) with hBdef
  -- the slab
  have hlow' : (ty.inCell.1 : ℝ) * A + (ty.inCell.2 : ℝ) * B - 11 ≤ (ty.slabLow : ℝ) := by
    rw [hlow]
    push_cast
    have := Int.lt_floor_add_one ((ty.inCell.1 : ℝ) * A + (ty.inCell.2 : ℝ) * B)
    linarith
  have hhigh' : (ty.slabHigh : ℝ) ≤ (ty.outCell.1 : ℝ) * A + (ty.outCell.2 : ℝ) * B + 11 := by
    rw [hhigh]
    push_cast
    have := Int.ceil_lt_add_one ((ty.outCell.1 : ℝ) * A + (ty.outCell.2 : ℝ) * B)
    linarith
  -- every vertex of the piece is in the polygon
  have hpoly : ∀ k, va ≤ k → k ≤ vb →
      toPlane (γ.getVert k) ∈ RealizedAccess.polygon I o ty z := by
    intro k hk1 hk2
    refine vertex_mem_polygon I o ty z (x := toPlane (γ.getVert va))
      (y := toPlane (γ.getVert vb)) (K := (sourceQ p : ℝ) / 8) hz hcx' hcy' ha hb hab3 ?_ ?_ ?_ ?_
      (hgood va k le_rfl hk1 hk2) (hgood k vb hk1 hk2 le_rfl)
    · rw [hbox]; push_cast; linarith
    · have := hdiam k hk1 hk2; linarith
    · rw [hlow, hin]; norm_num
    · rw [hhigh, hout]
      have := Int.le_ceil (((cy - cx).1 : ℝ) * A + ((cy - cx).2 : ℝ) * B)
      simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
      push_cast at this ⊢
      linarith
  -- the windows of the two occurrences
  obtain ⟨hlm4, hvm⟩ := occurrence_near I o hT hdiv lm km
  obtain ⟨hlp4, hvp⟩ := occurrence_near I o hT hdiv lp kp
  rw [hm, hsx] at hlm4 hvm
  rw [hp', hsy] at hlp4 hvp
  have hwm : (RealizedAccess.road I o lm ω).1.2 (km : ℝ) ∈
      Icc (RealizedAccess.centerLevel I o lm cx ω - 2) (RealizedAccess.centerLevel I o lm cx ω + 2) := by
    have := abs_le.mp hvm
    exact ⟨by linarith, by linarith⟩
  have hwp : (RealizedAccess.road I o lp ω).1.2 (kp : ℝ) ∈
      Icc (RealizedAccess.centerLevel I o lp cy ω - 2) (RealizedAccess.centerLevel I o lp cy ω + 2) := by
    have := abs_le.mp hvp
    exact ⟨by linarith, by linarith⟩
  -- the corrected costs of the arms
  have hwinD : (2 : ℝ) ≤ ((sourceDesign p I.plan.g o 66 (sourceCandidates p)).window : ℝ) := by
    have hw : 2 ≤ (sourceDesign p I.plan.g o 66 (sourceCandidates p)).window :=
      two_le_sourceDesign_window _ _ _ _ _
    exact_mod_cast hw
  have hmult : ((sourceDesign p I.plan.g o 66 (sourceCandidates p)).mult : ℝ) = 100 := by
    change ((100 : ℕ) : ℝ) = 100
    norm_num
  have hcm : (RealizedAccess.road I o lm ω).1.2 (RealizedAccess.center I o lm cx ω) =
      RealizedAccess.centerLevel I o lm cx ω := P1.clock_cutParameter _ _
  have hcp : (RealizedAccess.road I o lp ω).1.2 (RealizedAccess.center I o lp cy ω) =
      RealizedAccess.centerLevel I o lp cy ω := P1.clock_cutParameter _ _
  have hCm := mult_abs_correctedCost_le hPF hp hMoment hμ
    (sourceDesign p I.plan.g o 66 (sourceCandidates p)) I o cx ω hlm4
    (u := RealizedAccess.center I o lm cx ω) (v := (km : ℝ))
    ⟨by rw [hcm]; linarith, by rw [hcm]; linarith⟩ ⟨by linarith [hwm.1], by linarith [hwm.2]⟩
  have hCp := mult_abs_correctedCost_le hPF hp hMoment hμ
    (sourceDesign p I.plan.g o 66 (sourceCandidates p)) I o cy ω hlp4
    (u := (kp : ℝ)) (v := RealizedAccess.center I o lp cy ω)
    ⟨by linarith [hwp.1], by linarith [hwp.2]⟩ ⟨by rw [hcp]; linarith, by rw [hcp]; linarith⟩
  rw [hmult] at hCm hCp
  refine ⟨hcin, hcout, ?_, ?_, ?_, hCm, hCp⟩
  · have h := inCorner_not_mem_testCells (sourceDesign p I.plan.g o 66 (sourceCandidates p)) I o
      ty z ha hb hab12 hlow' hS
    rwa [hcin] at h
  · have h := outCorner_not_mem_testCells (sourceDesign p I.plan.g o 66 (sourceCandidates p)) I o
      ty z ha hb hab12 hhigh' hS
    rwa [hcout] at h
  · -- the lifted piece is a test path
    have himp : RealizedAccess.improvement hPF hp hMoment hμ I o ty z ω =
        internalImprovement I.f.h (RealizedAccess.environment I o ω)
          (RealizedAccess.road I o lm ω) (RealizedAccess.road I o lp ω)
          (RealizedAccess.gauge hPF hp hMoment hμ I o lm ω (RealizedAccess.center I o lm cx ω))
          (RealizedAccess.gauge hPF hp hMoment hμ I o lp ω (RealizedAccess.center I o lp cy ω))
          (RealizedAccess.center I o lm cx ω) (RealizedAccess.center I o lp cy ω) I.β
          (RealizedAccess.centerLevel I o lm cx ω - 2) (RealizedAccess.centerLevel I o lm cx ω + 2)
          (RealizedAccess.centerLevel I o lp cy ω - 2) (RealizedAccess.centerLevel I o lp cy ω + 2)
          (RealizedAccess.polygon I o ty z) := by
      unfold RealizedAccess.improvement RealizedAccess.infimum internalImprovement
      simp only [hlm, hlp, hcin, hcout, hwin, Nat.cast_ofNat]
    have hq := neg_improvement_le I.f.h (RealizedAccess.environment I o ω)
      (RealizedAccess.road I o lm ω) (RealizedAccess.road I o lp ω)
      (RealizedAccess.gauge hPF hp hMoment hμ I o lm ω (RealizedAccess.center I o lm cx ω))
      (RealizedAccess.gauge hPF hp hMoment hμ I o lp ω (RealizedAccess.center I o lp cy ω))
      (RealizedAccess.center I o lm cx ω) (RealizedAccess.center I o lp cy ω) I.β_pos
      (pieceTunnel (RealizedAccess.road I o lm ω) (RealizedAccess.road I o lp ω) γ hab hvb km kp
        hm hp' hwm hwp hpoly (fun x y hx hy θ => segmentPoint_mem_polygon I o ty z hx hy θ))
    rw [himp]
    refine hq.trans (le_of_eq ?_)
    rw [centerLabelCost_pieceTunnel]
    congr 1
    unfold RealizedAccess.correctedCost
    ring

/-- **The tunnel bound of a good source piece.** -/
theorem piece_tunnel_core (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (hpred : FramePred hPF hp hMoment hμ I)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {ω : I.Ω}
    (hreg : ω ∈ regular hPF hp hMoment hμ I)
    {z₀ : ℤ × ℤ} (γ : grid.Walk 0 z₀) {va vb : ℕ} (hab : va ≤ vb) (hvb : vb ≤ γ.length)
    (hdiam : ∀ k, va ≤ k → k ≤ vb →
      ‖sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) -
        sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va))‖ ≤ (sourceQ p : ℝ) / 4)
    (hgood : ∀ k k', va ≤ k → k ≤ k' → k' ≤ vb →
      -((I.n : ℕ) : ℝ) < I.f.h (toPlane (γ.getVert k') - toPlane (γ.getVert k)))
    {lm lp : RoadLabel} {km kp : ℤ} {δm δp g g' : ℝ}
    (hm : (RealizedAccess.road I o lm ω).1.1 km = γ.getVert va)
    (hp' : (RealizedAccess.road I o lp ω).1.1 kp = γ.getVert vb)
    (hg : g = RealizedAccess.gauge hPF hp hMoment hμ I o lm ω km + δm)
    (hg' : g' = RealizedAccess.gauge hPF hp hMoment hμ I o lp ω kp + δp)
    (hδm : 100 * |δm| ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ
      (designAt hPF hp hMoment hμ I o) I o
        (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω).toReal)
    (hδp : 100 * |δp| ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ
      (designAt hPF hp hMoment hμ I o) I o
        (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω).toReal)
    {Em Ep : ℝ≥0}
    (hEm : RealizedAccess.objective hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω ≤ Em)
    (hEp : RealizedAccess.objective hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω ≤ Ep)
    (hE : (Em : ℝ) + Ep ≤ errorAt hPF hp hMoment hμ I o (γ.getVert va) ω) :
    -((savingAt hPF hp hMoment hμ I o (γ.getVert va) ω : ℝ) +
        (errorAt hPF hp hMoment hμ I o (γ.getVert va) ω : ℝ)) ≤
      (rawCost (RealizedAccess.environment I o ω) I.f.h γ va vb - g' + g) / I.β := by
  have hraw := regularRaw_of_regular hPF hp hMoment hμ I hreg
  have hT := roadsTracked_of_regular hPF hp hMoment hμ I hreg o
  have hβ := I.β_pos
  obtain ⟨t', hcin, hcout, hinc, houtc, himp, hCm, hCp⟩ := piece_improvement hPF hp hMoment hμ I o
    hpred hdiv hT γ hab hvb hdiam hgood hm hp' rfl rfl
    (z := siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va))))
    (siteVec_siteOf _)
  -- the reward is at most the saving
  have hsave : (RealizedAccess.rawReward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) t' ω : ℝ) ≤
      (savingAt hPF hp hMoment hμ I o (γ.getVert va) ω : ℝ) := by
    rw [← hraw.2.2.2.2.2 o _ t']
    exact_mod_cast Finset.le_sup (f := fun j => RealizedAccess.reward hPF hp hMoment hμ
      (designAt hPF hp hMoment hμ I o) I o
      (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) j ω)
      (Finset.mem_univ t')
  have hY : RealizedAccess.improvement hPF hp hMoment hμ I o
      ((designAt hPF hp hMoment hμ I o).type t')
      (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ω -
      RealizedAccess.charge hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        ((designAt hPF hp hMoment hμ I o).type t')
        (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ω ≤
      (RealizedAccess.rawReward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) t' ω : ℝ) := by
    unfold RealizedAccess.rawReward tunnelReward
    exact Real.le_coe_toNNReal _
  -- the charge
  have hcharge : RealizedAccess.charge hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o)
      I o ((designAt hPF hp hMoment hμ I o).type t')
      (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ω =
      (((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert va))) ω).toNNReal : ℝ) +
      ((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))) ω).toNNReal : ℝ)) / I.β := by
    unfold RealizedAccess.charge
    rw [hcin, hcout]
  have hR : RealizedAccess.envelopeRadius (designAt hPF hp hMoment hμ I o) I.plan.H ≤
      (designAt hPF hp hMoment hμ I o).supportRadius :=
    Proofs.Design2.envelopeRadius_le_supportRadius_of_factor _ _ _ _
      (Proofs.Design2.exteriorGeometryFactor_framePred hPF hp hMoment hμ I hpred o)
  have hmx : vertexCell hPF hp hMoment hμ I o (γ.getVert va) -
      (((designAt hPF hp hMoment hμ I o).supportRadius : ℤ),
        ((designAt hPF hp hMoment hμ I o).supportRadius : ℤ)) ∈
      cellBox (vertexCell hPF hp hMoment hμ I o (γ.getVert va))
        (designAt hPF hp hMoment hμ I o).supportRadius := by
    rw [mem_cellBox]
    simp
  have hmy : vertexCell hPF hp hMoment hμ I o (γ.getVert vb) +
      (((designAt hPF hp hMoment hμ I o).supportRadius : ℤ),
        ((designAt hPF hp hMoment hμ I o).supportRadius : ℤ)) ∈
      cellBox (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))
        (designAt hPF hp hMoment hμ I o).supportRadius := by
    rw [mem_cellBox]
    simp
  have hKx := kernel_add_le_envelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
    (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) hR _ hmx hinc ω
  have hKy := kernel_add_le_envelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
    (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) hR _ hmy houtc ω
  have hKx' := NNReal.coe_le_coe.mpr hKx
  have hKy' := NNReal.coe_le_coe.mpr hKy
  rw [NNReal.coe_add, hraw.2.2.2.1 o, ENNReal.coe_toNNReal_eq_toReal
    (RealizedAccess.accessEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω)] at hKx'
  rw [NNReal.coe_add, hraw.2.2.2.1 o, ENNReal.coe_toNNReal_eq_toReal
    (RealizedAccess.accessEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω)] at hKy'
  -- the envelopes are controlled by the cut objectives
  have hWx := le_mul_jointObjective_left (a := gaugeNorm (designAt hPF hp hMoment hμ I o) I) hβ
    (cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
      (cellBox (vertexCell hPF hp hMoment hμ I o (γ.getVert va))
        (designAt hPF hp hMoment hμ I o).supportRadius)
      (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        (vertexCell hPF hp hMoment hμ I o (γ.getVert va))))
    (fun ω => (RealizedAccess.localV hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω).toNNReal) ω
  have hWy := le_mul_jointObjective_left (a := gaugeNorm (designAt hPF hp hMoment hμ I o) I) hβ
    (cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
      (cellBox (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))
        (designAt hPF hp hMoment hμ I o).supportRadius)
      (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))))
    (fun ω => (RealizedAccess.localV hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω).toNNReal) ω
  have hox : ((RealizedAccess.objective hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω : ℝ≥0) : ℝ) ≤ Em := by
    exact_mod_cast hEm
  have hoy : ((RealizedAccess.objective hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω : ℝ≥0) : ℝ) ≤ Ep := by
    exact_mod_cast hEp
  have hWx' : ((cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
      (cellBox (vertexCell hPF hp hMoment hμ I o (γ.getVert va))
        (designAt hPF hp hMoment hμ I o).supportRadius)
      (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        (vertexCell hPF hp hMoment hμ I o (γ.getVert va))) ω : ℝ≥0) : ℝ) ≤ I.β * Em :=
    hWx.trans (mul_le_mul_of_nonneg_left hox hβ.le)
  have hWy' : ((cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I)
      (cellBox (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))
        (designAt hPF hp hMoment hμ I o).supportRadius)
      (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
        (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))) ω : ℝ≥0) : ℝ) ≤ I.β * Ep :=
    hWy.trans (mul_le_mul_of_nonneg_left hoy hβ.le)
  have hEβ := mul_le_mul_of_nonneg_left hE hβ.le
  -- the defects
  have hUx := (ENNReal.toReal_nonneg (a := RealizedAccess.accessEnvelope hPF hp hMoment hμ
    (designAt hPF hp hMoment hμ I o) I o (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω))
  have hUy := (ENNReal.toReal_nonneg (a := RealizedAccess.accessEnvelope hPF hp hMoment hμ
    (designAt hPF hp hMoment hμ I o) I o (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω))
  have a1 := le_abs_self (RealizedAccess.correctedCost hPF hp hMoment hμ I o lm ω
    (RealizedAccess.center I o lm (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω) km)
  have a2 := le_abs_self (RealizedAccess.correctedCost hPF hp hMoment hμ I o lp ω kp
    (RealizedAccess.center I o lp (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω))
  have a3 := le_abs_self δp
  have a4 := neg_abs_le δm
  set Δ := RealizedAccess.correctedCost hPF hp hMoment hμ I o lm ω
      (RealizedAccess.center I o lm (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω) km +
    RealizedAccess.correctedCost hPF hp hMoment hμ I o lp ω kp
      (RealizedAccess.center I o lp (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω) +
    δp - δm with hΔ
  have hsplit : rawCost (RealizedAccess.environment I o ω) I.f.h γ va vb +
      RealizedAccess.correctedCost hPF hp hMoment hμ I o lm ω
        (RealizedAccess.center I o lm (vertexCell hPF hp hMoment hμ I o (γ.getVert va)) ω) km +
      RealizedAccess.gauge hPF hp hMoment hμ I o lm ω km +
      RealizedAccess.correctedCost hPF hp hMoment hμ I o lp ω kp
        (RealizedAccess.center I o lp (vertexCell hPF hp hMoment hμ I o (γ.getVert vb)) ω) -
      RealizedAccess.gauge hPF hp hMoment hμ I o lp ω kp =
      (rawCost (RealizedAccess.environment I o ω) I.f.h γ va vb - g' + g) + Δ := by
    rw [hg, hg', hΔ]
    ring
  rw [hsplit, add_div] at himp
  have hfinal : (((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert va))) ω).toNNReal : ℝ) +
      ((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))) ω).toNNReal : ℝ) + Δ) / I.β ≤
      (errorAt hPF hp hMoment hμ I o (γ.getVert va) ω : ℝ) := by
    rw [div_le_iff₀ hβ]
    linarith
  rw [hcharge] at hY
  have hsum : (((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert va))) ω).toNNReal : ℝ) +
      ((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))) ω).toNNReal : ℝ) + Δ) / I.β =
      (((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert va))) ω).toNNReal : ℝ) +
      ((spatialKernel (I.Q F) (RealizedAccess.cell I o ⁻¹'
        RealizedAccess.testCells (designAt hPF hp hMoment hμ I o) I o
          ((designAt hPF hp hMoment hμ I o).type t')
          (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert va)))) ∪ phaseSet I)
        (RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (vertexCell hPF hp hMoment hμ I o (γ.getVert vb))) ω).toNNReal : ℝ)) / I.β +
        Δ / I.β := by
    rw [add_div]
  linarith

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
