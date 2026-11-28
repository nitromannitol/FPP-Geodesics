/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.TunnelBound
import Mathlib.Tactic

/-! # Two consecutive selected cuts

For two consecutive cuts of the source extraction:
* their visits are ordered and on the walk;
* the piece between them has diameter at most `2K = 200(R+1) ≤ Q/4`;
* their two mark cells are different (the marks are `K` apart) and both lie within
  `2K + H + 1 ≤ 100 Q` of the first cut's cell, so the center error dominates both mark errors
  (`cut_pair_geometry`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

theorem floor_ne_of_dist {Y Z : Fin 2 → ℝ} (h : 1 ≤ dist Y Z) :
    (⌊Y 0⌋, ⌊Y 1⌋) ≠ (⌊Z 0⌋, ⌊Z 1⌋) := by
  intro he
  obtain ⟨h0, h1⟩ := Prod.mk.inj he
  have a0 := Int.abs_sub_lt_one_of_floor_eq_floor h0
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have hlt : dist Y Z < 1 := by
    rw [dist_pi_lt_iff one_pos]
    intro j
    fin_cases j
    · rw [Real.dist_eq]; exact a0
    · rw [Real.dist_eq]; exact a1
  linarith

theorem floor_mem_cellBox {Y Z : Fin 2 → ℝ} {B : ℝ} {R : ℕ} (h : dist Y Z ≤ B) (hB : 1 ≤ B)
    (hR : 2 * B ≤ R) : (⌊Y 0⌋, ⌊Y 1⌋) ∈ cellBox (⌊Z 0⌋, ⌊Z 1⌋) R := by
  rw [mem_cellBox]
  have h0 := (dist_le_pi_dist Y Z 0).trans h
  have h1 := (dist_le_pi_dist Y Z 1).trans h
  rw [Real.dist_eq] at h0 h1
  have e0 := floor_sub_abs_le h0 hB
  have e1 := floor_sub_abs_le h1 hB
  constructor
  · exact_mod_cast e0.trans hR
  · exact_mod_cast e1.trans hR

/-- **Two consecutive selected cuts.** -/
theorem cut_pair_geometry (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hreg : ω ∈ regular hPF hp hMoment hμ I) (i : ℕ) (hi0 : i < N) (hi1 : i + 1 < N) :
    cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i ≤
        cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) (i + 1) ∧
      cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) (i + 1) ≤
        γ.length ∧
      (∀ k, cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i ≤ k →
        k ≤ cutVisit (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) (i + 1) →
        ‖sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert k)) -
          sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit
            (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i)))‖ ≤
          (sourceQ p : ℝ) / 4) ∧
      (RealizedAccess.markError hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
              (marks.time (⟨i, hi0⟩ : Fin N).succ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
              (marks.time (⟨i, hi0⟩ : Fin N).succ) 1⌋) ω : ℝ) +
        (RealizedAccess.markError hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
              (marks.time (⟨i + 1, hi1⟩ : Fin N).succ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ
              (marks.time (⟨i + 1, hi1⟩ : Fin N).succ) 1⌋) ω : ℝ) ≤
        (errorAt hPF hp hMoment hμ I o (γ.getVert (cutVisit
          (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg) i)) ω : ℝ) := by
  have hK : (fineAt hPF hp hMoment hμ I o).K =
      100 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := rfl
  have hH : (fineAt hPF hp hMoment hμ I o).H =
      ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) / 2 := rfl
  have hR0 : (0 : ℝ) ≤ ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hHK : (fineAt hPF hp hMoment hμ I o).H ≤ (fineAt hPF hp hMoment hμ I o).K := by
    rw [hH, hK]; linarith
  have hQ : (sourceQ p : ℝ) =
      10000 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := by
    unfold sourceQ; push_cast; ring
  set cuts := cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hreg with hcuts
  have hab := (cutVisit_lt cuts hi1).le
  have hvb := cutVisit_le_length cuts (i + 1)
  have hc0 := cutVisit_cast cuts hi0
  have hc1 := cutVisit_cast cuts hi1
  have hcut := cuts.piece_diameter hHK ⟨i, hi0⟩ ⟨i + 1, hi1⟩ rfl
    (s := (cutVisit cuts (i + 1) : ℝ)) (t := (cutVisit cuts i : ℝ))
    ⟨by rw [hc1]; exact_mod_cast (cuts.increasing (show (⟨i, hi0⟩ : Fin N) < ⟨i + 1, hi1⟩ from
      Fin.mk_lt_mk.2 (Nat.lt_succ_self i))).le, by rw [hc1]⟩
    ⟨by rw [hc0], by rw [hc0]; exact_mod_cast (cuts.increasing (show (⟨i, hi0⟩ : Fin N) <
      ⟨i + 1, hi1⟩ from Fin.mk_lt_mk.2 (Nat.lt_succ_self i))).le⟩
  refine ⟨hab, hvb, ?_, ?_⟩
  · intro k hk1 hk2
    have hd := cuts.piece_diameter hHK ⟨i, hi0⟩ ⟨i + 1, hi1⟩ rfl
      (s := (k : ℝ)) (t := (cutVisit cuts i : ℝ))
      ⟨by rw [← hc0]; exact_mod_cast hk1, by rw [← hc1]; exact_mod_cast hk2⟩
      ⟨by rw [← hc0], by rw [← hc1]; exact_mod_cast hab⟩
    rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast, dist_eq_norm] at hd
    rw [hQ]
    linarith
  · -- the two mark cells
    have hm1 : dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts i))
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time (⟨i, hi0⟩ : Fin N).succ)) ≤
        (fineAt hPF hp hMoment hμ I o).H := by
      rw [hc0]; exact cuts.near_mark ⟨i, hi0⟩
    have hm2 : dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts (i + 1)))
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ
          (marks.time (⟨i + 1, hi1⟩ : Fin N).succ)) ≤ (fineAt hPF hp hMoment hμ I o).H := by
      rw [hc1]; exact cuts.near_mark ⟨i + 1, hi1⟩
    have hstep : dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ
          (marks.time (⟨i + 1, hi1⟩ : Fin N).succ))
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time (⟨i, hi0⟩ : Fin N).succ)) =
        (fineAt hPF hp hMoment hμ I o).K := marks.step ⟨i + 1, hi1⟩
    set X0 := Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts i) with hX0
    set X1 := Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts (i + 1)) with hX1
    set Y1 := Geometry.walkCoordinates (sourceFrame I o) I.n γ
      (marks.time (⟨i, hi0⟩ : Fin N).succ) with hY1
    set Y2 := Geometry.walkCoordinates (sourceFrame I o) I.n γ
      (marks.time (⟨i + 1, hi1⟩ : Fin N).succ) with hY2
    have t1 := dist_comm X0 Y1
    have t2 := dist_triangle Y2 X1 X0
    have t3 := dist_comm X1 Y2
    have hb1 : dist Y1 X0 ≤ 300 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := by
      linarith
    have hb2 : dist Y2 X0 ≤ 300 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := by
      linarith
    have hne := floor_ne_of_dist (Y := Y2) (Z := Y1) (by rw [hstep, hK]; linarith)
    have hR : 2 * (300 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1)) ≤
        ((designAt hPF hp hMoment hμ I o).localRadius : ℝ) := by
      change _ ≤ ((100 * sourceQ p : ℕ) : ℝ)
      push_cast
      linarith
    have hin1 := floor_mem_cellBox hb1 (by linarith) hR
    have hin2 := floor_mem_cellBox hb2 (by linarith) hR
    have hsite : siteVec (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) •
        toPlane (γ.getVert (cutVisit cuts i))))) = (⌊X0 0⌋, ⌊X0 1⌋) := by
      rw [siteVec_siteOf, hX0, Geometry.walkCoordinates_natCast]
    have hsub : ({(⌊Y1 0⌋, ⌊Y1 1⌋), (⌊Y2 0⌋, ⌊Y2 1⌋)} : Finset (ℤ × ℤ)) ⊆
        cellBox (siteVec (siteOf (sourceFrame I o ((1 / (I.n : ℝ)) •
          toPlane (γ.getVert (cutVisit cuts i)))))) (designAt hPF hp hMoment hμ I o).localRadius := by
      rw [hsite]
      intro w hw
      rcases Finset.mem_insert.1 hw with h | h
      · exact h ▸ hin1
      · exact (Finset.mem_singleton.1 h) ▸ hin2
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun w => (RealizedAccess.markError hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o)
        I o w ω : ℝ)) (fun _ _ _ => NNReal.coe_nonneg _)
    rw [Finset.sum_pair hne.symm] at h
    unfold errorAt RealizedAccess.error
    push_cast
    exact h

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
