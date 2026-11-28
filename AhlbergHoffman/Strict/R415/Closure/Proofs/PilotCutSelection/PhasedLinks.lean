/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedPieceLinks
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Subdivision
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Crossing
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Side
import Mathlib.Tactic

/-! # The phased link sum of an unmarked piece

These are the bound of the link sum by vertex bounds (`phasedLinkSum_le_of_vertex_bounds`) and the
link bound of an unmarked piece (`phased_unmarked_piece_link`), for the phased row values and
effective gauges.
* The crossings and the subdivision are unchanged (`exists_subdivision`,
  `exists_crossing_of_lattice_path`).
* The final algebra is the phased row sum, taken here as the hypothesis `PhasedSum`.
* The wall contacts are needed only at the two cuts of the piece, as explicit occurrences `a, b`,
  not as a record over all cuts.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Integrator.PieceLinks Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The phased row sum, for one wall family, starting column, row and sample. -/
def PhasedSum (I : Run P p S) (w : WorldKey) (j row : ℤ) (ω : I.Ω) : Prop :=
  ∀ (m : ℕ) (u Q : ℕ → ℝ)
    (c : ∀ ν : ℕ, ν < m → Links.Crossing I w (j + ν) ((row : ℝ) / I.plan.phaseSize) ω),
    (∀ ν (hν : ν < m), (c ν hν).leftOccurrence = u ν) →
    (∀ ν (hν : ν < m), (c ν hν).rightOccurrence = u (ν + 1)) →
    (∀ ν (hν : ν < m),
      ((metricGraphWalkCost (Gauges.environment I w ω) (c ν hν).path : ℝ) -
        I.f.h (walkPoint (Links.wall I w (j + ν + 1) ω) (c ν hν).rightOccurrence -
          walkPoint (Links.wall I w (j + ν) ω) (c ν hν).leftOccurrence)) = Q ν) →
    (∑ ν ∈ range m, Improvement.phasedRowValue hPF hp hMoment hμ I w (j + ν) row ω / I.β) ≤
      ((∑ ν ∈ range m, Q ν) -
        phasedEffectiveGauge hPF hp hMoment hμ I w (j + m) ((row : ℝ) / I.plan.phaseSize) ω
          (u m) +
        phasedEffectiveGauge hPF hp hMoment hμ I w j ((row : ℝ) / I.plan.phaseSize) ω (u 0)) /
        I.β

/-- The phased per-piece comparison from ordered physical bounds. -/
theorem phasedLinkSum_le_of_vertex_bounds (I : Run P p S) (w : WorldKey) (ω : I.Ω)
    (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) (offset : ℤ → ℝ) (ρ ε draw : ℝ)
    (hρ : 2 * ρ < 1) (hε : 0 ≤ ε) (hd : 0 ≤ draw)
    (hallow : ε + draw ≤ (I.plan.g.s : ℝ) / 20)
    (hW : ∀ j : ℤ, TrackedWall φ I.n j (offset j) ρ (Links.wall I w j ω))
    (hcol : ∀ (j : ℤ) (u : ℝ),
      |(Links.coordinates I w (walkPoint (Links.wall I w j ω) u)).1 -
        Links.columnCoordinate I w j * (1 - (I.plan.g.s : ℝ)^2)| ≤ ε)
    {x y : ℤ × ℤ} (q : grid.Walk x y) (j row : ℤ) (m : ℕ) (hm : 0 < m)
    (a b : ℤ) (hx : x = (Links.wall I w j ω).1.1 a)
    (hy : y = (Links.wall I w (j + m) ω).1.1 b)
    (hclock : ∀ (v t : ℤ),
      |(Links.coordinates I w (walkPoint (Links.wall I w v ω) t)).2 -
        (row : ℝ) / I.plan.phaseSize| ≤ (I.plan.g.s : ℝ) / 50 →
      |(Links.wall I w v ω).1.2 t - (Links.wall I w v ω).1.2
        (Links.center I w v ((row : ℝ) / I.plan.phaseSize) ω)| ≤ (I.plan.g.s : ℝ) / 25)
    (hband : ∀ i ≤ q.length,
      |(Links.coordinates I w (toPlane (q.getVert i))).2 -
        (row : ℝ) / I.plan.phaseSize| ≤ (I.plan.g.s : ℝ) / 50)
    (hdraw : ∀ i k, i ≤ k → k ≤ q.length →
      (Links.coordinates I w (toPlane (q.getVert i))).1 - draw ≤
        (Links.coordinates I w (toPlane (q.getVert k))).1)
    (hsum : PhasedSum hPF hp hMoment hμ I w j row ω) :
    (∑ ν ∈ range m, Improvement.phasedRowValue hPF hp hMoment hμ I w (j + ν) row ω / I.β) ≤
      (((walkCost (Gauges.environment I w ω) q : ℝ) - I.f.h (toPlane y - toPlane x)) -
        phasedEffectiveGauge hPF hp hMoment hμ I w (j + m) ((row : ℝ) / I.plan.phaseSize) ω b +
        phasedEffectiveGauge hPF hp hMoment hμ I w j ((row : ℝ) / I.plan.phaseSize) ω a) /
        I.β := by
  obtain ⟨k, r, hkmono, hk0, hkm, hr0, hrm, hspec⟩ := exists_subdivision φ I.n
    (by positivity) ρ hρ (fun j => Links.wall I w j ω) offset hW q j m hm a b hx hy
  have hk (ν : ℕ) : k ν ≤ k (ν + 1) := hkmono (Nat.le_succ _)
  have he (ν : ℕ) (hν : ν ≤ m) :
      walkPoint (Links.wall I w (j + ν) ω) (r ν) = toPlane (q.getVert (k ν)) := by
    rw [Roads.walkPoint_int, ← (hspec ν hν).2]
  have hex (ν : ℕ) (hν : ν < m) :
      ∃ c : Links.Crossing I w (j + ν) ((row : ℝ) / I.plan.phaseSize) ω,
        c.leftOccurrence = r ν ∧ c.rightOccurrence = r (ν + 1) ∧
        metricGraphWalkCost (Gauges.environment I w ω) c.path =
          walkCost (Gauges.environment I w ω) (Geometry.walkPiece q (hk ν)) := by
    have hj : j + (ν : ℤ) + 1 = j + (ν + 1 : ℕ) := by push_cast; ring
    have hkk := hk ν
    apply exists_crossing_of_lattice_path I w (j + ν) ((row : ℝ) / I.plan.phaseSize) ω
      (Geometry.walkPiece q (hk ν)) (r ν) (r (ν + 1))
      (hspec ν hν.le).2 (by rw [hj]; exact (hspec (ν + 1) (by omega)).2)
      ε draw hε hd hallow (hcol _ _)
      (by
        simpa only [Links.columnCoordinate, Int.cast_add, Int.cast_natCast, Int.cast_one,
          Nat.cast_add, Nat.cast_one, add_assoc, sub_add_eq_add_sub] using
          hcol (j + (ν + 1 : ℕ)) (r (ν + 1))) hclock
    · intro i hi
      have hi' : i ≤ k (ν + 1) - k ν := hi.trans (by
        rw [Geometry.walkPiece_length q (hk ν) (hspec (ν + 1) (by omega)).1])
      rw [walkPiece_getVert q (hk ν) i hi']
      exact hband _ (by have := (hspec (ν + 1) (by omega)).1; omega)
    · intro i l hil hl
      have hl' : l ≤ k (ν + 1) - k ν := hl.trans (by
        rw [Geometry.walkPiece_length q (hk ν) (hspec (ν + 1) (by omega)).1])
      rw [walkPiece_getVert q (hk ν) i (hil.trans hl'), walkPiece_getVert q (hk ν) l hl']
      exact hdraw _ _ (by omega) (by have := (hspec (ν + 1) (by omega)).1; omega)
  let c (ν : ℕ) (hν : ν < m) := Classical.choose (hex ν hν)
  have hcs (ν : ℕ) (hν : ν < m) := Classical.choose_spec (hex ν hν)
  let Q (ν : ℕ) := Extraction.rawCost (Gauges.environment I w ω) I.f.h q (k ν) (k (ν + 1))
  have hcost (ν : ℕ) (hν : ν < m) :
      ((metricGraphWalkCost (Gauges.environment I w ω) (c ν hν).path : ℝ) -
        I.f.h (walkPoint (Links.wall I w (j + ν + 1) ω) (c ν hν).rightOccurrence -
          walkPoint (Links.wall I w (j + ν) ω) (c ν hν).leftOccurrence)) = Q ν := by
    rw [(hcs ν hν).2.2]
    rw [(hcs ν hν).1, (hcs ν hν).2.1]
    have hj : j + (ν : ℤ) + 1 = j + (ν + 1 : ℕ) := by push_cast; ring
    rw [hj, he ν hν.le, he (ν + 1) (by omega), Geometry.walkPiece_cost]
    rfl
  have hb := hsum m (fun ν => (r ν : ℝ)) Q c
    (fun ν hν => (hcs ν hν).1) (fun ν hν => (hcs ν hν).2.1) hcost
  have ht := Extraction.sum_rawCost_eq (Gauges.environment I w ω) I.f.h q k m
  simp only [hk0, hkm, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at ht
  change (∑ ν ∈ range m, Q ν) = _ at ht
  rw [ht, hk0, hkm, Geometry.walkCost_take_zero, Geometry.walkCost_take_length] at hb
  simpa only [hr0, hrm, NNReal.coe_zero, sub_zero] using hb

/-- **The phased link sum of an unmarked piece**, with the two wall contacts of its cuts. -/
theorem phased_unmarked_piece_link (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) (ω : I.Ω)
    (hW : ∀ j : ℤ, TrackedWall (primaryFrame I o) I.n j
      (Gauges.phaseFraction I (Gauges.phase I (Gauges.wallCopy I (primaryWorld o) j) ω))
      ((I.plan.g.s : ℝ) / 500) (Links.wall I (primaryWorld o) j ω))
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H ϱ bb κ : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (primaryFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (primaryFrame I o) I.n γ)
      ϱ 0 γ.length Mf)
    (side : Recipes.Integrator.PieceLinks.Side (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb ϱ K H)
    (hMf : 0 < Mf) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 2) {Uf : Set Plane}
    (hU : ∀ x ∈ Uf, 0 ≤ primaryFrame I o x 0 ∧
      |primaryFrame I o x 1| ≤ κ * primaryFrame I o x 0)
    {i : ℕ} (hi : i < N - 1)
    (hm : i ∉ markedSet cuts fp μ Uf (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb)
    (a b : ℤ)
    (ha : γ.getVert (cutVisit cuts i) =
      (Links.wall I (primaryWorld o) (cutColumn cuts i) ω).1.1 a)
    (hb : γ.getVert (cutVisit cuts (i + 1)) =
      (Links.wall I (primaryWorld o) (cutColumn cuts (i + 1)) ω).1.1 b)
    (hsum : PhasedSum hPF hp hMoment hμ I (primaryWorld o) (cutColumn cuts i)
      (pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i) ω) :
    (∑ ν ∈ range (cutColumn cuts (i + 1) - cutColumn cuts i).toNat,
      Improvement.phasedRowValue hPF hp hMoment hμ I (primaryWorld o) (cutColumn cuts i + ν)
        (pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i) ω / I.β) ≤
      (rawCost (Gauges.environment I (primaryWorld o) ω) I.f.h γ (cutVisit cuts i)
          (cutVisit cuts (i + 1)) -
        phasedEffectiveGauge hPF hp hMoment hμ I (primaryWorld o) (cutColumn cuts (i + 1))
          ((pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i : ℝ) /
            I.plan.phaseSize) ω b +
        phasedEffectiveGauge hPF hp hMoment hμ I (primaryWorld o) (cutColumn cuts i)
          ((pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i : ℝ) /
            I.plan.phaseSize) ω a) / I.β := by
  let row := pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ)) bb i
  have hforward := cutColumn_lt_of_not_marked cuts fp hκ hκ' side.radius_nonneg
    side.radius_coarse side.coarse side.terminal hMf hU hi hm
  let m := (cutColumn cuts (i + 1) - cutColumn cuts i).toNat
  have hm0 : 0 < m := by dsimp only [m]; omega
  have hcol : cutColumn cuts i + (m : ℤ) = cutColumn cuts (i + 1) := by
    dsimp only [m]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hforward.le)]
    ring
  have hab : cutVisit cuts i ≤ cutVisit cuts (i + 1) := (cutVisit_lt cuts (by omega)).le
  let q := Geometry.walkPiece γ hab
  have hqLen : q.length = cutVisit cuts (i + 1) - cutVisit cuts i :=
    Geometry.walkPiece_length γ hab (cutVisit_le_length cuts _)
  have hqv (v : ℕ) (hv : v ≤ q.length) : q.getVert v = γ.getVert (cutVisit cuts i + v) :=
    walkPiece_getVert γ hab v (hqLen ▸ hv)
  have htime (v : ℕ) (hv : v ≤ q.length) :
      (cutVisit cuts i + v : ℕ) ∈ Set.Icc (cutVisit cuts i : ℕ) (cutVisit cuts (i + 1)) := by
    rw [hqLen] at hv
    constructor <;> omega
  have hb' : ∀ v ≤ q.length,
      |(Links.coordinates I (primaryWorld o) (toPlane (q.getVert v))).2 -
        (row : ℝ) / I.plan.phaseSize| ≤ (I.plan.g.s : ℝ) / 50 := by
    intro v hv
    have hh := unmarked_band cuts fp side.s_pos.le side.sigma_pos side.half_mesh
      side.radius_nonneg hi hm (t := (cutVisit cuts i + v : ℕ))
      ⟨by exact_mod_cast (htime v hv).1, by exact_mod_cast (htime v hv).2⟩
    rw [Geometry.walkCoordinates_natCast] at hh
    rw [hqv v hv, primary_coordinates]
    change |(I.plan.g.s : ℝ) * primaryFrame I o _ 0 + primaryFrame I o _ 1 -
      (row : ℝ) / I.plan.phaseSize| ≤ _
    change |transverse (I.plan.g.s : ℝ) _ - (1 / (I.plan.phaseSize : ℝ)) * (row : ℝ)| ≤ _ at hh
    simpa only [transverse, one_div, div_eq_mul_inv, one_mul, mul_comm] using hh.trans side.band
  have hd : ∀ v l, v ≤ l → l ≤ q.length →
      (Links.coordinates I (primaryWorld o) (toPlane (q.getVert v))).1 -
        4 * (1 - (I.plan.g.s : ℝ)^2) * ϱ ≤
          (Links.coordinates I (primaryWorld o) (toPlane (q.getVert l))).1 := by
    intro v l hvl hl
    have hv := hvl.trans hl
    have hh := (unmarked_submotion cuts fp hκ hMf hU hi hm
      (a := (cutVisit cuts i + v : ℕ)) (b' := (cutVisit cuts i + l : ℕ))
      (by exact_mod_cast (htime v hv).1)
      (by exact_mod_cast Nat.add_le_add_left hvl (cutVisit cuts i))
      (by exact_mod_cast (htime l hl).2)).1
    rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast] at hh
    rw [hqv v hv, hqv l hl, primary_coordinates, primary_coordinates]
    have hh' := mul_le_mul_of_nonneg_left hh (Recipes.Integrator.LinkCoding.MomentEstimates.geometry_d_pos I).le
    dsimp only at *
    nlinarith only [hh']
  obtain ⟨hcolW, hclock⟩ := primary_wall_bounds I hdiv o ω hW
  have hβ := phasedLinkSum_le_of_vertex_bounds hPF hp hMoment hμ I (primaryWorld o) ω
    (primaryFrame I o) (fun j => Gauges.phaseFraction I
      (Gauges.phase I (Gauges.wallCopy I (primaryWorld o) j) ω))
    ((I.plan.g.s : ℝ) / 500) ((I.plan.g.s : ℝ) / 500) (4 * (1 - (I.plan.g.s : ℝ)^2) * ϱ)
    (by linarith only [side.s_lt]) (div_nonneg side.s_pos.le (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num) (Recipes.Integrator.LinkCoding.MomentEstimates.geometry_d_pos I).le) side.radius_nonneg)
    side.draw hW
    (by simpa only [primaryWorld, Links.columnCoordinate_worldKey_zero] using hcolW) q
    (cutColumn cuts i) row m hm0 a b ha (by rw [hcol]; exact hb)
    (fun v t => hclock v _ t) hb' hd hsum
  have hcost : ((walkCost (Gauges.environment I (primaryWorld o) ω) q : ℝ) -
      I.f.h (toPlane (γ.getVert (cutVisit cuts (i + 1))) - toPlane (γ.getVert (cutVisit cuts i)))) =
      rawCost (Gauges.environment I (primaryWorld o) ω) I.f.h γ (cutVisit cuts i)
        (cutVisit cuts (i + 1)) := by
    rw [Geometry.walkPiece_cost]
    rfl
  rw [hcost, hcol] at hβ
  exact hβ

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
