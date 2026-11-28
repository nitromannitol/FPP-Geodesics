/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.HorizontalArc
import Mathlib.Tactic

/-! # The horizontal wall tuple

When the terminal fine test succeeds, only walls are candidates. A good terminal arc moves forward
in the first source coordinate by at least `(H − 9ϱ)/2` (`forward_of_terminalGood`). The walk
segment from `⌈t_H⌉` to `⌊b⌋` crosses the levels `L_j = ⌈x₀(⌈t_H⌉)⌉ + 2 + j (sep + 10)` by more
than one, so it meets wall `L_j` at an actual candidate (`exists_meet_on_segment` with `t = 0`).
That candidate's first coordinate is within `s/500` of `L_j` (`road_strip`). Distinct levels are
`sep + 10` apart, so the cells are more than `sep` apart. The arc after `t_H` stays in the closed
`H`-ball around the mark, so every cell is within `H + 1 ≤ R` of the mark's cell
(`wall_tuple_core`). For the source data, `horizontal_candidate_wall_of` takes the predicate of
the chosen frame as a hypothesis, which the choice of the frame supplies.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

section Core

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- Two points within `1/2000` of levels at distance at least `sep + 10` are more than
`sep + 2` apart. -/
theorem sep_of_levels {x x' L L' sep : ℝ} (hx : |x - L| ≤ 1 / 2000) (hx' : |x' - L'| ≤ 1 / 2000)
    (hL : sep + 10 ≤ |L' - L|) : sep + 2 < |x' - x| := by
  have h := abs_sub_le L' x' L
  have h2 := abs_sub_le x' x L
  rw [abs_sub_comm] at hx'
  have h3 : |x - L| = |L - x| := abs_sub_comm _ _
  linarith [abs_sub_comm x L]

/-- The walk segment `[k_s, k_b]` crossing the level `L` gives an actual wall candidate near `L`. -/
theorem wall_level_candidate (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (m : ℕ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {Mf : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length Mf) {a b ts : ℝ} (hts_eq : terminalStart I o γ ch.H a b = ts)
    (ha_ts : a < ts) {ks kb : ℕ} (hks : ts ≤ ks) (hkb : (kb : ℝ) ≤ b) (hkbl : kb ≤ γ.length)
    (hkk : ks ≤ kb) (L : ℤ) (hlow : srcWalk I o γ ks 0 ≤ (L : ℝ) - 1)
    (hhigh : (L : ℝ) + 1 ≤ srcWalk I o γ kb 0) :
    ∃ k ∈ cutCandidates I o m γ ch fp a b ω,
      |srcWalk I o γ k 0 - (L : ℝ)| ≤ (I.plan.g.s : ℝ) / 500 := by
  have hcoord : ∀ k : ℕ, coordForm I o 0 (toPlane (γ.getVert k)) = srcWalk I o γ k 0 := by
    intro k
    rw [coordForm_apply, srcWalk, Geometry.walkCoordinates_natCast]
  obtain ⟨k, hk1, hk2, u, hu⟩ := exists_meet_on_segment I o hT hdiv γ hkk hkbl 0 L
    (Or.inr ⟨by rw [hcoord]; exact hlow, by rw [hcoord]; exact hhigh⟩)
  have hstrip := road_strip I o hT hdiv 0 L u
  rw [hu, hcoord] at hstrip
  have hk1' : ts ≤ (k : ℝ) := hks.trans (by exact_mod_cast hk1)
  exact ⟨k, mem_cutCandidates_of_meet I o hT hdiv m γ ch fp a b (crossLabel 0 L) k
    (by omega) (lt_of_lt_of_le ha_ts hk1')
    ((by exact_mod_cast hk2 : (k : ℝ) ≤ kb).trans hkb) (hts_eq ▸ hk1') (fun _ => rfl) u hu,
    hstrip⟩

theorem wall_tuple_core (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (m : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (ch : ExtractionChoices) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.K 0 γ.length N) (i : Fin N)
    (D : AccessDesign) (hHK : ch.H < ch.K) (hHR : ch.H + 2 ≤ D.markRadius)
    (hfit : ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) + 20 ≤ (ch.H - 9 * ch.ϱ) / 2)
    (hfwd : 0 ≤ terminalStart I o γ ch.H (marks.time i.castSucc) (marks.time i.succ) →
      terminalStart I o γ ch.H (marks.time i.castSucc) (marks.time i.succ) < marks.time i.succ →
      ‖srcWalk I o γ (marks.time i.succ) -
          srcWalk I o γ (terminalStart I o γ ch.H (marks.time i.castSucc) (marks.time i.succ))‖ ≤
        2 * (srcWalk I o γ (marks.time i.succ) 0 -
          srcWalk I o γ (terminalStart I o γ ch.H (marks.time i.castSucc) (marks.time i.succ)) 0) +
        9 * ch.ϱ) :
    ∃ J ∈ separatedTuples D, ∀ j : Fin (D.candidates : ℕ),
      ∃ k ∈ cutCandidates I o m γ ch fp (marks.time i.castSucc) (marks.time i.succ) ω,
        (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 0⌋,
          ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 1⌋) =
        (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 0⌋,
          ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 1⌋) +
          markOffset D.markRadius (J j) := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hs0 : (0 : ℝ) ≤ I.plan.g.s := by exact_mod_cast I.plan.g.s_pos.le
  have hspeed : ∀ s t : ℝ, dist (srcWalk I o γ s) (srcWalk I o γ t) ≤ |s - t| :=
    walk_speed_le_one I o hfine γ
  have hab : marks.time i.castSucc < marks.time i.succ := marks.increasing Fin.castSucc_lt_succ
  have ha0 : 0 ≤ marks.time i.castSucc := by
    have h' := marks.increasing.monotone (Fin.zero_le i.castSucc)
    rwa [marks.first] at h'
  have hblen : marks.time i.succ ≤ γ.length :=
    (marks.increasing.monotone (Fin.le_last i.succ)).trans marks.last_le
  have hK : dist (srcWalk I o γ (marks.time i.castSucc)) (srcWalk I o γ (marks.time i.succ)) =
      ch.K := by
    rw [dist_comm]
    exact marks.step i
  generalize marks.time i.castSucc = a at hab ha0 hK hfwd ⊢
  generalize marks.time i.succ = b at hab hblen hK hfwd ⊢
  have hsep0 : (0 : ℝ) ≤ D.separation := Nat.cast_nonneg _
  have hc1 : (1 : ℝ) ≤ ((D.candidates : ℕ) : ℝ) := by exact_mod_cast D.candidates.pos
  have hΔle : (D.separation : ℝ) + 10 ≤ ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) :=
    le_mul_of_one_le_left (by linarith) hc1
  have hMf : 1 ≤ Mf := by
    by_contra h
    push Not at h
    have hl : (γ.length : ℝ) = 0 := by
      have h1 := fp.last
      have h2 := fp.first
      have h0 : (Fin.last Mf) = 0 := Fin.ext (by simp; omega)
      rw [h0, h2] at h1
      linarith
    linarith
  have hϱ0 : 0 ≤ ch.ϱ := by
    have h := fp.trace_ball ⟨0, hMf⟩ (fp.time (⟨0, hMf⟩ : Fin Mf).castSucc)
      ⟨le_rfl, (fp.increasing (Fin.castSucc_lt_succ (i := ⟨0, hMf⟩))).le⟩
    rwa [dist_self] at h
  have hH40 : (40 : ℝ) ≤ ch.H := by linarith
  obtain ⟨hts_mem, hts_dist⟩ := terminalStart_spec I o γ (H := ch.H) hab.le (by linarith)
    (hHK.le.trans_eq hK.symm)
  obtain ⟨ts, hts_eq⟩ : ∃ ts, terminalStart I o γ ch.H a b = ts := ⟨_, rfl⟩
  rw [hts_eq] at hts_mem hts_dist hfwd
  have hts_dist' : dist (srcWalk I o γ ts) (srcWalk I o γ b) = ch.H := hts_dist
  have ha_ts : a < ts := by
    rcases eq_or_lt_of_le hts_mem.1 with h | h
    · exfalso
      rw [← h] at hts_dist'
      linarith
    · exact h
  have hts_b : ts < b := by
    rcases eq_or_lt_of_le hts_mem.2 with h | h
    · exfalso
      rw [h, dist_self] at hts_dist'
      linarith
    · exact h
  have hts0 : 0 ≤ ts := ha0.trans ha_ts.le
  have hfwd' := hfwd hts0 hts_b
  rw [← dist_eq_norm, dist_comm, hts_dist'] at hfwd'
  have hks1 : ts ≤ (⌈ts⌉₊ : ℝ) := Nat.le_ceil ts
  have hks2 : (⌈ts⌉₊ : ℝ) < ts + 1 := Nat.ceil_lt_add_one hts0
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hkb1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
  have hkb2 : b < ⌊b⌋₊ + 1 := Nat.lt_floor_add_one b
  have hkbl : ⌊b⌋₊ ≤ γ.length := by
    have h' : (⌊b⌋₊ : ℝ) ≤ γ.length := hkb1.trans hblen
    exact_mod_cast h'
  have hkk : ⌈ts⌉₊ ≤ ⌊b⌋₊ := by
    by_contra hc
    push Not at hc
    have h1 : (⌊b⌋₊ : ℝ) + 1 ≤ ⌈ts⌉₊ := by exact_mod_cast hc
    have h2 := hspeed ts b
    rw [hts_dist', abs_of_nonpos (by linarith)] at h2
    linarith
  -- the first coordinate at the two integer ends
  have hxs : |srcWalk I o γ ⌈ts⌉₊ 0 - srcWalk I o γ ts 0| ≤ 1 := by
    have h1 := hspeed (⌈ts⌉₊ : ℝ) ts
    rw [abs_of_nonneg (by linarith)] at h1
    have h2 := (norm_le_pi_norm (srcWalk I o γ ⌈ts⌉₊ - srcWalk I o γ ts) 0).trans
      ((dist_eq_norm _ _).symm.le.trans h1)
    rw [Pi.sub_apply, Real.norm_eq_abs] at h2
    linarith
  have hxb : |srcWalk I o γ ⌊b⌋₊ 0 - srcWalk I o γ b 0| ≤ 1 := by
    have h1 := hspeed (⌊b⌋₊ : ℝ) b
    rw [abs_of_nonpos (by linarith)] at h1
    have h2 := (norm_le_pi_norm (srcWalk I o γ ⌊b⌋₊ - srcWalk I o γ b) 0).trans
      ((dist_eq_norm _ _).symm.le.trans h1)
    rw [Pi.sub_apply, Real.norm_eq_abs] at h2
    linarith
  have hrise : ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) + 18 ≤
      srcWalk I o γ ⌊b⌋₊ 0 - srcWalk I o γ ⌈ts⌉₊ 0 := by
    have e1 := abs_le.mp hxs
    have e2 := abs_le.mp hxb
    linarith
  set c := ⌈srcWalk I o γ ⌈ts⌉₊ 0⌉ with hc
  have hc1' := Int.le_ceil (srcWalk I o γ ⌈ts⌉₊ 0)
  have hc2' := Int.ceil_lt_add_one (srcWalk I o γ ⌈ts⌉₊ 0)
  have hcand : ∀ j : Fin (D.candidates : ℕ), ∃ k ∈ cutCandidates I o m γ ch fp a b ω,
      |srcWalk I o γ k 0 - ((c + 2 + (j : ℤ) * ((D.separation : ℤ) + 10) : ℤ) : ℝ)| ≤
        (I.plan.g.s : ℝ) / 500 := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ ((D.candidates : ℕ) : ℝ) := by
      have h' : (j : ℕ) + 1 ≤ (D.candidates : ℕ) := j.isLt
      exact_mod_cast h'
    have hjΔ := mul_le_mul_of_nonneg_right hj (show (0 : ℝ) ≤ (D.separation : ℝ) + 10 by
      linarith)
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) * ((D.separation : ℝ) + 10) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hLr : ((c + 2 + (j : ℤ) * ((D.separation : ℤ) + 10) : ℤ) : ℝ) =
        (c : ℝ) + 2 + ((j : ℕ) : ℝ) * ((D.separation : ℝ) + 10) := by
      push_cast; ring
    exact wall_level_candidate I o hT hdiv m γ ch fp hts_eq ha_ts hks1 hkb1 hkbl hkk _
      (by rw [hLr]; linarith) (by rw [hLr]; linarith)
  choose kf hkf using hcand
  have hsmall : (I.plan.g.s : ℝ) / 500 ≤ 1 / 2000 := by linarith
  have hball : ∀ j, dist (srcWalk I o γ (kf j)) (srcWalk I o γ b) ≤ ch.H := by
    intro j
    have hmem := (hkf j).1
    simp only [cutCandidates, Finset.mem_filter] at hmem
    exact dist_le_of_terminalStart_le I o γ (by linarith) hmem.2.1.le hmem.2.2.1
      (hts_eq ▸ hmem.2.2.2.1)
  let off : Fin (D.candidates : ℕ) → ℤ × ℤ := fun j =>
    (⌊srcWalk I o γ (kf j) 0⌋, ⌊srcWalk I o γ (kf j) 1⌋) -
      (⌊srcWalk I o γ b 0⌋, ⌊srcWalk I o γ b 1⌋)
  have hmem : ∀ j, off j ∈ markOffsets D.markRadius := by
    intro j
    have hd := hball j
    have h0 := norm_le_pi_norm (srcWalk I o γ (kf j) - srcWalk I o γ b) 0
    have h1 := norm_le_pi_norm (srcWalk I o γ (kf j) - srcWalk I o γ b) 1
    rw [← dist_eq_norm] at h0 h1
    rw [Pi.sub_apply, Real.norm_eq_abs] at h0 h1
    simp only [markOffsets, off, mem_cellBox, Prod.fst_sub, Prod.snd_sub, sub_zero]
    exact ⟨abs_floor_sub_le (by linarith), abs_floor_sub_le (by linarith)⟩
  let J : Fin (D.candidates : ℕ) → Fin (markOffsets D.markRadius).card :=
    fun j => (markOffsets D.markRadius).equivFin ⟨off j, hmem j⟩
  have hJ : ∀ j, markOffset D.markRadius (J j) = off j := by
    intro j
    simp only [markOffset, J, Equiv.symm_apply_apply]
  refine ⟨J, ?_, fun j => ⟨kf j, (hkf j).1, ?_⟩⟩
  · simp only [separatedTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j j' hjj'
    rw [hJ, hJ]
    simp only [off, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
    refine lt_max_of_lt_left (lt_abs_floor_sub ?_)
    have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hjj' (Fin.ext h)
    have hlev : (D.separation : ℝ) + 10 ≤
        |((c + 2 + (j' : ℤ) * ((D.separation : ℤ) + 10) : ℤ) : ℝ) -
          ((c + 2 + (j : ℤ) * ((D.separation : ℤ) + 10) : ℤ) : ℝ)| := by
      push_cast
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hlt
        have hm := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ (D.separation : ℝ) + 10 by
          linarith)
        rw [le_abs]
        left
        linarith
      · have hle : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
        have hm := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ (D.separation : ℝ) + 10 by
          linarith)
        rw [le_abs]
        right
        linarith
    have h := sep_of_levels ((hkf j).2.trans hsmall) ((hkf j').2.trans hsmall) hlev
    rwa [abs_sub_comm] at h
  · rw [hJ]
    simp only [off]
    abel

end Core

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The horizontal wall tuple for the source data**, under the predicate of the chosen frame. -/
theorem horizontal_candidate_wall_of
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hpred : FramePred hPF hp hMoment hμ I)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) (i : Fin N)
    (hgood : terminalGood I o γ (fineAt hPF hp hMoment hμ I o) fp (marks.time i.castSucc)
      (marks.time i.succ)) :
    ∃ J ∈ separatedTuples (designAt hPF hp hMoment hμ I o),
      ∀ j : Fin ((designAt hPF hp hMoment hμ I o).candidates : ℕ),
        ∃ k ∈ cutCandidates I o (candidatesAt hPF hp hMoment hμ I) γ
            (fineAt hPF hp hMoment hμ I o) fp (marks.time i.castSucc) (marks.time i.succ) ω,
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 1⌋) =
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 1⌋) +
            markOffset (designAt hPF hp hMoment hμ I o).markRadius (J j) := by
  have hH : (fineAt hPF hp hMoment hμ I o).H =
      ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) / 2 := rfl
  have hK : (fineAt hPF hp hMoment hμ I o).K =
      100 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := rfl
  have hD : designAt hPF hp hMoment hμ I o =
      sourceDesign p I.plan.g o 66 (sourceCandidates p) := rfl
  have hm4 : 4 ≤ sourceCandidates p := le_max_left _ _
  have hm4r : (4 : ℝ) ≤ sourceCandidates p := by exact_mod_cast hm4
  have hRr : ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) =
      5495530100 * (sourceCandidates p : ℝ) := by
    rw [candidateRadius_66]
    push_cast
    ring
  have hc : ((sourceDesign p I.plan.g o 66 (sourceCandidates p)).candidates : ℕ) =
      sourceCandidates p := max_eq_right hm4
  have hϱσ : (fineAt hPF hp hMoment hμ I o).ϱ ≤ (fineAt hPF hp hMoment hμ I o).σ / 1000 :=
    min_le_right _ _
  have hσ : (fineAt hPF hp hMoment hμ I o).σ = 1 / ((I.plan.phaseSize : ℕ) : ℝ) := rfl
  have hm1 : (1 : ℝ) ≤ ((I.plan.phaseSize : ℕ) : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
  have hσ1 : (fineAt hPF hp hMoment hμ I o).σ ≤ 1 := by
    rw [hσ, div_le_one (by linarith)]
    exact hm1
  have hϱ1 : (fineAt hPF hp hMoment hμ I o).ϱ ≤ 1 := by linarith
  have hblen : marks.time i.succ ≤ γ.length :=
    (marks.increasing.monotone (Fin.le_last i.succ)).trans marks.last_le
  refine wall_tuple_core I o (roadsTracked_of_regular hPF hp hMoment hμ I hω o) hdiv hfine
    _ γ _ fp marks i _ ?_ ?_ ?_
    (fun h0 h1 => forward_of_terminalGood hPF hp hMoment hμ I hpred o γ fp hgood h0 h1 hblen)
  · rw [hH, hK, hRr]
    linarith
  · rw [hH, hD]
    change ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) / 2 + 2 ≤
      ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ)
    rw [hRr]
    linarith
  · rw [hH, hD, hc, sourceDesign_separation, hRr]
    push_cast
    linarith

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
