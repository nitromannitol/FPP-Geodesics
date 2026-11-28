/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.AnnularCrossing
import Mathlib.Tactic

/-! # The annular candidate tuple

When the terminal fine test fails, both road families are admissible. With `Δ = sep + 10`,
the annuli `jΔ ≤ |x − X(b)| ≤ jΔ + 3` (`j = 1, …, m'`, `m'` the number of candidates) lie in the
terminal ball of radius `H` (`m' Δ + 10 ≤ H`). The walk crosses each of them after the terminal
start, and the crossing meets a realized access road at an actual candidate vertex
(`annulus_candidate`). Candidates of different annuli are more than `sep + 5` apart, so their
cells are more than `sep` apart (`sep_of_norm`), and every cell is within `H + 1 ≤ R` of the
mark's cell (`abs_floor_sub_le`). Their offsets form a separated tuple
(`annular_tuple_core`). For the source design `R = 5 495 530 100 m`, `H = R/2`,
`K = 100 (R + 1)`, `sep = 439 642 404` and `m' = m ≥ 4` (`annular_candidate_tuple_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The walk in source coordinates. -/
abbrev srcWalk (I : Run P p S) (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) : ℝ → Fin 2 → ℝ :=
  Geometry.walkCoordinates (sourceFrame I o) (I.n : ℝ) γ

/-! ### One candidate in each annulus -/

theorem annulus_candidate (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (m : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M)
    {a b : ℝ} (hgood : ¬ terminalGood I o γ ch fp a b)
    {ts : ℝ} (hts_eq : terminalStart I o γ ch.H a b = ts) (ha_ts : a ≤ ts)
    (hts : dist (srcWalk I o γ ts) (srcWalk I o γ b) = ch.H)
    {ks kb : ℕ} (hks : ts ≤ ks) (hkb : (kb : ℝ) ≤ b) (hkbl : kb ≤ γ.length) (hkk : ks ≤ kb)
    (hfks : ch.H - 1 ≤ dist (srcWalk I o γ ks) (srcWalk I o γ b))
    (hfkb : dist (srcWalk I o γ kb) (srcWalk I o γ b) ≤ 1)
    {r : ℝ} (hr1 : 1 ≤ r) (hrH : r + 5 ≤ ch.H) :
    ∃ k ∈ cutCandidates I o m γ ch fp a b ω,
      r - 1 < dist (srcWalk I o γ k) (srcWalk I o γ b) ∧
      dist (srcWalk I o γ k) (srcWalk I o γ b) < r + 4 := by
  have hspeed : ∀ s t : ℝ, dist (srcWalk I o γ s) (srcWalk I o γ t) ≤ |s - t| :=
    walk_speed_le_one I o hfine γ
  let f : ℕ → ℝ := fun k => dist (srcWalk I o γ k) (srcWalk I o γ b)
  have hf : ∀ k, |f (k + 1) - f k| ≤ 1 := by
    intro k
    have h1 := hspeed ((k + 1 : ℕ) : ℝ) (k : ℝ)
    have h2 := abs_dist_sub_le (srcWalk I o γ ((k + 1 : ℕ) : ℝ)) (srcWalk I o γ (k : ℝ))
      (srcWalk I o γ b)
    rw [show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring, abs_one] at h1
    exact h2.trans h1
  obtain ⟨k1, k2, hk1s, h12, hk2b, hf1, hf2, hbetween⟩ :=
    exists_annulus_crossing f hf hkk (r := r) (W := 3) (by norm_num)
      (show r + 3 ≤ dist (srcWalk I o γ ks) (srcWalk I o γ b) by linarith)
      (show dist (srcWalk I o γ kb) (srcWalk I o γ b) ≤ r by linarith)
  have hfar : r + 3 ≤ ‖srcWalk I o γ k1 - srcWalk I o γ b‖ := by
    have h' : r + 3 ≤ dist (srcWalk I o γ k1) (srcWalk I o γ b) := hf1
    rwa [dist_eq_norm] at h'
  have hnear : ‖srcWalk I o γ k2 - srcWalk I o γ b‖ ≤ r := by
    have h' : dist (srcWalk I o γ k2) (srcWalk I o γ b) ≤ r := hf2
    rwa [dist_eq_norm] at h'
  rw [Geometry.fin_two_norm] at hfar
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, r + 3 ≤ |srcWalk I o γ k1 t - srcWalk I o γ b t| := by
    rcases le_max_iff.mp hfar with h | h
    · exact ⟨0, by simpa only [Pi.sub_apply] using h⟩
    · exact ⟨1, by simpa only [Pi.sub_apply] using h⟩
  have hnt : |srcWalk I o γ k2 t - srcWalk I o γ b t| ≤ r := by
    have h' := (norm_le_pi_norm (srcWalk I o γ k2 - srcWalk I o γ b) t).trans hnear
    rwa [Pi.sub_apply, Real.norm_eq_abs] at h'
  have hcoord : ∀ k : ℕ, coordForm I o t (toPlane (γ.getVert k)) = srcWalk I o γ k t := by
    intro k
    rw [coordForm_apply, srcWalk, Geometry.walkCoordinates_natCast]
  obtain ⟨L, hcross⟩ : ∃ L : ℤ, ((L : ℝ) + 1 ≤ srcWalk I o γ k1 t ∧
        srcWalk I o γ k2 t ≤ L - 1) ∨
      (srcWalk I o γ k1 t ≤ L - 1 ∧ (L : ℝ) + 1 ≤ srcWalk I o γ k2 t) := by
    have hn2 := abs_le.mp hnt
    rcases le_abs'.mp ht with h | h
    · refine ⟨-(⌊-(srcWalk I o γ b t) + r⌋ + 2), Or.inr ⟨?_, ?_⟩⟩
      · have := Int.floor_le (-(srcWalk I o γ b t) + r)
        push_cast
        linarith
      · have := Int.lt_floor_add_one (-(srcWalk I o γ b t) + r)
        push_cast
        linarith
    · refine ⟨⌊srcWalk I o γ b t + r⌋ + 2, Or.inl ⟨?_, ?_⟩⟩
      · have := Int.floor_le (srcWalk I o γ b t + r)
        push_cast
        linarith
      · have := Int.lt_floor_add_one (srcWalk I o γ b t + r)
        push_cast
        linarith
  obtain ⟨k, hk1k, hkk2, u, hu⟩ := exists_meet_on_segment I o hT hdiv γ h12
    (hk2b.trans hkbl) t L (by rw [hcoord, hcoord]; exact hcross)
  have hfk := hbetween k hk1k hkk2
  have hk_ts : ts ≤ (k : ℝ) := hks.trans (by exact_mod_cast (hk1s.trans hk1k))
  have hne : (k : ℝ) ≠ ts := by
    intro heq
    have h' : f k = ch.H := by
      change dist (srcWalk I o γ k) (srcWalk I o γ b) = ch.H
      rw [heq]
      exact hts
    linarith [hfk.2]
  refine ⟨k, mem_cutCandidates_of_meet I o hT hdiv m γ ch fp a b (crossLabel t L) k
    (by omega) (lt_of_le_of_lt ha_ts (lt_of_le_of_ne hk_ts (Ne.symm hne)))
    ((by exact_mod_cast (hkk2.trans hk2b) : (k : ℝ) ≤ kb).trans hkb) (hts_eq ▸ hk_ts)
    (fun h => absurd h hgood) u hu, hfk.1, by linarith [hfk.2]⟩

/-! ### Cells -/

theorem abs_floor_sub_le {x y : ℝ} {R : ℕ} (h : |x - y| + 1 ≤ R) : |⌊x⌋ - ⌊y⌋| ≤ R := by
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  have h' := abs_le.mp (show |x - y| ≤ (R : ℝ) - 1 by linarith)
  have u1 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < R := by push_cast; linarith
  have u2 : -(R : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
  have u1' : ⌊x⌋ - ⌊y⌋ < R := by exact_mod_cast u1
  have u2' : -(R : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast u2
  rw [abs_le]
  constructor <;> omega

theorem lt_abs_floor_sub {x y : ℝ} {s : ℕ} (h : (s : ℝ) + 2 < |x - y|) :
    (s : ℤ) < |⌊x⌋ - ⌊y⌋| := by
  have hx1 := Int.floor_le x
  have hx2 := Int.lt_floor_add_one x
  have hy1 := Int.floor_le y
  have hy2 := Int.lt_floor_add_one y
  rcases lt_abs.mp h with h' | h'
  · have u : ((s : ℤ) : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
    have u' : (s : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast u
    exact lt_abs.mpr (Or.inl u')
  · have u : ((s : ℤ) : ℝ) < -((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
    have u' : (s : ℤ) < -(⌊x⌋ - ⌊y⌋) := by exact_mod_cast u
    exact lt_abs.mpr (Or.inr u')

theorem sep_of_norm {x y : Fin 2 → ℝ} {s : ℕ} (h : (s : ℝ) + 2 < ‖x - y‖) :
    (s : ℤ) < max |⌊x 0⌋ - ⌊y 0⌋| |⌊x 1⌋ - ⌊y 1⌋| := by
  rw [Geometry.fin_two_norm] at h
  rcases lt_max_iff.mp h with h' | h'
  · exact lt_max_of_lt_left (lt_abs_floor_sub (by simpa only [Pi.sub_apply] using h'))
  · exact lt_max_of_lt_right (lt_abs_floor_sub (by simpa only [Pi.sub_apply] using h'))

/-! ### The separated tuple -/

theorem annular_tuple_core (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (m : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (ch : ExtractionChoices) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.K 0 γ.length N) (i : Fin N)
    (hgood : ¬ terminalGood I o γ ch fp (marks.time i.castSucc) (marks.time i.succ))
    (D : AccessDesign) (hHK : ch.H ≤ ch.K) (hHR : ch.H + 2 ≤ D.markRadius)
    (hfit : ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) + 10 ≤ ch.H) :
    ∃ J ∈ separatedTuples D, ∀ j : Fin (D.candidates : ℕ),
      ∃ k ∈ cutCandidates I o m γ ch fp (marks.time i.castSucc) (marks.time i.succ) ω,
        (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 0⌋,
          ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 1⌋) =
        (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 0⌋,
          ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 1⌋) +
          markOffset D.markRadius (J j) := by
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
  generalize marks.time i.castSucc = a at hab ha0 hK hgood ⊢
  generalize marks.time i.succ = b at hab hblen hK hgood ⊢
  have hsep0 : (0 : ℝ) ≤ D.separation := Nat.cast_nonneg _
  have hc1 : (1 : ℝ) ≤ ((D.candidates : ℕ) : ℝ) := by exact_mod_cast D.candidates.pos
  have hΔle : (D.separation : ℝ) + 10 ≤ ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) :=
    le_mul_of_one_le_left (by linarith) hc1
  have hH10 : (10 : ℝ) ≤ ch.H := by linarith
  obtain ⟨hts_mem, hts_dist⟩ := terminalStart_spec I o γ (H := ch.H) hab.le (by linarith)
    (hHK.trans_eq hK.symm)
  obtain ⟨ts, hts_eq⟩ : ∃ ts, terminalStart I o γ ch.H a b = ts := ⟨_, rfl⟩
  rw [hts_eq] at hts_mem hts_dist
  have hts_dist' : dist (srcWalk I o γ ts) (srcWalk I o γ b) = ch.H := hts_dist
  have hts0 : 0 ≤ ts := ha0.trans hts_mem.1
  have hks1 : ts ≤ (⌈ts⌉₊ : ℝ) := Nat.le_ceil ts
  have hks2 : (⌈ts⌉₊ : ℝ) < ts + 1 := Nat.ceil_lt_add_one hts0
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hkb1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
  have hkb2 : b < ⌊b⌋₊ + 1 := Nat.lt_floor_add_one b
  have hkbl : ⌊b⌋₊ ≤ γ.length := by
    have h' : (⌊b⌋₊ : ℝ) ≤ γ.length := hkb1.trans hblen
    exact_mod_cast h'
  have hfks : ch.H - 1 ≤ dist (srcWalk I o γ ⌈ts⌉₊) (srcWalk I o γ b) := by
    have h1 := hspeed (⌈ts⌉₊ : ℝ) ts
    rw [abs_of_nonneg (by linarith)] at h1
    have h2 := dist_triangle (srcWalk I o γ ts) (srcWalk I o γ ⌈ts⌉₊) (srcWalk I o γ b)
    have h3 : dist (srcWalk I o γ ts) (srcWalk I o γ ⌈ts⌉₊) ≤ 1 := by
      rw [dist_comm]
      linarith
    linarith
  have hfkb : dist (srcWalk I o γ ⌊b⌋₊) (srcWalk I o γ b) ≤ 1 := by
    have h1 := hspeed (⌊b⌋₊ : ℝ) b
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  have hkk : ⌈ts⌉₊ ≤ ⌊b⌋₊ := by
    by_contra hc
    push Not at hc
    have h1 : (⌊b⌋₊ : ℝ) + 1 ≤ ⌈ts⌉₊ := by exact_mod_cast hc
    have h2 := hspeed ts b
    rw [hts_dist', abs_of_nonpos (by linarith [hts_mem.2])] at h2
    linarith
  have hcand : ∀ j : Fin (D.candidates : ℕ), ∃ k ∈ cutCandidates I o m γ ch fp a b ω,
      (((j : ℕ) : ℝ) + 1) * ((D.separation : ℝ) + 10) - 1 <
          dist (srcWalk I o γ k) (srcWalk I o γ b) ∧
        dist (srcWalk I o γ k) (srcWalk I o γ b) <
          (((j : ℕ) : ℝ) + 1) * ((D.separation : ℝ) + 10) + 4 := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ ((D.candidates : ℕ) : ℝ) := by
      have h' : (j : ℕ) + 1 ≤ (D.candidates : ℕ) := j.isLt
      exact_mod_cast h'
    have hjΔ : (((j : ℕ) : ℝ) + 1) * ((D.separation : ℝ) + 10) ≤
        ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) :=
      mul_le_mul_of_nonneg_right hj (by linarith)
    have hj0 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (j : ℕ)
      linarith
    have hr1 : (1 : ℝ) ≤ (((j : ℕ) : ℝ) + 1) * ((D.separation : ℝ) + 10) :=
      le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hj0)
    exact annulus_candidate I o hT hdiv hfine m γ ch fp hgood hts_eq hts_mem.1 hts_dist' hks1
      hkb1 hkbl hkk hfks hfkb hr1 (by linarith)
  choose kf hkf using hcand
  let off : Fin (D.candidates : ℕ) → ℤ × ℤ := fun j =>
    (⌊srcWalk I o γ (kf j) 0⌋, ⌊srcWalk I o γ (kf j) 1⌋) -
      (⌊srcWalk I o γ b 0⌋, ⌊srcWalk I o γ b 1⌋)
  have hmem : ∀ j, off j ∈ markOffsets D.markRadius := by
    intro j
    have hd := (hkf j).2.2
    have hj : ((j : ℕ) : ℝ) + 1 ≤ ((D.candidates : ℕ) : ℝ) := by
      have h' : (j : ℕ) + 1 ≤ (D.candidates : ℕ) := j.isLt
      exact_mod_cast h'
    have hjΔ : (((j : ℕ) : ℝ) + 1) * ((D.separation : ℝ) + 10) ≤
        ((D.candidates : ℕ) : ℝ) * ((D.separation : ℝ) + 10) :=
      mul_le_mul_of_nonneg_right hj (by linarith)
    have hnorm : ‖srcWalk I o γ (kf j) - srcWalk I o γ b‖ + 1 ≤ D.markRadius := by
      rw [← dist_eq_norm]
      linarith
    have h0 := norm_le_pi_norm (srcWalk I o γ (kf j) - srcWalk I o γ b) 0
    have h1 := norm_le_pi_norm (srcWalk I o γ (kf j) - srcWalk I o γ b) 1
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
    apply sep_of_norm
    have hdiff := abs_dist_sub_le (srcWalk I o γ (kf j)) (srcWalk I o γ (kf j'))
      (srcWalk I o γ b)
    have hxy := dist_eq_norm (srcWalk I o γ (kf j)) (srcWalk I o γ (kf j'))
    have hd := abs_le.mp hdiff
    have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hjj' (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast hlt
      have hm := mul_le_mul_of_nonneg_right (add_le_add_right hle 1)
        (show (0 : ℝ) ≤ (D.separation : ℝ) + 10 by linarith)
      have e1 := (hkf j).2.2
      have e2 := (hkf j').2.1
      linarith [hd.1, hxy]
    · have hle : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      have hm := mul_le_mul_of_nonneg_right (add_le_add_right hle 1)
        (show (0 : ℝ) ≤ (D.separation : ℝ) + 10 by linarith)
      have e1 := (hkf j').2.2
      have e2 := (hkf j).2.1
      linarith [hd.2, hxy]
  · rw [hJ]
    simp only [off]
    abel

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
