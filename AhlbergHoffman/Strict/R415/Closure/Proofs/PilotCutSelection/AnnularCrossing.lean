/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.SegmentCrossing
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.RoadCandidates
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.Tracking
import AhlbergHoffman.R418.Basic.Plane
import Mathlib.Tactic

/-! # One actual cut candidate in each annulus of the terminal ball

Write `X` for the walk in source coordinates and `f(t) = |X(t) − X(b)|` (sup norm).
* The terminal start lies in `[a, b]` at distance exactly `H` from `X(b)` when
  `|X(a) − X(b)| ≥ H` (`terminalStart_spec`: intermediate values and a closed bounded set).
* Under `100 (1 + ‖frame‖) ≤ n` the walk moves at speed at most one (`walk_speed_le_one`).
* Between an integer time `k_s` with `f ≥ r + W` and a later one `k_b` with `f ≤ r`, there is
  a lattice segment `[k₁, k₂]` leaving the outer circle and reaching the inner one, along which
  `r − 1 < f < r + W + 1` (`exists_annulus_crossing`).
* Along that segment one source coordinate crosses an integer level `L` by more than one on
  each side; the realized access road of index `L` in the transverse family lies within `s/500`
  of that level (`road_strip`), so the segment meets it (`exists_meet_on_segment`).
* The meeting vertex lies in `(a, b]` after the terminal start, hence is an actual cut
  candidate (`annulus_candidate`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The terminal start -/

theorem terminalStart_spec (I : Run P p S) (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    {H a b : ℝ} (hab : a ≤ b) (hH : 0 ≤ H)
    (hfar : H ≤ dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ a)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b)) :
    terminalStart I o γ H a b ∈ Icc a b ∧
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ (terminalStart I o γ H a b))
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) = H := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hcont : Continuous fun t => dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) :=
    (Geometry.walkCoordinates_lipschitz (sourceFrame I o) hn γ).continuous.dist continuous_const
  have hne : {t | t ∈ Icc a b ∧ dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) = H}.Nonempty := by
    have hsub := intermediate_value_Icc' hab hcont.continuousOn
    have hmem : H ∈ Icc (dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ b)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ b))
        (dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ a)
          (Geometry.walkCoordinates (sourceFrame I o) I.n γ b)) := by
      rw [dist_self]
      exact ⟨hH, hfar⟩
    obtain ⟨t, ht, hteq⟩ := hsub hmem
    exact ⟨t, ht, hteq⟩
  have hbdd : BddAbove {t | t ∈ Icc a b ∧ dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) = H} := ⟨b, fun t ht => ht.1.2⟩
  have hclosed : IsClosed {t | t ∈ Icc a b ∧
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) = H} :=
    isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  exact hclosed.csSup_mem hne hbdd

/-! ### Speed of the walk -/

theorem walk_speed_le_one (I : Run P p S) (o : Fin 2)
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) (s t : ℝ) :
    dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ s)
      (Geometry.walkCoordinates (sourceFrame I o) I.n γ t) ≤ |s - t| := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hl := (Geometry.walkCoordinates_lipschitz (sourceFrame I o) hn γ).dist_le_mul s t
  have hunit (e : ℤ × ℤ) (he : |(e.1 : ℝ)| + |(e.2 : ℝ)| ≤ 1) :
      ‖sourceFrame I o (toPlane e)‖ ≤ 2 * ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := by
    have h1 := Recipes.Integrator.PieceLinks.primaryFrame_norm I o (toPlane e)
    have h2 := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (toPlane e)
    have h3 := (R418.norm_toPlane_le_abs_add_abs e).trans he
    have h4 : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖toPlane e‖ ≤
        ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h3
    change ‖Recipes.Integrator.PieceLinks.primaryFrame I o (toPlane e)‖ ≤ _
    have h2' : ‖I.plan.g.frame (toPlane e)‖ ≤
        ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖toPlane e‖ := h2
    linarith
  have hb1 := hunit (1, 0) (by norm_num)
  have hb2 := hunit (0, 1) (by norm_num)
  have hspeed : (Geometry.walkSpeed (sourceFrame I o) hn : ℝ) ≤ 1 := by
    change Geometry.frameStepBound (sourceFrame I o) / (I.n : ℝ) ≤ 1
    rw [div_le_one hn]
    unfold Geometry.frameStepBound
    have := norm_nonneg (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))
    linarith
  rw [Real.dist_eq] at hl
  calc _ ≤ _ := hl
    _ ≤ 1 * |s - t| := mul_le_mul_of_nonneg_right hspeed (abs_nonneg _)
    _ = |s - t| := one_mul _

/-! ### Discrete crossings of an annulus -/

/-- A lattice segment leaving the outer circle `f = r + W` and reaching the inner circle
`f = r`, along which `f` stays in `(r − 1, r + W + 1)`. -/
theorem exists_annulus_crossing (f : ℕ → ℝ) (hf : ∀ k, |f (k + 1) - f k| ≤ 1)
    {ks kb : ℕ} (hk : ks ≤ kb) {r W : ℝ} (hW : 1 < W) (hs : r + W ≤ f ks) (hb : f kb ≤ r) :
    ∃ k1 k2, ks ≤ k1 ∧ k1 ≤ k2 ∧ k2 ≤ kb ∧ r + W ≤ f k1 ∧ f k2 ≤ r ∧
      ∀ k, k1 ≤ k → k ≤ k2 → r - 1 < f k ∧ f k < r + W + 1 := by
  classical
  let Pk : ℕ → Prop := fun k => ks ≤ k ∧ r + W ≤ f k
  have hP1 : Pk (Nat.findGreatest Pk kb) := Nat.findGreatest_spec (P := Pk) hk ⟨le_rfl, hs⟩
  have hk1b : Nat.findGreatest Pk kb ≤ kb := Nat.findGreatest_le kb
  have hgreat : ∀ k, Nat.findGreatest Pk kb < k → k ≤ kb → ¬ Pk k :=
    fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set k1 := Nat.findGreatest Pk kb with hk1
  have hk1lt : k1 < kb := by
    rcases lt_or_eq_of_le hk1b with h | h
    · exact h
    · exfalso
      have h' := hP1.2
      rw [h] at h'
      linarith
  have hex : ∃ k, k1 < k ∧ f k ≤ r := ⟨kb, hk1lt, hb⟩
  have hQ2 : k1 < Nat.find hex ∧ f (Nat.find hex) ≤ r := Nat.find_spec hex
  have hk2b : Nat.find hex ≤ kb := Nat.find_min' hex ⟨hk1lt, hb⟩
  have hmin : ∀ k, k < Nat.find hex → ¬ (k1 < k ∧ f k ≤ r) := fun k hk => Nat.find_min hex hk
  set k2 := Nat.find hex with hk2
  have hbelow : ∀ k, k1 < k → k ≤ kb → f k < r + W := by
    intro k h1 h2
    by_contra hc
    exact hgreat k h1 h2 ⟨by omega, not_lt.mp hc⟩
  refine ⟨k1, k2, hP1.1, hQ2.1.le, hk2b, hP1.2, hQ2.2, fun k hk1' hk2' => ⟨?_, ?_⟩⟩
  · rcases lt_or_eq_of_le hk2' with hlt | heq
    · rcases lt_or_eq_of_le hk1' with h1 | h1
      · have h' := hmin k hlt
        push Not at h'
        linarith [h' h1]
      · rw [← h1]
        linarith [hP1.2]
    · rw [heq]
      have hk2pos : 1 ≤ k2 := by omega
      have hstep := hf (k2 - 1)
      rw [Nat.sub_add_cancel hk2pos] at hstep
      have hprev : r < f (k2 - 1) := by
        rcases lt_or_eq_of_le (show k1 ≤ k2 - 1 by omega) with h1 | h1
        · have h' := hmin (k2 - 1) (by omega)
          push Not at h'
          exact h' h1
        · rw [← h1]
          linarith [hP1.2]
      linarith [(abs_le.mp hstep).1]
  · rcases lt_or_eq_of_le hk1' with h1 | h1
    · linarith [hbelow k h1 (hk2'.trans hk2b)]
    · rw [← h1]
      have hstep := hf k1
      have hnext := hbelow (k1 + 1) (by omega) (by omega)
      linarith [(abs_le.mp hstep).1]

/-! ### Meeting a realized access road on a segment of the walk -/

/-- The source coordinate `t` of the scaled position. -/
def coordForm (I : Run P p S) (o : Fin 2) (t : Fin 2) : Plane →ₗ[ℝ] ℝ :=
  (LinearMap.proj t).comp (((sourceFrame I o : Plane →L[ℝ] (Fin 2 → ℝ)) :
    Plane →ₗ[ℝ] (Fin 2 → ℝ)).comp ((1 / (I.n : ℝ)) • LinearMap.id))

theorem coordForm_apply (I : Run P p S) (o : Fin 2) (t : Fin 2) (x : Plane) :
    coordForm I o t x = sourceFrame I o ((1 / (I.n : ℝ)) • x) t := rfl

/-- The road crossing coordinate `t`: walls for `t = 0`, comparison roads for `t = 1`. -/
def crossLabel (t : Fin 2) (L : ℤ) : RoadLabel := ⟨if t = 0 then 1 else 0, L⟩

/-- Every occurrence of the crossing road of level `L` lies within `s/500` of the level. -/
theorem road_strip (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (t : Fin 2) (L : ℤ) (u : ℤ) :
    |coordForm I o t (toPlane ((RealizedAccess.road I o (crossLabel t L) ω).1.1 u)) - L| ≤
      (I.plan.g.s : ℝ) / 500 := by
  have hdir := sourceFrame_outputDirection I o
  rw [coordForm_apply]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> simp
  · have htr := source_tracking I o hT (crossLabel 0 L) u
    have hY := meshPoint_world_source I o
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o (crossLabel 0 L)) ω))
    have hc := (norm_le_pi_norm _ 0).trans htr
    have hf1 : (crossLabel 0 L).family = 1 := rfl
    have hidx := PilotCorridors.meshPoint_wall I o (Recipes.Primary.phaseExact_of_dvd I hdiv o)
      (crossLabel 0 L) hf1 ω
    rw [hY] at hidx
    dsimp only at hidx
    simp only [hf1, one_ne_zero, ↓reduceIte, hdir.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, Pi.single_apply, zero_ne_one, mul_zero, sub_zero] at hc ⊢
    rw [hidx] at hc
    exact hc
  · have htr := source_tracking I o hT (crossLabel 1 L) u
    have hY := meshPoint_world_source I o
      (toPlane (Gauges.displacement I (RealizedAccess.copy I o (crossLabel 1 L)) ω))
    have hc := (norm_le_pi_norm _ 1).trans htr
    have hf0 : (crossLabel 1 L).family = 0 := rfl
    have hidx := PilotCorridors.meshPoint_comparison I o (crossLabel 1 L) hf0 ω
    rw [hY] at hidx
    dsimp only at hidx
    simp only [hf0, ↓reduceIte, hdir.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, Pi.single_apply, one_ne_zero, mul_zero, sub_zero] at hc ⊢
    rw [hidx] at hc
    exact hc

/-- A realized access road tracks its line with a bounded error in lattice coordinates. -/
theorem road_norm_tracking (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (l : RoadLabel) :
    ∃ D : ℝ, ∀ i : ℤ, ‖walkPoint (RealizedAccess.road I o l ω) i -
      (RealizedAccess.road I o l ω).1.2 i • ((I.n : ℝ) • Recipes.Output.outputDirection I.plan.g
        (if l.family = 0 then o else Gauges.transverse o))‖ ≤ D := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hR := tracks_of_displacement I.plan.g.frame (I.n : ℝ) (RealizedAccess.road I o l ω)
    (toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω))
    (Recipes.Output.outputDirection I.plan.g (if l.family = 0 then o else Gauges.transverse o))
    _ (fun u => hT l u)
  exact ⟨_, fun i => P1.norm_tracking_of_frame_tracking _ I.plan.g.frame (I.n : ℝ) hn _ _ _ hR i⟩

/-- **A segment of the walk on which coordinate `t` crosses the level `L` by more than one meets
the crossing road of level `L`.** -/
theorem exists_meet_on_segment (I : Run P p S) (o : Fin 2) {ω : I.Ω} (hT : RoadsTracked I o ω)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    {k1 k2 : ℕ} (h12 : k1 ≤ k2) (h2 : k2 ≤ γ.length) (t : Fin 2) (L : ℤ)
    (hcross : ((L : ℝ) + 1 ≤ coordForm I o t (toPlane (γ.getVert k1)) ∧
        coordForm I o t (toPlane (γ.getVert k2)) ≤ L - 1) ∨
      (coordForm I o t (toPlane (γ.getVert k1)) ≤ L - 1 ∧
        (L : ℝ) + 1 ≤ coordForm I o t (toPlane (γ.getVert k2)))) :
    ∃ k, k1 ≤ k ∧ k ≤ k2 ∧
      ∃ u : ℤ, (RealizedAccess.road I o (crossLabel t L) ω).1.1 u = γ.getVert k := by
  have hs : (I.plan.g.s : ℝ) < 1 / 4 := Deterministic.Slots.geometry_s_lt_real I.plan.g
  have hn : (0 : ℝ) < I.n := by positivity
  have hdir := sourceFrame_outputDirection I o
  obtain ⟨D, hD⟩ := road_norm_tracking I o hT (crossLabel t L)
  have hTd : coordForm I o t ((I.n : ℝ) • Recipes.Output.outputDirection I.plan.g
      (if (crossLabel t L).family = 0 then o else Gauges.transverse o)) =
      sourceFrame I o (Recipes.Output.outputDirection I.plan.g
        (if (crossLabel t L).family = 0 then o else Gauges.transverse o)) t := by
    rw [coordForm_apply, smul_smul, one_div_mul_cancel hn.ne', one_smul]
  have hTb : coordForm I o t ((I.n : ℝ) • Recipes.Output.outputDirection I.plan.g
      (if (crossLabel t L).family = 0 then o else Gauges.transverse o)) = 0 := by
    rw [hTd]
    fin_cases t
    · simp [crossLabel, hdir.2]
    · simp [crossLabel, hdir.1]
  have hb : (I.n : ℝ) • Recipes.Output.outputDirection I.plan.g
      (if (crossLabel t L).family = 0 then o else Gauges.transverse o) ≠ 0 := by
    intro h0
    have hdir0 : sourceFrame I o (Recipes.Output.outputDirection I.plan.g
        (if (crossLabel t L).family = 0 then o else Gauges.transverse o)) = 0 := by
      have h1 := congrArg (fun x => sourceFrame I o ((1 / (I.n : ℝ)) • x)) h0
      simp only [smul_smul, one_div_mul_cancel hn.ne', one_smul, smul_zero, map_zero] at h1
      exact h1
    fin_cases t
    · have := congrFun hdir0 1
      simp [crossLabel, hdir.2] at this
    · have := congrFun hdir0 0
      simp [crossLabel, hdir.1] at this
  have hstrip := road_strip I o hT hdiv t L
  let v : ℕ → ℤ × ℤ := fun i => γ.getVert (k1 + i)
  have hv : ∀ i < k2 - k1, grid.Adj (v i) (v (i + 1)) := by
    intro i hi
    simp only [v, ← add_assoc]
    exact γ.adj_getVert_succ (by omega)
  have hv0 : v 0 = γ.getVert k1 := by simp only [v, add_zero]
  have hvl : v (k2 - k1) = γ.getVert k2 := by
    simp only [v]
    congr 1
    omega
  have hε : (I.plan.g.s : ℝ) / 500 < 1 := by linarith
  rcases hcross with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · obtain ⟨i, hi, j, hj⟩ := exists_meet_of_crossing' (coordForm I o t)
      (RealizedAccess.road I o (crossLabel t L) ω) _ (D := D) (L := (L : ℝ))
      (ε := (I.plan.g.s : ℝ) / 500) hTb hb hD hstrip v (k2 - k1) hv
      (by rw [hv0]; linarith) (by rw [hvl]; linarith)
    exact ⟨k1 + i, by omega, by omega, j, hj⟩
  · obtain ⟨i, hi, j, hj⟩ := exists_meet_of_crossing (coordForm I o t)
      (RealizedAccess.road I o (crossLabel t L) ω) _ (D := D) (L := (L : ℝ))
      (ε := (I.plan.g.s : ℝ) / 500) hTb hb hD hstrip v (k2 - k1) hv
      (by rw [hv0]; linarith) (by rw [hvl]; linarith)
    exact ⟨k1 + i, by omega, by omega, j, hj⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
