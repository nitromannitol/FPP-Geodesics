/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.PrimaryWalks
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionGeometry
import Mathlib.Tactic

/-! # Localized cut gauges, residual arms and flags of two samples

A wall that agrees with another on the clock window `[−3, 3]` up to a renumbering `d` has the same
interpolated gauge at a parameter `u` and at `u + d` once the clock at `u` lies in `[−3, 3)` and the
marks agree on `[−4, 4]` (`interpolatedGauge_window`). It also has the same raw costs between
parameters with clocks in `[−3, 3]` (`rawOccurrenceCost_window`), hence the same corrected costs
(`correctedOccurrenceCost_window`).

The localized cut gauge is evaluated at `localCutPoint`. Its clock lies
in the cut window `i s − θ_i ± r_h ⊂ (−2, 1)` on every sample (`clock_localCutPoint_mem`), and it
moves with the wall renumbering (`localCutPoint_windowShift`). The centers have clocks `row − θ`,
within `2`, and move too (`center_windowShift`). So under `PrimaryInputsAgree`:
* the cut gauges, the baseline costs between the cuts and the residual arms agree;
* the slot link's infimum agrees by the link shift (`InfimumAgreement`);
* hence `localZ` and the flags agree.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement (WindowShift)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Gauges and costs of a window-shifted wall -/

theorem floor_cut_le_of_clock (R : ParametrizedWalk) {A u : ℝ} (h : A ≤ R.1.2 u) :
    (⌊cutParameter R A⌋ : ℝ) ≤ u :=
  (Int.floor_le _).trans ((P1.cutParameter_le_iff R A u).mpr h)

theorem le_ceil_last_of_clock (R : ParametrizedWalk) {B u : ℝ} (h : R.1.2 u ≤ B) :
    u ≤ ⌈P1.lastParameter R B⌉ :=
  ((P1.le_lastParameter_iff R B u).mpr h).trans (Int.le_ceil _)

/-- **Interpolated gauges of a window-shifted wall** at a clock in `[−3, 3)`. -/
theorem interpolatedGauge_window {R R' : ParametrizedWalk} {d : ℤ}
    (hw : WindowShift R R' (-3) 3 d) (h : Plane →L[ℝ] ℝ) (env : Config) {G G' : ℤ → ℝ}
    (hG : ∀ k ∈ Icc (-4 : ℤ) 4, G' k = G k) {u : ℝ} (hu1 : -3 ≤ R.1.2 u) (hu2 : R.1.2 u < 3) :
    P2.interpolatedGauge h env R' G' (u + d) = P2.interpolatedGauge h env R G u := by
  have f1 : (-3 : ℤ) ≤ ⌊R.1.2 u⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have f2 : ⌊R.1.2 u⌋ < 3 := Int.floor_lt.mpr (by push_cast; linarith)
  have g1 : (-3 : ℝ) ≤ (⌊R.1.2 u⌋ : ℝ) := by exact_mod_cast f1
  have g2 : (⌊R.1.2 u⌋ : ℝ) + 1 ≤ 3 := by
    have : ⌊R.1.2 u⌋ + 1 ≤ 3 := by omega
    exact_mod_cast this
  exact PilotAccess.interpolatedGauge_shift h hw (fun _ _ _ => rfl) g1 g2
    (hG _ ⟨by omega, by omega⟩) (hG _ ⟨by omega, by omega⟩)

/-- **Raw costs of a window-shifted wall** between parameters with clocks in `[−3, 3]`. -/
theorem rawOccurrenceCost_window {R R' : ParametrizedWalk} {d : ℤ}
    (hw : WindowShift R R' (-3) 3 d) (h : Plane →L[ℝ] ℝ) (env : Config) {u v : ℝ}
    (hu1 : -3 ≤ R.1.2 u) (hu2 : R.1.2 u ≤ 3) (hv1 : -3 ≤ R.1.2 v) (hv2 : R.1.2 v ≤ 3) :
    P2.rawOccurrenceCost h env R' (u + d) (v + d) = P2.rawOccurrenceCost h env R u v :=
  hw.rawOccurrenceCost_eq h env (floor_cut_le_of_clock R hu1) (le_ceil_last_of_clock R hu2)
    (floor_cut_le_of_clock R hv1) (le_ceil_last_of_clock R hv2)

/-- **Corrected costs of a window-shifted wall** between points with clocks in `[−3, 3)`. -/
theorem correctedOccurrenceCost_window {R R' : ParametrizedWalk} {d : ℤ}
    (hw : WindowShift R R' (-3) 3 d) (h : Plane →L[ℝ] ℝ) (env : Config) {G G' : ℤ → ℝ}
    (hG : ∀ k ∈ Icc (-4 : ℤ) 4, G' k = G k) {u v : ℝ} (hu1 : -3 ≤ R.1.2 u) (hu2 : R.1.2 u < 3)
    (hv1 : -3 ≤ R.1.2 v) (hv2 : R.1.2 v < 3) :
    Deterministic.Slots.correctedOccurrenceCost h env R' G' (u + d) (v + d) =
      Deterministic.Slots.correctedOccurrenceCost h env R G u v := by
  unfold Deterministic.Slots.correctedOccurrenceCost
  rw [rawOccurrenceCost_window hw h env hu1 hu2.le hv1 hv2.le,
    interpolatedGauge_window hw h env hG hu1 hu2, interpolatedGauge_window hw h env hG hv1 hv2]

/-! ### Centers and cut points -/

section Points

variable (I : Run P p S)

/-- The clock of a center is its level. -/
theorem clock_center (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    (Links.wall I w j ω).1.2 (Links.center I w j row ω) = row - wallHeight I w j ω := by
  rw [center_eq, P1.clock_cutParameter]

/-- **Centers move with the wall renumbering.** -/
theorem center_windowShift (w : WorldKey) (j : ℤ) (row : ℝ) {ω ω' : I.Ω} {e : ℤ}
    (hW : Output.WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 e)
    (hh : wallHeight I w j ω = wallHeight I w j ω') (hr : |row - wallHeight I w j ω| ≤ 2) :
    Links.center I w j row ω' = Links.center I w j row ω + e := by
  have a := abs_le.mp hr
  have hW' : WindowShift (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 e :=
    ⟨hW.left, hW.right, hW.pos, hW.clock⟩
  rw [center_eq, center_eq, ← hh]
  exact hW'.cutParameter_eq (by linarith) (by linarith)

theorem cutWallLevel_mem (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    -1 < cutWallLevel I o i ω ∧ cutWallLevel I o i ω ≤ 0 := by
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hφ := PilotPrimary.phase_div_mem I (Gauges.wallCopy I (primaryKey o) i) ω
  unfold cutWallLevel
  rw [PilotPrimary.wallHeight_primary I o i hPE ω]
  constructor <;> linarith [hφ.1, hφ.2]

theorem localCutPair_eq (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    localCutPair I o i ω = localMeetPair (baselineRoad I o ω) (Links.wall I (primaryKey o) i ω)
      ((i : ℝ) - Recipes.Primary.cutRadius I) ((i : ℝ) + Recipes.Primary.cutRadius I)
      (cutWallLevel I o i ω - Recipes.Primary.heightRadius I)
      (cutWallLevel I o i ω + Recipes.Primary.heightRadius I) := rfl

/-- **On every sample the cut point has its clock in the cut's wall window.** -/
theorem clock_localCutPoint_mem (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    cutWallLevel I o i ω - Recipes.Primary.heightRadius I ≤
        (Links.wall I (primaryKey o) i ω).1.2 (localCutPoint I o i ω) ∧
      (Links.wall I (primaryKey o) i ω).1.2 (localCutPoint I o i ω) ≤
        cutWallLevel I o i ω + Recipes.Primary.heightRadius I := by
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  by_cases h : CutMeets I o i ω
  · rw [localCutPoint_of_meets h, localCutPair_eq]
    unfold localMeetPair
    split_ifs with h'
    · obtain ⟨hE, -, -⟩ := P1.canonicalWindowPair_spec _ _ _ _ ⟨_, h'⟩
      obtain ⟨-, -, h3, h4, -⟩ := hE
      exact ⟨h3, h4⟩
    · exact absurd h h'
  · unfold localCutPoint
    rw [ite_eq_right h, P1.clock_cutParameter]
    constructor <;> linarith

theorem clock_localCutPoint_window (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    -3 ≤ (Links.wall I (primaryKey o) i ω).1.2 (localCutPoint I o i ω) ∧
      (Links.wall I (primaryKey o) i ω).1.2 (localCutPoint I o i ω) < 3 := by
  obtain ⟨c1, c2⟩ := clock_localCutPoint_mem I o i ω
  obtain ⟨m1, m2⟩ := cutWallLevel_mem I hI o i ω
  have hr := Recipes.Primary.heightRadius_le I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  have hs := Recipes.Primary.slope_lt_quarter I
  constructor <;> linarith

/-- **The local cuts move with the baseline and wall renumberings.** -/
theorem localCutPair_shift2 (hI : Side I) (o : Fin 2) (i : ℤ) {ω ω' : I.Ω} {A B : ℝ} {d₀ dW : ℤ}
    (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') A B d₀)
    (hA : A ≤ (i : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (i : ℝ) + Recipes.Primary.cutRadius I ≤ B)
    (hW : Output.WindowAgree (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 dW)
    (hh : wallHeight I (primaryKey o) i ω = wallHeight I (primaryKey o) i ω') :
    localCutPair I o i ω' = localCutPair I o i ω + (d₀, dW) := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  have hlev : cutWallLevel I o i ω' = cutWallLevel I o i ω := by
    unfold cutWallLevel; rw [hh]
  obtain ⟨w1, w2⟩ := primaryCut_window I hI o i ω
  rw [localCutPair_eq, localCutPair_eq, hlev]
  exact localMeetPair_shift2 hb ⟨hW.left, hW.right, hW.pos, hW.clock⟩ hA (by linarith) hB w1
    (by linarith) w2

theorem localCutPair_fst_range (o : Fin 2) (i : ℤ) (ω : I.Ω) {A B : ℝ}
    (hA : A ≤ (i : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (i : ℝ) + Recipes.Primary.cutRadius I ≤ B) :
    ⌊cutParameter (baselineRoad I o ω) A⌋ ≤ (localCutPair I o i ω).1 ∧
      (localCutPair I o i ω).1 ≤ ⌈P1.lastParameter (baselineRoad I o ω) B⌉ := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  rw [localCutPair_eq]
  exact localMeetPair_fst_mem _ _ hA (by linarith) hB

/-- **Under the window inputs the cut point moves with the wall renumbering.** -/
theorem localCutPoint_windowShift (hI : Side I) (o : Fin 2) (i : ℤ) {ω ω' : I.Ω} {A B : ℝ}
    {d₀ dW : ℤ} (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') A B d₀)
    (hA : A ≤ (i : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (i : ℝ) + Recipes.Primary.cutRadius I ≤ B)
    (hW : Output.WindowAgree (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 dW)
    (hh : wallHeight I (primaryKey o) i ω = wallHeight I (primaryKey o) i ω') :
    localCutPoint I o i ω' = localCutPoint I o i ω + dW := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  have hlev : cutWallLevel I o i ω' = cutWallLevel I o i ω := by
    unfold cutWallLevel; rw [hh]
  obtain ⟨w1, w2⟩ := primaryCut_window I hI o i ω
  have hW' : WindowShift (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 dW := ⟨hW.left, hW.right, hW.pos, hW.clock⟩
  have hc1 : (-3 : ℝ) ≤ cutWallLevel I o i ω - Recipes.Primary.heightRadius I := w1
  have hc2 : cutWallLevel I o i ω + Recipes.Primary.heightRadius I ≤ 3 := w2
  have hmeet : CutMeets I o i ω' ↔ CutMeets I o i ω := by
    unfold CutMeets
    rw [hlev]
    exact exists_windowMeeting_shift2 hb hW' hA hB hc1 hc2
  by_cases h : CutMeets I o i ω
  · have h' := hmeet.mpr h
    rw [localCutPoint_of_meets h, localCutPoint_of_meets h',
      localCutPair_shift2 I hI o i hb hA hB hW hh, Prod.snd_add]
    push_cast
    rfl
  · have h' : ¬ CutMeets I o i ω' := fun hh' => h (hmeet.mp hh')
    unfold localCutPoint
    rw [ite_eq_right h, ite_eq_right h', hlev]
    exact hW'.cutParameter_eq (by linarith) (by linarith)

/-- The cut box lies in the slot box. -/
theorem cutBox_subset_slotBox (o : Fin 2) (i : ℤ) :
    cutBox I (primaryKey o) i ⊆ slotBox I (primaryKey o) i := by
  have hs0 : (0 : ℝ) < I.plan.g.s := PilotPrimary.slope_pos I
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := Recipes.Primary.slope_lt_quarter I
  have ha : 0 < wallSpacing I := by
    unfold wallSpacing
    nlinarith
  unfold cutBox slotBox
  apply PilotGeometry.coordBox_mono I _ le_rfl ?_ le_rfl ?_
  · linarith
  · linarith

end Points

/-! ### The localized primary minimum of two samples -/

section Slot

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (I : Run P p S)

/-- The infimum part of the link agreement for the samples `ω, ω'` (`localCrossing_agree`). -/
def InfimumAgreement (ω ω' : I.Ω) : Prop :=
  ∀ (w : WorldKey) (j : ℤ) (row : ℝ) (d₀ d₁ : ℤ),
    Output.WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀ →
    Output.WindowAgree (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁ →
    wallHeight I w j ω = wallHeight I w j ω' →
    wallHeight I w (j + 1) ω = wallHeight I w (j + 1) ω' →
    |row - wallHeight I w j ω| ≤ 2 → |row - wallHeight I w (j + 1) ω| ≤ 2 →
    (∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w j ω k =
      phasedMarkedGauge hPF hp hMoment hμ I w j ω' k) →
    (∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k =
      phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k) →
    (∀ e ∈ linkBox I w j row, Gauges.environment I w ω e = Gauges.environment I w ω' e) →
    localInfimum hPF hp hMoment hμ I w j row ω' = localInfimum hPF hp hMoment hμ I w j row ω

variable (hI : Side I) (o : Fin 2) (s₀ s₁ : ℤ) {ω ω' : I.Ω}
  (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) {d₀ : ℤ}
  (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀)
include hI hP hb

/-- **The localized cut gauges agree** on the slots `s₀, …, s₁ + 1`. -/
theorem localCutGauge_eq (i : ℤ) (hi : i ∈ Icc s₀ (s₁ + 1)) :
    localCutGauge hPF hp hMoment hμ I o i ω' = localCutGauge hPF hp hMoment hμ I o i ω := by
  obtain ⟨hi0, hi1⟩ := hi
  have hi0' : (s₀ : ℝ) ≤ i := by exact_mod_cast hi0
  have hi1' : (i : ℝ) ≤ s₁ + 1 := by exact_mod_cast hi1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hw := hP.walls i ⟨by omega, by omega⟩
  obtain ⟨e, he⟩ := hw.wall
  have hW' : WindowShift (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 e := ⟨he.left, he.right, he.pos, he.clock⟩
  have hpt := localCutPoint_windowShift I hI o i hb (by linarith) (by linarith) he hw.height
  have henv : maskedEnvironment I (primaryKey o) (cutBox I (primaryKey o) i) ω' =
      maskedEnvironment I (primaryKey o) (cutBox I (primaryKey o) i) ω :=
    maskedEnvironment_eq I _ _ (fun x hx => hP.env i ⟨by omega, by omega⟩ x
      (cutBox_subset_slotBox I o i hx))
  obtain ⟨c1, c2⟩ := clock_localCutPoint_window I hI o i ω
  unfold localCutGauge localInterpolatedGauge
  rw [henv, hpt]
  exact interpolatedGauge_window hW' I.f.h _ (fun k hk => (hw.gauge k hk).symm) c1 c2

theorem localBaselineCost_eq (i : ℤ) (hi : i ∈ Icc s₀ s₁) :
    localBaselineCost I o i ω' = localBaselineCost I o i ω := by
  obtain ⟨hi0, hi1⟩ := hi
  have hi0' : (s₀ : ℝ) ≤ i := by exact_mod_cast hi0
  have hi1' : (i : ℝ) ≤ s₁ := by exact_mod_cast hi1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hw0 := hP.walls i ⟨by omega, by omega⟩
  have hw1 := hP.walls (i + 1) ⟨by omega, by omega⟩
  obtain ⟨e₀, he₀⟩ := hw0.wall
  obtain ⟨e₁, he₁⟩ := hw1.wall
  have c0 := localCutPair_shift2 I hI o i hb (by linarith) (by linarith) he₀ hw0.height
  have c1 := localCutPair_shift2 I hI o (i + 1) hb (by push_cast; linarith)
    (by push_cast; linarith) he₁ hw1.height
  have r0 := localCutPair_fst_range I o i ω (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3)
    (by linarith) (by linarith)
  have r1 := localCutPair_fst_range I o (i + 1) ω (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3)
    (by push_cast; linarith) (by push_cast; linarith)
  have henv : maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω' =
      maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω :=
    maskedEnvironment_eq I _ _ (hP.env i ⟨by omega, by omega⟩)
  unfold localBaselineCost
  rw [henv, c0, c1]
  simp only [Prod.fst_add]
  exact hb.rawOccurrenceCost_int I.f.h _ r0.1 r0.2 r1.1 r1.2

theorem localResidualArms_eq (i : ℤ) (hi : i ∈ Icc s₀ s₁) :
    localResidualArms hPF hp hMoment hμ I o i ω' = localResidualArms hPF hp hMoment hμ I o i ω := by
  obtain ⟨hi0, hi1⟩ := hi
  have hi0' : (s₀ : ℝ) ≤ i := by exact_mod_cast hi0
  have hi1' : (i : ℝ) ≤ s₁ := by exact_mod_cast hi1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hw0 := hP.walls i ⟨by omega, by omega⟩
  have hw1 := hP.walls (i + 1) ⟨by omega, by omega⟩
  obtain ⟨e₀, he₀⟩ := hw0.wall
  obtain ⟨e₁, he₁⟩ := hw1.wall
  have hW0 : WindowShift (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 e₀ := ⟨he₀.left, he₀.right, he₀.pos, he₀.clock⟩
  have hW1 : WindowShift (Links.wall I (primaryKey o) (i + 1) ω)
      (Links.wall I (primaryKey o) (i + 1) ω') (-3) 3 e₁ := ⟨he₁.left, he₁.right, he₁.pos, he₁.clock⟩
  have p0 := localCutPoint_windowShift I hI o i hb (by linarith) (by linarith) he₀ hw0.height
  have p1 := localCutPoint_windowShift I hI o (i + 1) hb (by push_cast; linarith)
    (by push_cast; linarith) he₁ hw1.height
  obtain ⟨r0, r1⟩ := primaryRow_near I hI o i ω
  have q0 := center_windowShift I (primaryKey o) i (Recipes.Primary.primaryRow I i) he₀ hw0.height r0
  have q1 := center_windowShift I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) he₁
    hw1.height r1
  have henv : maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω' =
      maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω :=
    maskedEnvironment_eq I _ _ (hP.env i ⟨by omega, by omega⟩)
  obtain ⟨a0, a1⟩ := clock_localCutPoint_window I hI o i ω
  obtain ⟨b0, b1⟩ := clock_localCutPoint_window I hI o (i + 1) ω
  have k0 := clock_center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω
  have k1 := clock_center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω
  have r0' := abs_le.mp r0
  have r1' := abs_le.mp r1
  unfold localResidualArms primaryCenter primaryWall
  rw [henv, p0, p1, q0, q1,
    correctedOccurrenceCost_window hW0 I.f.h _ (fun k hk => (hw0.gauge k hk).symm) a0 a1
      (by rw [k0]; linarith) (by rw [k0]; linarith),
    correctedOccurrenceCost_window hW1 I.f.h _ (fun k hk => (hw1.gauge k hk).symm)
      (by rw [k1]; linarith) (by rw [k1]; linarith) b0 b1]

omit hb in
theorem localX_eq (hY : InfimumAgreement hPF hp hMoment hμ I ω ω') (i : ℤ) (hi : i ∈ Icc s₀ s₁) :
    localX hPF hp hMoment hμ I (Links.primaryLink I o) i ω' =
      localX hPF hp hMoment hμ I (Links.primaryLink I o) i ω := by
  obtain ⟨hi0, hi1⟩ := hi
  have hw0 := hP.walls i ⟨by omega, by omega⟩
  have hw1 := hP.walls (i + 1) ⟨by omega, by omega⟩
  obtain ⟨e₀, he₀⟩ := hw0.wall
  obtain ⟨e₁, he₁⟩ := hw1.wall
  obtain ⟨r0, r1⟩ := primaryRow_near I hI o i ω
  unfold localX
  rw [Recipes.Integrator.templateOrientation_primaryLink I hI.two_links o]
  congr 1
  exact hY (primaryKey o) i (Recipes.Primary.primaryRow I i) e₀ e₁ he₀ he₁ hw0.height hw1.height
    r0 r1 hw0.gauge hw1.gauge
    (fun x hx => hP.env i ⟨by omega, by omega⟩ x (linkBox_subset_slotBox I o i hx))

/-- **The localized primary minima agree.** -/
theorem localPrimaryMinimum_eq (hY : InfimumAgreement hPF hp hMoment hμ I ω ω') (i : ℤ)
    (hi : i ∈ Icc s₀ s₁) :
    localPrimaryMinimum hPF hp hMoment hμ I o i ω' = localPrimaryMinimum hPF hp hMoment hμ I o i ω := by
  unfold localPrimaryMinimum localBaseline localError
  rw [localBaselineCost_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb i hi,
    localCutGauge_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb i ⟨hi.1, by have := hi.2; omega⟩,
    localCutGauge_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb (i + 1)
      ⟨by have := hi.1; omega, by have := hi.2; omega⟩,
    localResidualArms_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb i hi,
    localX_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hY i hi]

end Slot

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The localized cut gauges, residual arms and flags of two samples agree**, with the infimum
agreement as input. -/
theorem localFlags_agree_of (I : Run P p S) (hI : Side I) (M : ℝ) (o : Fin 2) (ω ω' : I.Ω)
    (s₀ s₁ : ℤ) (hY : InfimumAgreement hPF hp hMoment hμ I ω ω')
    (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) :
    ∀ j ∈ Icc s₀ s₁, (Recipes.Output.carrierFlag I (Output.localZ hPF hp hMoment hμ I) M o ω' j ↔
      Recipes.Output.carrierFlag I (Output.localZ hPF hp hMoment hμ I) M o ω j) := by
  obtain ⟨d₀, hd₀⟩ := hP.baseline
  have hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3)
      d₀ := ⟨hd₀.left, hd₀.right, hd₀.pos, hd₀.clock⟩
  intro j hj
  change M < localPrimaryMinimum hPF hp hMoment hμ I o j ω' ↔
    M < localPrimaryMinimum hPF hp hMoment hμ I o j ω
  rw [localPrimaryMinimum_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb hY j hj]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
