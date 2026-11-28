/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.CutGauges
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.TransitionRecords
import Mathlib.Tactic

/-! # Localized transition tests of two samples

A transition charge is a sum of:
* raw baseline and spare costs between occurrences of the shift ranges;
* the chain's two seams (`localChainEnds`): raw wall costs from a meeting occurrence to a center,
  and the gauges at the end centers;
* the 62 localized links, which agree by the infimum half of the link shift, and the 61 corrected
  center-to-center wall movements (`localChainInterior`);
* the spare gauges, which are inputs, and the cut gauge, which agrees by the localized cut gauge lemmas
  (`localCutGauge_eq`).

Meetings move with the renumberings (`localTransitionMeeting_shift`). The centers have clocks
`row − θ` within `2` and move too. So the charges agree. The arrivals (departures) exist together:
* the route agreement makes the routes equal up to the spare renumbering;
* the slot vertices agree on `s₀ … s₁ + 1` (`cutVertex_eq_of_shift`);
* the spare meeting occurrence is in the spare window's shift range;
* the marked spare cuts move by the same renumbering.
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

theorem isSome_dite_some {c : Prop} [Decidable c] {α : Type*} (f : c → α) :
    (if h : c then some (f h) else none).isSome ↔ c := by
  by_cases h : c <;> simp [h]

theorem transitionStart_zero (i : ℤ) : transitionStart 0 i = i := by
  simp [transitionStart]

theorem transitionStart_one (i : ℤ) : transitionStart 1 i = i - 63 := by
  simp [transitionStart]

theorem cutParameter_range (R : ParametrizedWalk) {A B t : ℝ} (hA : A ≤ t) (hB : t ≤ B) :
    (⌊cutParameter R A⌋ : ℝ) ≤ cutParameter R t ∧ cutParameter R t ≤ ⌈P1.lastParameter R B⌉ :=
  ⟨(Int.floor_le _).trans (P1.cutParameter_mono R hA),
    (P1.cutParameter_le_lastParameter R hB).trans (Int.le_ceil _)⟩

/-! ### The chain of a transition -/

section Chain

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (I : Run P p S) (o side : Fin 2) (i k : ℤ) (hk : transitionStart side i = k)
  {ω ω' : I.Ω} (e : ℤ → ℤ)
  (hW : ∀ J ∈ Icc (k + 1) (k + 63),
    Output.WallInputsAgree hPF hp hMoment hμ I (transitionKey I o side i) J ω ω')
  (he : ∀ J ∈ Icc (k + 1) (k + 63),
    Output.WindowAgree (Links.wall I (transitionKey I o side i) J ω)
      (Links.wall I (transitionKey I o side i) J ω') (-3) 3 (e J))
  (hnear : ∀ J ∈ Icc (k + 1) (k + 62),
    |transitionRow I side i J - wallHeight I (transitionKey I o side i) J ω| ≤ 2 ∧
      |transitionRow I side i J - wallHeight I (transitionKey I o side i) (J + 1) ω| ≤ 2)
  (henv : ∀ x ∈ transitionBox I o side i,
    Gauges.environment I (transitionKey I o side i) ω x =
      Gauges.environment I (transitionKey I o side i) ω' x)
include hk hW he hnear henv

/-- **The seams of the chain agree**, the meeting occurrences moved by the wall renumberings. -/
theorem localChainEnds_eq {first last : ℤ}
    (hf1 : ⌊cutParameter (Links.wall I (transitionKey I o side i) (k + 1) ω) (-3)⌋ ≤ first)
    (hf2 : first ≤ ⌈P1.lastParameter (Links.wall I (transitionKey I o side i) (k + 1) ω) 3⌉)
    (hl1 : ⌊cutParameter (Links.wall I (transitionKey I o side i) (k + 63) ω) (-3)⌋ ≤ last)
    (hl2 : last ≤ ⌈P1.lastParameter (Links.wall I (transitionKey I o side i) (k + 63) ω) 3⌉) :
    localChainEnds hPF hp hMoment hμ I o side i (first + e (k + 1)) (last + e (k + 63)) ω' =
      localChainEnds hPF hp hMoment hμ I o side i first last ω := by
  have hm := maskedEnvironment_eq I (transitionKey I o side i) (transitionBox I o side i) henv
  have w1 := hW (k + 1) ⟨by omega, by omega⟩
  have w63 := hW (k + 63) ⟨by omega, by omega⟩
  have e1 := he (k + 1) ⟨by omega, by omega⟩
  have e63 := he (k + 63) ⟨by omega, by omega⟩
  have hW1 : WindowShift (Links.wall I (transitionKey I o side i) (k + 1) ω)
      (Links.wall I (transitionKey I o side i) (k + 1) ω') (-3) 3 (e (k + 1)) :=
    ⟨e1.left, e1.right, e1.pos, e1.clock⟩
  have hW63 : WindowShift (Links.wall I (transitionKey I o side i) (k + 63) ω)
      (Links.wall I (transitionKey I o side i) (k + 63) ω') (-3) 3 (e (k + 63)) :=
    ⟨e63.left, e63.right, e63.pos, e63.clock⟩
  have n1 := (hnear (k + 1) ⟨le_rfl, by omega⟩).1
  have n63 : |transitionRow I side i (k + 62) -
      wallHeight I (transitionKey I o side i) (k + 63) ω| ≤ 2 := by
    have := (hnear (k + 62) ⟨by omega, le_rfl⟩).2
    rwa [show k + 62 + 1 = k + 63 by ring] at this
  have c1 := center_windowShift I (transitionKey I o side i) (k + 1)
    (transitionRow I side i (k + 1)) e1 w1.height n1
  have c63 := center_windowShift I (transitionKey I o side i) (k + 63)
    (transitionRow I side i (k + 62)) e63 w63.height n63
  have k1 := clock_center I (transitionKey I o side i) (k + 1) (transitionRow I side i (k + 1)) ω
  have k63 := clock_center I (transitionKey I o side i) (k + 63)
    (transitionRow I side i (k + 62)) ω
  have a1 := abs_le.mp n1
  have a63 := abs_le.mp n63
  have b1 : (⌊cutParameter (Links.wall I (transitionKey I o side i) (k + 1) ω) (-3)⌋ : ℝ) ≤
      (first : ℝ) := by exact_mod_cast hf1
  have b2 : (first : ℝ) ≤
      (⌈P1.lastParameter (Links.wall I (transitionKey I o side i) (k + 1) ω) 3⌉ : ℝ) := by
    exact_mod_cast hf2
  have b3 : (⌊cutParameter (Links.wall I (transitionKey I o side i) (k + 63) ω) (-3)⌋ : ℝ) ≤
      (last : ℝ) := by exact_mod_cast hl1
  have b4 : (last : ℝ) ≤
      (⌈P1.lastParameter (Links.wall I (transitionKey I o side i) (k + 63) ω) 3⌉ : ℝ) := by
    exact_mod_cast hl2
  have g1 : -3 ≤ (Links.wall I (transitionKey I o side i) (k + 1) ω).1.2
      (Links.center I (transitionKey I o side i) (k + 1) (transitionRow I side i (k + 1)) ω) := by
    rw [k1]; linarith
  have g2 : (Links.wall I (transitionKey I o side i) (k + 1) ω).1.2
      (Links.center I (transitionKey I o side i) (k + 1) (transitionRow I side i (k + 1)) ω) < 3 := by
    rw [k1]; linarith
  have g3 : -3 ≤ (Links.wall I (transitionKey I o side i) (k + 63) ω).1.2
      (Links.center I (transitionKey I o side i) (k + 63) (transitionRow I side i (k + 62)) ω) := by
    rw [k63]; linarith
  have g4 : (Links.wall I (transitionKey I o side i) (k + 63) ω).1.2
      (Links.center I (transitionKey I o side i) (k + 63) (transitionRow I side i (k + 62)) ω) < 3 := by
    rw [k63]; linarith
  unfold localChainEnds localInterpolatedGauge transitionEnv transitionWall transitionCenter
  rw [hk, hm, c1, c63]
  push_cast
  rw [hW1.rawOccurrenceCost_eq I.f.h _ b1 b2 (floor_cut_le_of_clock _ g1)
      (le_ceil_last_of_clock _ g2.le),
    interpolatedGauge_window hW1 I.f.h _ (fun j hj => (w1.gauge j hj).symm) g1 g2,
    interpolatedGauge_window hW63 I.f.h _ (fun j hj => (w63.gauge j hj).symm) g3 g4,
    hW63.rawOccurrenceCost_eq I.f.h _ (floor_cut_le_of_clock _ g3) (le_ceil_last_of_clock _ g4.le)
      b3 b4]

/-- **The interior of the chain agrees**: the links by the link shift, the wall movements between centers. -/
theorem localChainInterior_eq (hY : InfimumAgreement hPF hp hMoment hμ I ω ω')
    (hbox : ∀ J ∈ Icc (k + 1) (k + 62),
      linkBox I (transitionKey I o side i) J (transitionRow I side i J) ⊆ transitionBox I o side i) :
    localChainInterior hPF hp hMoment hμ I o side i ω' =
      localChainInterior hPF hp hMoment hμ I o side i ω := by
  have hm := maskedEnvironment_eq I (transitionKey I o side i) (transitionBox I o side i) henv
  unfold localChainInterior transitionEnv transitionWall transitionCenter
  rw [hk, hm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun t _ => ?_
    have ht := t.isLt
    have hJ : k + 1 + ((t : ℕ) : ℤ) ∈ Icc (k + 1) (k + 62) := ⟨by omega, by omega⟩
    have hJ1 : k + 1 + ((t : ℕ) : ℤ) ∈ Icc (k + 1) (k + 63) := ⟨by omega, by omega⟩
    have hJ2 : k + 1 + ((t : ℕ) : ℤ) + 1 ∈ Icc (k + 1) (k + 63) := ⟨by omega, by omega⟩
    obtain ⟨n0, n1⟩ := hnear _ hJ
    unfold localTransitionLink
    congr 1
    exact hY (transitionKey I o side i) _ _ _ _ (he _ hJ1) (he _ hJ2) (hW _ hJ1).height
      (hW _ hJ2).height n0 n1 (hW _ hJ1).gauge (hW _ hJ2).gauge
      (fun x hx => henv x (hbox _ hJ hx))
  · refine Finset.sum_congr rfl fun t _ => ?_
    have ht := t.isLt
    have hJ : k + 2 + ((t : ℕ) : ℤ) ∈ Icc (k + 1) (k + 63) := ⟨by omega, by omega⟩
    have w := hW _ hJ
    have ew := he _ hJ
    have hWJ : WindowShift (Links.wall I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ)) ω)
        (Links.wall I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ)) ω') (-3) 3
        (e (k + 2 + ((t : ℕ) : ℤ))) := ⟨ew.left, ew.right, ew.pos, ew.clock⟩
    have n0 : |transitionRow I side i (k + 1 + ((t : ℕ) : ℤ)) -
        wallHeight I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ)) ω| ≤ 2 := by
      have := (hnear (k + 1 + ((t : ℕ) : ℤ)) ⟨by omega, by omega⟩).2
      rwa [show k + 1 + ((t : ℕ) : ℤ) + 1 = k + 2 + ((t : ℕ) : ℤ) by ring] at this
    have n1 := (hnear (k + 2 + ((t : ℕ) : ℤ)) ⟨by omega, by omega⟩).1
    have c0 := center_windowShift I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ))
      (transitionRow I side i (k + 1 + ((t : ℕ) : ℤ))) ew w.height n0
    have c1 := center_windowShift I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ))
      (transitionRow I side i (k + 2 + ((t : ℕ) : ℤ))) ew w.height n1
    have k0 := clock_center I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ))
      (transitionRow I side i (k + 1 + ((t : ℕ) : ℤ))) ω
    have k1 := clock_center I (transitionKey I o side i) (k + 2 + ((t : ℕ) : ℤ))
      (transitionRow I side i (k + 2 + ((t : ℕ) : ℤ))) ω
    have a0 := abs_le.mp n0
    have a1 := abs_le.mp n1
    rw [c0, c1, correctedOccurrenceCost_window hWJ I.f.h _ (fun j hj => (w.gauge j hj).symm)
      (by rw [k0]; linarith) (by rw [k0]; linarith) (by rw [k1]; linarith) (by rw [k1]; linarith)]

end Chain

/-! ### Charges and tests of two samples -/

section Tests

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (I : Run P p S)

theorem localTransition_zero (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    localTransition hPF hp hMoment hμ I o 0 i ω =
      (localIncomingRaw hPF hp hMoment hμ I o i ω - spareGauge hPF hp hMoment hμ I o (i + 64) ω +
        localCutGauge hPF hp hMoment hμ I o i ω) / I.β := by
  show (if (0 : Fin 2) = 0 then _ else _) = _
  exact ite_eq_left rfl

theorem localTransition_one (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    localTransition hPF hp hMoment hμ I o 1 i ω =
      (localOutgoingRaw hPF hp hMoment hμ I o i ω - localCutGauge hPF hp hMoment hμ I o (i + 1) ω +
        spareGauge hPF hp hMoment hμ I o (i - 63) ω) / I.β := by
  show (if (1 : Fin 2) = 0 then _ else _) = _
  exact ite_eq_right (by decide)

variable (hI : Side I) (o : Fin 2) (s₀ s₁ : ℤ) {ω ω' : I.Ω}
  (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁)
  (hT : Output.TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) {d₀ d : ℤ}
  (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀)
  (hsp : WindowShift (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d)
  (hY : InfimumAgreement hPF hp hMoment hμ I ω ω')

include hI hP hb in
/-- **The slot vertices agree** on `s₀, …, s₁ + 1`. -/
theorem primaryVertex_val_eq (j : ℤ) (hj : j ∈ Icc s₀ (s₁ + 1)) :
    (Output.primaryVertex I o j ω').val = (Output.primaryVertex I o j ω).val := by
  have hj0 : (s₀ : ℝ) ≤ j := by exact_mod_cast hj.1
  have hj1 : (j : ℝ) ≤ s₁ + 1 := by exact_mod_cast hj.2
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hw := hP.walls j ⟨by have := hj.1; omega, by have := hj.2; omega⟩
  obtain ⟨e, he⟩ := hw.wall
  have hc := cutVertex_eq_of_shift I hI o j hb (by linarith) (by linarith) he hw.height
  unfold Output.primaryVertex Deterministic.Slots.boundedSlotVertex
  dsimp only
  rw [hc]

include hI hP hT hb hsp hY

/-- **The incoming charges agree.** -/
theorem localIncomingRaw_eq (j : ℤ) (hj : j ∈ Icc s₀ s₁) :
    localIncomingRaw hPF hp hMoment hμ I o j ω' = localIncomingRaw hPF hp hMoment hμ I o j ω := by
  obtain ⟨hj0, hj1⟩ := hj
  have hj0' : (s₀ : ℝ) ≤ j := by exact_mod_cast hj0
  have hj1' : (j : ℝ) ≤ s₁ := by exact_mod_cast hj1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  have hj' : j ∈ Icc (s₀ - 1) (s₁ + 1) := ⟨by omega, by omega⟩
  choose! e he using fun J (hJ : J ∈ Icc (j - 70) (j + 70)) => (hT.walls 0 j hj' J hJ).wall
  have hwP := hP.walls j ⟨by omega, by omega⟩
  obtain ⟨eP, heP⟩ := hwP.wall
  have hcut := localCutPair_shift2 I hI o j hb (by linarith) (by linarith) heP hwP.height
  have rcut := localCutPair_fst_range I o j ω (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3)
    (by linarith) (by linarith)
  have mfirst := localTransitionMeeting_shift I hI o 0 j (j + 1) hb (lift := 0)
    (by push_cast; linarith) (by push_cast; linarith) le_rfl zero_le_one
    (he (j + 1) ⟨by omega, by omega⟩) (hT.walls 0 j hj' (j + 1) ⟨by omega, by omega⟩).height
  have mlast := localTransitionMeeting_shift I hI o 0 j (j + 63) hsp
    (lift := 10 * Recipes.Primary.slope I) (by push_cast; linarith) (by push_cast; linarith)
    (by linarith) (by linarith) (he (j + 63) ⟨by omega, by omega⟩)
    (hT.walls 0 j hj' (j + 63) ⟨by omega, by omega⟩).height
  have rfirst := localTransitionMeeting_range I hI o 0 j (j + 1) (baselineRoad I o ω)
    (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3) (lift := 0) (by push_cast; linarith)
    (by push_cast; linarith) le_rfl zero_le_one ω
  have rlast := localTransitionMeeting_range I hI o 0 j (j + 63) (spareRoad I o ω)
    (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
  have hspc : spareCut I o (j + 64) ω' = spareCut I o (j + 64) ω + d :=
    hsp.cutParameter_eq (by push_cast; linarith) (by push_cast; linarith)
  have rsc : (⌊cutParameter (spareRoad I o ω) ((s₀ : ℝ) - 70)⌋ : ℝ) ≤ spareCut I o (j + 64) ω ∧
      spareCut I o (j + 64) ω ≤ ⌈P1.lastParameter (spareRoad I o ω) ((s₁ : ℝ) + 70)⌉ :=
    cutParameter_range (spareRoad I o ω) (by push_cast; linarith) (by push_cast; linarith)
  have hends := localChainEnds_eq hPF hp hMoment hμ I o 0 j j (transitionStart_zero j) e
    (fun J hJ => hT.walls 0 j hj' J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => he J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => incomingRow_near I hI o j J (by have := hJ.1; omega) (by have := hJ.2; omega) ω)
    (hT.env 0 j hj') rfirst.2.2.1 rfirst.2.2.2 rlast.2.2.1 rlast.2.2.2
  have hint := localChainInterior_eq hPF hp hMoment hμ I o 0 j j (transitionStart_zero j) e
    (fun J hJ => hT.walls 0 j hj' J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => he J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => incomingRow_near I hI o j J (by have := hJ.1; omega) (by have := hJ.2; omega) ω)
    (hT.env 0 j hj') hY
    (fun J hJ => linkBox_subset I o 0 j J (by have := hJ.1; omega) (by have := hJ.2; omega))
  have henvT : transitionEnv I o 0 j ω' = transitionEnv I o 0 j ω :=
    maskedEnvironment_eq I _ _ (hT.env 0 j hj')
  have hcast : (((localTransitionMeeting I o 0 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
      (j + 63) ω).1 + d : ℤ) : ℝ) = ((localTransitionMeeting I o 0 j (spareRoad I o ω)
      (10 * Recipes.Primary.slope I) (j + 63) ω).1 : ℝ) + (d : ℝ) := by push_cast; ring
  unfold localIncomingRaw
  rw [hcut, mfirst, mlast, henvT, hspc]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [hends, hint, hb.rawOccurrenceCost_int I.f.h _ rcut.1 rcut.2 rfirst.1 rfirst.2.1, hcast,
    hsp.rawOccurrenceCost_eq I.f.h _ (by exact_mod_cast rlast.1) (by exact_mod_cast rlast.2.1)
      rsc.1 rsc.2]

/-- **The outgoing charges agree.** -/
theorem localOutgoingRaw_eq (j : ℤ) (hj : j ∈ Icc s₀ s₁) :
    localOutgoingRaw hPF hp hMoment hμ I o j ω' = localOutgoingRaw hPF hp hMoment hμ I o j ω := by
  obtain ⟨hj0, hj1⟩ := hj
  have hj0' : (s₀ : ℝ) ≤ j := by exact_mod_cast hj0
  have hj1' : (j : ℝ) ≤ s₁ := by exact_mod_cast hj1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  have hj' : j ∈ Icc (s₀ - 1) (s₁ + 1) := ⟨by omega, by omega⟩
  choose! e he using fun J (hJ : J ∈ Icc (j - 70) (j + 70)) => (hT.walls 1 j hj' J hJ).wall
  have hwP := hP.walls (j + 1) ⟨by omega, by omega⟩
  obtain ⟨eP, heP⟩ := hwP.wall
  have hcut := localCutPair_shift2 I hI o (j + 1) hb (by push_cast; linarith)
    (by push_cast; linarith) heP hwP.height
  have rcut := localCutPair_fst_range I o (j + 1) ω (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3)
    (by push_cast; linarith) (by push_cast; linarith)
  have mfirst := localTransitionMeeting_shift I hI o 1 j (j - 62) hsp
    (lift := 10 * Recipes.Primary.slope I) (by push_cast; linarith) (by push_cast; linarith)
    (by linarith) (by linarith) (he (j - 62) ⟨by omega, by omega⟩)
    (hT.walls 1 j hj' (j - 62) ⟨by omega, by omega⟩).height
  have mlast := localTransitionMeeting_shift I hI o 1 j j hb (lift := 0)
    (by linarith) (by linarith) le_rfl zero_le_one (he j ⟨by omega, by omega⟩)
    (hT.walls 1 j hj' j ⟨by omega, by omega⟩).height
  have rfirst := localTransitionMeeting_range I hI o 1 j (j - 62) (spareRoad I o ω)
    (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
  have rlast := localTransitionMeeting_range I hI o 1 j j (baselineRoad I o ω)
    (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3) (lift := 0) (by linarith) (by linarith) le_rfl
    zero_le_one ω
  have hspc : spareCut I o (j - 63) ω' = spareCut I o (j - 63) ω + d :=
    hsp.cutParameter_eq (by push_cast; linarith) (by push_cast; linarith)
  have rsc : (⌊cutParameter (spareRoad I o ω) ((s₀ : ℝ) - 70)⌋ : ℝ) ≤ spareCut I o (j - 63) ω ∧
      spareCut I o (j - 63) ω ≤ ⌈P1.lastParameter (spareRoad I o ω) ((s₁ : ℝ) + 70)⌉ :=
    cutParameter_range (spareRoad I o ω) (by push_cast; linarith) (by push_cast; linarith)
  have h62 : j - 63 + 1 = j - 62 := by ring
  have h63 : j - 63 + 63 = j := by ring
  have f1 : ⌊cutParameter (Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) (-3)⌋ ≤
      (localTransitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I) (j - 62) ω).2 := by
    rw [h62]; exact rfirst.2.2.1
  have f2 : (localTransitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
      (j - 62) ω).2 ≤ ⌈P1.lastParameter (Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) 3⌉ := by
    rw [h62]; exact rfirst.2.2.2
  have l1 : ⌊cutParameter (Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) (-3)⌋ ≤
      (localTransitionMeeting I o 1 j (baselineRoad I o ω) 0 j ω).2 := by
    rw [h63]; exact rlast.2.2.1
  have l2 : (localTransitionMeeting I o 1 j (baselineRoad I o ω) 0 j ω).2 ≤
      ⌈P1.lastParameter (Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) 3⌉ := by
    rw [h63]; exact rlast.2.2.2
  have hends := localChainEnds_eq hPF hp hMoment hμ I o 1 j (j - 63) (transitionStart_one j) e
    (fun J hJ => hT.walls 1 j hj' J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => he J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => outgoingRow_near I hI o j J (by have := hJ.1; omega) (by have := hJ.2; omega) ω)
    (hT.env 1 j hj') f1 f2 l1 l2
  rw [h62, h63] at hends
  have hint := localChainInterior_eq hPF hp hMoment hμ I o 1 j (j - 63) (transitionStart_one j) e
    (fun J hJ => hT.walls 1 j hj' J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => he J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩)
    (fun J hJ => outgoingRow_near I hI o j J (by have := hJ.1; omega) (by have := hJ.2; omega) ω)
    (hT.env 1 j hj') hY
    (fun J hJ => linkBox_subset I o 1 j J (by have := hJ.1; omega) (by have := hJ.2; omega))
  have henvT : transitionEnv I o 1 j ω' = transitionEnv I o 1 j ω :=
    maskedEnvironment_eq I _ _ (hT.env 1 j hj')
  have hcast : (((localTransitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
      (j - 62) ω).1 + d : ℤ) : ℝ) = ((localTransitionMeeting I o 1 j (spareRoad I o ω)
      (10 * Recipes.Primary.slope I) (j - 62) ω).1 : ℝ) + (d : ℝ) := by push_cast; ring
  unfold localOutgoingRaw
  rw [hcut, mfirst, mlast, henvT, hspc]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [hends, hint, hcast,
    hsp.rawOccurrenceCost_eq I.f.h _ rsc.1 rsc.2 (by exact_mod_cast rfirst.1)
      (by exact_mod_cast rfirst.2.1),
    hb.rawOccurrenceCost_int I.f.h _ rlast.1 rlast.2.1 rcut.1 rcut.2]

end Tests

/-! ### Existence of the arrivals and departures -/

section Existence

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (I : Run P p S) (hI : Side I) (o : Fin 2) (s₀ s₁ : ℤ) {ω ω' : I.Ω} {d : ℤ}
  (hsp : WindowShift (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d)
include hI hsp

/-- **The incoming arrivals exist together.** -/
theorem incomingArrival_isSome_iff (j : ℤ) (hj : j ∈ Icc s₀ s₁)
    (hr : Output.localIncomingRoute hPF hp hMoment hμ I o j ω' =
      (Output.localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2))
    (hv : (Output.primaryVertex I o j ω').val = (Output.primaryVertex I o j ω).val) :
    (Output.localIncomingArrival hPF hp hMoment hμ I o j ω').isSome ↔
      (Output.localIncomingArrival hPF hp hMoment hμ I o j ω).isSome := by
  obtain ⟨hj0, hj1⟩ := hj
  have hj0' : (s₀ : ℝ) ≤ j := by exact_mod_cast hj0
  have hj1' : (j : ℝ) ≤ s₁ := by exact_mod_cast hj1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  have hcut : cutParameter (spareRoad I o ω') ((j + Deterministic.Slots.transitionLength : ℤ) : ℝ) =
      cutParameter (spareRoad I o ω) ((j + Deterministic.Slots.transitionLength : ℤ) : ℝ) + d :=
    hsp.cutParameter_eq (by simp only [Deterministic.Slots.transitionLength]; push_cast; linarith)
      (by simp only [Deterministic.Slots.transitionLength]; push_cast; linarith)
  unfold Output.localIncomingArrival
  rw [hr]
  cases hq : Output.localIncomingRoute hPF hp hMoment hμ I o j ω with
  | none => simp
  | some q =>
    have hq1 := localIncomingRoute_fst hPF hp hMoment hμ hq
    obtain ⟨r1, r2, -, -⟩ := localTransitionMeeting_range I hI o 0 j (j + 63) (spareRoad I o ω)
      (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
    have hpos : (spareRoad I o ω').1.1 (q.1 + d) = (spareRoad I o ω).1.1 q.1 := by
      rw [hq1]; exact hsp.pos _ r1 r2
    simp only [Option.map_some, Option.bind_some]
    rw [isSome_dite_some, isSome_dite_some, hv, hpos, hcut]
    push_cast
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩⟩

/-- **The outgoing departures exist together.** -/
theorem outgoingDeparture_isSome_iff (j : ℤ) (hj : j ∈ Icc s₀ s₁)
    (hr : Output.localOutgoingRoute hPF hp hMoment hμ I o j ω' =
      (Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2))
    (hv : (Output.primaryVertex I o (j + 1) ω').val = (Output.primaryVertex I o (j + 1) ω).val) :
    (Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω').isSome ↔
      (Output.localOutgoingDeparture hPF hp hMoment hμ I o j ω).isSome := by
  obtain ⟨hj0, hj1⟩ := hj
  have hj0' : (s₀ : ℝ) ≤ j := by exact_mod_cast hj0
  have hj1' : (j : ℝ) ≤ s₁ := by exact_mod_cast hj1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  have hcut : cutParameter (spareRoad I o ω')
      ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ) =
      cutParameter (spareRoad I o ω) ((j + 1 - Deterministic.Slots.transitionLength : ℤ) : ℝ) + d :=
    hsp.cutParameter_eq (by simp only [Deterministic.Slots.transitionLength]; push_cast; linarith)
      (by simp only [Deterministic.Slots.transitionLength]; push_cast; linarith)
  unfold Output.localOutgoingDeparture
  rw [hr]
  cases hq : Output.localOutgoingRoute hPF hp hMoment hμ I o j ω with
  | none => simp
  | some q =>
    have hq1 := localOutgoingRoute_fst hPF hp hMoment hμ hq
    obtain ⟨r1, r2, -, -⟩ := localTransitionMeeting_range I hI o 1 j (j - 63 + 1) (spareRoad I o ω)
      (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
    have hpos : (spareRoad I o ω').1.1 (q.1 + d) = (spareRoad I o ω).1.1 q.1 := by
      rw [hq1]; exact hsp.pos _ r1 r2
    simp only [Option.map_some, Option.bind_some]
    rw [isSome_dite_some, isSome_dite_some, hv, hpos, hcut]
    push_cast
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩⟩

end Existence

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The localized transition tests of two samples agree**, from the infimum agreement and the
route agreement. -/
theorem localTests_agree_of (I : Run P p S) (hI : Side I) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ)
    (hY : InfimumAgreement hPF hp hMoment hμ I ω ω')
    (hR : ∃ d : ℤ, Output.WindowAgree (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70)
        ((s₁ : ℝ) + 70) d ∧
      (∀ j ∈ Icc s₀ s₁, Output.localIncomingRoute hPF hp hMoment hμ I o j ω' =
        (Output.localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) ∧
      (∀ j ∈ Icc s₀ s₁, Output.localOutgoingRoute hPF hp hMoment hμ I o j ω' =
        (Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)))
    (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁)
    (hT : Output.TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁)
    (hS : Output.SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) :
    (∀ j ∈ Icc s₀ s₁, Output.localIncomingTest hPF hp hMoment hμ I o ω' j ↔
      Output.localIncomingTest hPF hp hMoment hμ I o ω j) ∧
    (∀ j ∈ Icc s₀ s₁, Output.localOutgoingTest hPF hp hMoment hμ I o ω' j ↔
      Output.localOutgoingTest hPF hp hMoment hμ I o ω j) := by
  obtain ⟨d, hd, hin, hout⟩ := hR
  have hsp : WindowShift (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d :=
    ⟨hd.left, hd.right, hd.pos, hd.clock⟩
  obtain ⟨d₀, hd₀⟩ := hP.baseline
  have hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3)
      d₀ := ⟨hd₀.left, hd₀.right, hd₀.pos, hd₀.clock⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · unfold Output.localIncomingTest
    rw [localTransition_zero, localTransition_zero,
      localIncomingRaw_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hT hb hsp hY j hj,
      ← hS.gauge (j + 64) ⟨by have := hj.1; omega, by have := hj.2; omega⟩,
      localCutGauge_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb j ⟨hj.1, by have := hj.2; omega⟩,
      incomingArrival_isSome_iff hPF hp hMoment hμ I hI o s₀ s₁ hsp j hj (hin j hj)
        (primaryVertex_val_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb j
          ⟨hj.1, by have := hj.2; omega⟩)]
  · unfold Output.localOutgoingTest
    rw [localTransition_one, localTransition_one,
      localOutgoingRaw_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hT hb hsp hY j hj,
      localCutGauge_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb (j + 1)
        ⟨by have := hj.1; omega, by have := hj.2; omega⟩,
      ← hS.gauge (j - 63) ⟨by have := hj.1; omega, by have := hj.2; omega⟩,
      outgoingDeparture_isSome_iff hPF hp hMoment hμ I hI o s₀ s₁ hsp j hj (hout j hj)
        (primaryVertex_val_eq hPF hp hMoment hμ I hI o s₀ s₁ hP hb (j + 1)
          ⟨by have := hj.1; omega, by have := hj.2; omega⟩)]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
