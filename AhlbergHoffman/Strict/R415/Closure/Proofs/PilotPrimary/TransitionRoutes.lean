/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.PrimaryCost
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionHits
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotOutput.Routes
import Mathlib.Tactic

/-! # Every transition route exists

Every chain link is selected (the attainment of the link infimum); its wall clocks lie within `s/25` of the centers at
its row (`Links.Crossing` windows). Consecutive rows differ by `s(1 ± 10/64) > 2s/25`, so every
wall arm between consecutive links is forward; at the two ends the clearances `47s/64` (incoming)
and `17s/64` (outgoing) exceed `s/25` plus the meeting window `(1+s)8r`, so the arms from and to
the canonical meetings (the transition meeting windows) are forward; the baseline pieces join cuts and meetings a
unit apart in clock; the spare meetings are within `8r` of the marked spare cuts `k ± 63`, hence
before `k + 64` (after `j + 1 - 64`). The route's ends are the cut vertices, which lie in their
slot regions on the baseline tracking event, so they are the bounded primary vertices.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Concatenations of SI paths -/

theorem forwardSI_eq (R : ParametrizedWalk) (a b : ℤ) (h : a ≤ b) :
    Recipes.Output.forwardSI R a b = some ⟨_, _, forwardPortion R a b h⟩ := dite_eq_left h

theorem appendSI_eq (p q : SIPath) (h : p.finish = q.start) :
    Recipes.Output.appendSI p q =
      some ⟨p.start, q.finish, p.walk.append (q.walk.copy h.symm rfl)⟩ := dite_eq_left h

theorem chainSI_two (p q r : SIPath) (h₁ : p.finish = q.start) (h₂ : q.finish = r.start) :
    ∃ t : SIPath, Recipes.Output.chainSI p [q, r] = some t ∧ t.start = p.start ∧
      t.finish = r.finish := by
  refine ⟨⟨p.start, r.finish, (p.walk.append (q.walk.copy h₁.symm rfl)).append
    (r.walk.copy h₂.symm rfl)⟩, ?_, rfl, rfl⟩
  simp only [Recipes.Output.chainSI, appendSI_eq p q h₁, Option.bind_some]
  rw [appendSI_eq ⟨p.start, q.finish, p.walk.append (q.walk.copy h₁.symm rfl)⟩ r h₂]
  rfl

theorem chainSI_three (p q r t : SIPath) (h₁ : p.finish = q.start) (h₂ : q.finish = r.start)
    (h₃ : r.finish = t.start) :
    ∃ u : SIPath, Recipes.Output.chainSI p [q, r, t] = some u ∧ u.start = p.start ∧
      u.finish = t.finish := by
  have e : Recipes.Output.chainSI p [q, r, t] = Recipes.Output.chainSI
      ⟨p.start, q.finish, p.walk.append (q.walk.copy h₁.symm rfl)⟩ [r, t] := by
    simp only [Recipes.Output.chainSI, appendSI_eq p q h₁, Option.bind_some]
  rw [e]
  exact chainSI_two _ r t h₂ h₃

/-- The window facts of a canonical meeting whose window is nonempty. -/
theorem meetPair_spec (R W : ParametrizedWalk) (a b c d : ℝ)
    (h : ∃ i j, P1.windowMeeting a b c d (R, W) i j) :
    P1.windowMeeting a b c d (R, W) (Recipes.Primary.meetPair R W a b c d).1
      (Recipes.Primary.meetPair R W a b c d).2 := by
  unfold Recipes.Primary.meetPair
  rw [dite_eq_left h]
  exact (P1.canonicalWindowPair_spec _ _ _ _ ⟨(R, W), h⟩).1

/-- A spare (or baseline) occurrence whose clock is below `t` precedes the cut parameter `t`. -/
theorem le_cutParameter_of_clock_lt (R : ParametrizedWalk) (q : ℤ) (t : ℝ)
    (h : R.1.2 q < t) : (q : ℝ) ≤ cutParameter R t := by
  by_contra hn
  have hc := (P1.cutParameter_le_iff R t q).mp (le_of_not_ge hn)
  linarith

/-! ### The chain of links -/

/-- Forward wall arms between consecutive selected links make the whole chain exist. -/
theorem tChain_some {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hμ : IsShapeNorm P μ) (I : Run P p S) (o side : Fin 2) (i k : ℤ) (row : ℤ → ℝ)
    (ω : I.Ω) (L U : ℤ → ℝ) (hgap : ∀ J, U J < L (J + 1))
    (hlink : ∀ J : ℤ, k + 1 ≤ J → J ≤ k + 62 → ∃ (a b : ℤ) (q : grid.Walk
        ((transitionWall I o side i J ω).1.1 a) ((transitionWall I o side i (J + 1) ω).1.1 b)),
      Closure.Output.tLink hPF hp hMoment hμ I o side i J (row J) ω =
          some ((a, b), ⟨_, _, q⟩) ∧
        L J ≤ (transitionWall I o side i J ω).1.2 a ∧
        (transitionWall I o side i (J + 1) ω).1.2 b ≤ U J) :
    ∀ m : ℕ, m ≤ 61 → ∃ (a₁ b₁ a b J : ℤ) (path : SIPath),
      Closure.Output.tChain hPF hp hMoment hμ I o side i k row ω m =
          some ((a₁, b₁), (a, b), path) ∧ J = k + 1 + m ∧
        path.start = (transitionWall I o side i (k + 1) ω).1.1 a₁ ∧
        path.finish = (transitionWall I o side i (J + 1) ω).1.1 b ∧
        L (k + 1) ≤ (transitionWall I o side i (k + 1) ω).1.2 a₁ ∧
        (transitionWall I o side i (J + 1) ω).1.2 b ≤ U J := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨a, b, q, hq, hL, hU⟩ := hlink (k + 1) le_rfl (by omega)
    refine ⟨a, b, a, b, k + 1, ⟨_, _, q⟩, ?_, by simp, rfl, rfl, hL, hU⟩
    simp only [Closure.Output.tChain, hq, Option.map_some]
  | succ m ih =>
    intro hm
    obtain ⟨a₁, b₁, a, b, J, path, hc, hJ, hs, hf, hL₁, hU⟩ := ih (by omega)
    obtain ⟨a', b', q', hq', hL', hU'⟩ :=
      hlink (k + 1 + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
    have hidx : J + 1 = k + 1 + ((m + 1 : ℕ) : ℤ) := by rw [hJ]; push_cast; ring
    have hg := hgap J
    rw [hidx] at hf hU hg
    have hba : b ≤ a' :=
      occurrence_le_of_clock_le _ (lt_of_le_of_lt hU (lt_of_lt_of_le hg hL'))
    obtain ⟨t, ht, hts, htf⟩ := chainSI_two path
      ⟨_, _, forwardPortion (transitionWall I o side i (k + 1 + ((m + 1 : ℕ) : ℤ)) ω) b a' hba⟩
      ⟨_, _, q'⟩ hf rfl
    refine ⟨a₁, b₁, a', b', k + 1 + ((m + 1 : ℕ) : ℤ), t, ?_, rfl, hts.trans hs, htf, hL₁, hU'⟩
    simp only [Closure.Output.tChain, hc, hq', Option.bind_some,
      forwardSI_eq _ _ _ hba, ht, Option.map_some]

/-! ### Rows, cuts and bounded vertices -/

theorem transitionRow_step (I : Run P p S) (side : Fin 2) (i J : ℤ) :
    (I.plan.g.s : ℝ) / 2 ≤ Closure.Improvement.transitionRow I side i (J + 1) -
      Closure.Improvement.transitionRow I side i J := by
  have hs := slope_pos I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  unfold Closure.Improvement.transitionRow Closure.Improvement.transitionRowAbs
  split_ifs
  · have h := incomingRow_step (Recipes.Primary.slope I) i J
    rw [hsl] at h ⊢
    linarith
  · have h := outgoingRow_step (Recipes.Primary.slope I) (i - 63) J
    rw [hsl] at h ⊢
    linarith

/-- The clock of the total cut of slot `j` on the tracking event. -/
theorem totalCut_clock (I : Run P p S) (o : Fin 2) (ω : I.Ω) (hcut : ∀ i, CutHit I o i ω)
    (j : ℤ) :
    (j : ℝ) - Recipes.Primary.cutRadius I ≤
        (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) ∧
      (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) ≤
        (j : ℝ) + Recipes.Primary.cutRadius I := by
  have D : PrimaryMeetings (baselineRoad I o ω) (Closure.Output.walls I o ω)
      (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I)
      (Closure.Output.offsets I o ω) := ⟨hcut⟩
  have h := D.baseline_cut_bounds j
  rw [← (D.totalPrimaryVertex_eq j).1] at h
  exact h

/-- On the tracking event the bounded primary vertex is the cut vertex. -/
theorem primaryVertex_val (I : Run P p S) (o : Fin 2) (ω : I.Ω)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω) (j : ℤ) :
    (Closure.Output.primaryVertex I o j ω).val =
      (baselineRoad I o ω).1.1 (Closure.Output.totalCut I o j ω) := by
  have hb := totalCut_clock I o ω hcut j
  have hb0 : (j : ℝ) - 8 * (Recipes.Primary.slope I / 1000) ≤
      (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) := hb.1
  have hb1 : (baselineRoad I o ω).1.2 (Closure.Output.totalCut I o j ω) ≤
      (j : ℝ) + 8 * (Recipes.Primary.slope I / 1000) := hb.2
  exact boundedVertex_eq _ _ _ (primary_cut_mem_slotVertexRegion (Recipes.Primary.geometry I o)
    (baselineRoad I o ω) (I.n : ℝ) (Recipes.Primary.slope I / 1000) j
    (Closure.Output.totalCut I o j ω) (hR _) (abs_le.mpr ⟨by linarith, by linarith⟩))

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A selected transition link with its two clock windows. -/
theorem tLink_data (I : Run P p S) (o side : Fin 2) (i J : ℤ) (ω : I.Ω)
    (hL : ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o side i) J
      (Closure.Improvement.transitionRow I side i J) ω = some κ) :
    ∃ (a b : ℤ) (q : grid.Walk ((transitionWall I o side i J ω).1.1 a)
        ((transitionWall I o side i (J + 1) ω).1.1 b)),
      Closure.Output.tLink hPF hp hMoment hμ I o side i J
          (Closure.Improvement.transitionRow I side i J) ω = some ((a, b), ⟨_, _, q⟩) ∧
        Closure.Improvement.transitionRow I side i J - wallHeight I (transitionKey I o side i) J ω -
          (I.plan.g.s : ℝ) / 25 ≤ (transitionWall I o side i J ω).1.2 a ∧
        (transitionWall I o side i (J + 1) ω).1.2 b ≤
          Closure.Improvement.transitionRow I side i J -
            wallHeight I (transitionKey I o side i) (J + 1) ω + (I.plan.g.s : ℝ) / 25 := by
  obtain ⟨κ, hsel⟩ := hL
  have hel : Closure.Output.VertexEligible I (transitionKey I o side i) J
      (Closure.Improvement.transitionRow I side i J) ω κ :=
    (Recipes.Output.firstMinimum_some hsel).1
  obtain ⟨_, hca, hcb, _⟩ := hel.choose_spec.choose_spec
  have hcen : ∀ j, (Links.wall I (transitionKey I o side i) j ω).1.2
      (Links.center I (transitionKey I o side i) j (Closure.Improvement.transitionRow I side i J)
        ω) = Closure.Improvement.transitionRow I side i J -
          wallHeight I (transitionKey I o side i) j ω :=
    fun j => P1.clock_cutParameter _ _
  have hlw := hel.choose_spec.choose.left_window
  have hrw := hel.choose_spec.choose.right_window
  rw [hca, hcen] at hlw
  rw [hcb, hcen] at hrw
  have hl := abs_le.mp hlw
  have hr := abs_le.mp hrw
  refine ⟨_, _, hel.choose, ?_, ?_, ?_⟩
  · unfold Closure.Output.tLink Closure.Output.selectedLink
    rw [hsel]
    exact dite_eq_left hel
  · show _ ≤ (Links.wall I (transitionKey I o side i) J ω).1.2 _
    linarith [hl.1]
  · show (Links.wall I (transitionKey I o side i) (J + 1) ω).1.2 _ ≤ _
    linarith [hr.2]

/-- **The incoming arrival of slot `i` exists**, on the tracking event, the two meeting
windows and the selection of the 62 links. -/
theorem incoming_isSome (I : Run P p S) (o : Fin 2) (ω : I.Ω) (i : ℤ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hcut : ∀ j, CutHit I o j ω)
    (hF : ∃ a b, P1.windowMeeting (((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 i) (i + 1) ω - Recipes.Primary.heightRadius I)
        ((((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 0 i) (i + 1) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 i) (i + 63) ω - Recipes.Primary.heightRadius I)
        ((((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 0 i) (i + 63) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 63) ω) a b)
    (hlinks : ∀ J : ℤ, i + 1 ≤ J → J ≤ i + 62 → ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ
      I (transitionKey I o 0 i) J (Closure.Improvement.transitionRow I 0 i J) ω = some κ) :
    (Closure.Output.incomingArrival hPF hp hMoment hμ I o i ω).isSome := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have hss : (I.plan.g.s : ℝ) ^ 2 ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hε : Recipes.Primary.cutRadius I = 8 * ((I.plan.g.s : ℝ) / 1000) := rfl
  have hδ : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  obtain ⟨a₁, b₁, a, b, J, path, hc, hJ, hps, hpf, hL₁, hU⟩ :=
    tChain_some hPF hp hMoment hμ I o 0 i i (Closure.Improvement.transitionRow I 0 i) ω
      (fun J => Closure.Improvement.transitionRow I 0 i J -
        wallHeight I (transitionKey I o 0 i) J ω - (I.plan.g.s : ℝ) / 25)
      (fun J => Closure.Improvement.transitionRow I 0 i J -
        wallHeight I (transitionKey I o 0 i) (J + 1) ω + (I.plan.g.s : ℝ) / 25)
      (fun J => by have := transitionRow_step I 0 i J; linarith)
      (fun J h1 h2 => tLink_data hPF hp hMoment hμ I o 0 i J ω (hlinks J h1 h2)) 61 le_rfl
  subst hJ
  rw [show i + 1 + ((61 : ℕ) : ℤ) + 1 = i + 63 by push_cast; ring] at hpf hU
  rw [show i + 1 + ((61 : ℕ) : ℤ) = i + 62 by push_cast; ring] at hU
  -- the two meetings
  have hFw := meetPair_spec _ _ _ _ _ _ hF
  have hEw := meetPair_spec _ _ _ _ _ _ hE
  have F1 : ((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I ≤ (baselineRoad I o ω).1.2
      ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 : ℝ) := hFw.1
  have F4 : (transitionWall I o 0 i (i + 1) ω).1.2
      ((transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 : ℝ) ≤
      (((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
        wallHeight I (transitionKey I o 0 i) (i + 1) ω + Recipes.Primary.heightRadius I :=
    hFw.2.2.2.1
  have F5 : (baselineRoad I o ω).1.1 (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 =
      (transitionWall I o 0 i (i + 1) ω).1.1
        (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 := hFw.2.2.2.2
  have E2 : (spareRoad I o ω).1.2 ((transitionMeeting I o 0 i (spareRoad I o ω)
      (10 * Recipes.Primary.slope I) (i + 63) ω).1 : ℝ) ≤
      ((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I := hEw.2.1
  have E3 : (((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
      wallHeight I (transitionKey I o 0 i) (i + 63) ω - Recipes.Primary.heightRadius I ≤
      (transitionWall I o 0 i (i + 63) ω).1.2 ((transitionMeeting I o 0 i (spareRoad I o ω)
        (10 * Recipes.Primary.slope I) (i + 63) ω).2 : ℝ) := hEw.2.2.1
  have E5 : (spareRoad I o ω).1.1 (transitionMeeting I o 0 i (spareRoad I o ω)
      (10 * Recipes.Primary.slope I) (i + 63) ω).1 =
      (transitionWall I o 0 i (i + 63) ω).1.1 (transitionMeeting I o 0 i (spareRoad I o ω)
        (10 * Recipes.Primary.slope I) (i + 63) ω).2 := hEw.2.2.2.2
  -- the rows at the two ends
  have hrow : ∀ J, Closure.Improvement.transitionRow I 0 i J =
      incomingRow (Recipes.Primary.slope I) i J - (i : ℝ) * Recipes.Primary.slope I := by
    intro J
    unfold Closure.Improvement.transitionRow Closure.Improvement.transitionRowAbs
    rw [ite_eq_left rfl]
  obtain ⟨hc1, hc2, -, -⟩ := transition_endpoint_clearances (Recipes.Primary.slope I) i
  rw [hrow] at hL₁ hU
  push_cast at F1 F4 E2 E3 hc1 hc2
  rw [hε] at F1 E2
  rw [hsl, hδ] at F4 E3
  rw [hsl] at hc1 hc2 hL₁ hU
  -- the arms are forward
  have hb := totalCut_clock I o ω hcut i
  rw [hε] at hb
  have h₀ : Closure.Output.totalCut I o i ω ≤
      (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).1 :=
    occurrence_le_of_clock_le (baselineRoad I o ω) (by linarith [hb.2])
  have h₁ : (transitionMeeting I o 0 i (baselineRoad I o ω) 0 (i + 1) ω).2 ≤ a₁ :=
    occurrence_le_of_clock_le (transitionWall I o 0 i (i + 1) ω) (by nlinarith)
  have h₂ : b ≤ (transitionMeeting I o 0 i (spareRoad I o ω)
      (10 * Recipes.Primary.slope I) (i + 63) ω).2 :=
    occurrence_le_of_clock_le (transitionWall I o 0 i (i + 63) ω)
      (by simp only [hsl] at *; nlinarith)
  obtain ⟨u, hu, hus, huf⟩ := chainSI_three
    ⟨_, _, forwardPortion (baselineRoad I o ω) _ _ h₀⟩
    ⟨_, _, forwardPortion (transitionWall I o 0 i (i + 1) ω) _ _ h₁⟩ path
    ⟨_, _, forwardPortion (transitionWall I o 0 i (i + 63) ω) _ _ h₂⟩ F5 hps.symm hpf
  have hroute : Closure.Output.incomingRoute hPF hp hMoment hμ I o i ω =
      some ((transitionMeeting I o 0 i (spareRoad I o ω)
        (10 * Recipes.Primary.slope I) (i + 63) ω).1, u) := by
    unfold Closure.Output.incomingRoute
    simp only [hc, Option.bind_some, forwardSI_eq (baselineRoad I o ω) _ _ h₀,
      forwardSI_eq (transitionWall I o 0 i (i + 1) ω) _ _ h₁,
      forwardSI_eq (transitionWall I o 0 i (i + 63) ω) _ _ h₂, hu, Option.map_some]
  rw [PilotOutput.incomingArrival_isSome_iff]
  refine ⟨_, hroute, ?_⟩
  refine ⟨?_, huf.trans E5.symm, ?_⟩
  · rw [hus, primaryVertex_val I o ω hR hcut i]
  · apply le_cutParameter_of_clock_lt
    have h64 : (((i + (Deterministic.Slots.transitionLength : ℤ) : ℤ)) : ℝ) = (i : ℝ) + 64 := by
      simp [Deterministic.Slots.transitionLength]
    rw [h64]
    linarith

/-- **The outgoing departure of slot `j` exists**, on the tracking event, the two meeting
windows and the selection of the 62 links. -/
theorem outgoing_isSome (I : Run P p S) (o : Fin 2) (ω : I.Ω) (j : ℤ)
    (hR : ∀ u : ℝ, ‖(Recipes.Primary.geometry I o).frame ((1 / (I.n : ℝ)) •
        walkPoint (baselineRoad I o ω) u - (baselineRoad I o ω).1.2 u •
          Roads.directionA (Recipes.Primary.geometry I o))‖ ≤ Recipes.Primary.slope I / 1000)
    (hcut : ∀ i, CutHit I o i ω)
    (hF : ∃ a b, P1.windowMeeting (((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I)
        (spareRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 1) ω) a b)
    (hE : ∃ a b, P1.windowMeeting (((j - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
        (((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I)
        ((((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
          wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω + Recipes.Primary.heightRadius I)
        (baselineRoad I o ω, Links.wall I (transitionKey I o 1 j) (j - 63 + 63) ω) a b)
    (hlinks : ∀ J : ℤ, j - 63 + 1 ≤ J → J ≤ j - 63 + 62 → ∃ κ, Closure.Output.selectedCode hPF hp
      hMoment hμ I (transitionKey I o 1 j) J (Closure.Improvement.transitionRow I 1 j J) ω =
        some κ) :
    (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j ω).isSome := by
  have hs := slope_pos I
  have hs1 := slope_lt I
  have hss : (I.plan.g.s : ℝ) ^ 2 ≤ (I.plan.g.s : ℝ) / 4 := by nlinarith
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hε : Recipes.Primary.cutRadius I = 8 * ((I.plan.g.s : ℝ) / 1000) := rfl
  have hδ : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  obtain ⟨a₁, b₁, a, b, J, path, hc, hJ, hps, hpf, hL₁, hU⟩ :=
    tChain_some hPF hp hMoment hμ I o 1 j (j - 63) (Closure.Improvement.transitionRow I 1 j) ω
      (fun J => Closure.Improvement.transitionRow I 1 j J -
        wallHeight I (transitionKey I o 1 j) J ω - (I.plan.g.s : ℝ) / 25)
      (fun J => Closure.Improvement.transitionRow I 1 j J -
        wallHeight I (transitionKey I o 1 j) (J + 1) ω + (I.plan.g.s : ℝ) / 25)
      (fun J => by have := transitionRow_step I 1 j J; linarith)
      (fun J h1 h2 => tLink_data hPF hp hMoment hμ I o 1 j J ω (hlinks J h1 h2)) 61 le_rfl
  subst hJ
  rw [show j - 63 + 1 + ((61 : ℕ) : ℤ) + 1 = j - 63 + 63 by push_cast; ring] at hpf hU
  rw [show j - 63 + 1 + ((61 : ℕ) : ℤ) = j - 63 + 62 by push_cast; ring] at hU
  have hFw := meetPair_spec _ _ _ _ _ _ hF
  have hEw := meetPair_spec _ _ _ _ _ _ hE
  have F1 : ((j - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I ≤ (spareRoad I o ω).1.2
      ((transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j - 63 + 1) ω).1 : ℝ) := hFw.1
  have F4 : (transitionWall I o 1 j (j - 63 + 1) ω).1.2
      ((transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
        (j - 63 + 1) ω).2 : ℝ) ≤
      (((j - 63 + 1 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o 1 j) (j - 63 + 1) ω + Recipes.Primary.heightRadius I :=
    hFw.2.2.2.1
  have F5 : (spareRoad I o ω).1.1 (transitionMeeting I o 1 j (spareRoad I o ω)
      (10 * Recipes.Primary.slope I) (j - 63 + 1) ω).1 =
      (transitionWall I o 1 j (j - 63 + 1) ω).1.1 (transitionMeeting I o 1 j (spareRoad I o ω)
        (10 * Recipes.Primary.slope I) (j - 63 + 1) ω).2 := hFw.2.2.2.2
  have E2 : (baselineRoad I o ω).1.2 ((transitionMeeting I o 1 j (baselineRoad I o ω) 0
      (j - 63 + 63) ω).1 : ℝ) ≤ ((j - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I := hEw.2.1
  have E3 : (((j - 63 + 63 - j : ℤ) : ℝ) * Recipes.Primary.slope I + 0) -
      wallHeight I (transitionKey I o 1 j) (j - 63 + 63) ω - Recipes.Primary.heightRadius I ≤
      (transitionWall I o 1 j (j - 63 + 63) ω).1.2 ((transitionMeeting I o 1 j
        (baselineRoad I o ω) 0 (j - 63 + 63) ω).2 : ℝ) := hEw.2.2.1
  have E5 : (baselineRoad I o ω).1.1 (transitionMeeting I o 1 j (baselineRoad I o ω) 0
      (j - 63 + 63) ω).1 = (transitionWall I o 1 j (j - 63 + 63) ω).1.1
        (transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω).2 := hEw.2.2.2.2
  have hrow : ∀ J, Closure.Improvement.transitionRow I 1 j J =
      outgoingRow (Recipes.Primary.slope I) (j - 63) J - (j : ℝ) * Recipes.Primary.slope I := by
    intro J
    unfold Closure.Improvement.transitionRow Closure.Improvement.transitionRowAbs
    rw [ite_eq_right (by decide)]
  obtain ⟨-, -, hc3, hc4⟩ := transition_endpoint_clearances (Recipes.Primary.slope I) (j - 63)
  rw [hrow] at hL₁ hU
  push_cast at F1 F4 E2 E3 hc3 hc4
  have hb := totalCut_clock I o ω hcut (j + 1)
  push_cast at hb
  have h₁ : (transitionMeeting I o 1 j (spareRoad I o ω) (10 * Recipes.Primary.slope I)
      (j - 63 + 1) ω).2 ≤ a₁ :=
    occurrence_le_of_clock_le (transitionWall I o 1 j (j - 63 + 1) ω)
      (by simp only [hsl, hε, hδ] at *; nlinarith)
  have h₂ : b ≤ (transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω).2 :=
    occurrence_le_of_clock_le (transitionWall I o 1 j (j - 63 + 63) ω)
      (by simp only [hsl, hε, hδ] at *; nlinarith)
  have h₃ : (transitionMeeting I o 1 j (baselineRoad I o ω) 0 (j - 63 + 63) ω).1 ≤
      Closure.Output.totalCut I o (j + 1) ω :=
    occurrence_le_of_clock_le (baselineRoad I o ω)
      (by simp only [hsl, hε, hδ] at *; linarith [hb.1])
  obtain ⟨u, hu, hus, huf⟩ := chainSI_three
    ⟨_, _, forwardPortion (transitionWall I o 1 j (j - 63 + 1) ω) _ _ h₁⟩ path
    ⟨_, _, forwardPortion (transitionWall I o 1 j (j - 63 + 63) ω) _ _ h₂⟩
    ⟨_, _, forwardPortion (baselineRoad I o ω) _ _ h₃⟩ hps.symm hpf E5.symm
  have hroute : Closure.Output.outgoingRoute hPF hp hMoment hμ I o j ω =
      some ((transitionMeeting I o 1 j (spareRoad I o ω)
        (10 * Recipes.Primary.slope I) (j - 63 + 1) ω).1, u) := by
    unfold Closure.Output.outgoingRoute
    simp only [hc, Option.bind_some, forwardSI_eq (transitionWall I o 1 j (j - 63 + 1) ω) _ _ h₁,
      forwardSI_eq (transitionWall I o 1 j (j - 63 + 63) ω) _ _ h₂,
      forwardSI_eq (baselineRoad I o ω) _ _ h₃, hu, Option.map_some]
  rw [PilotOutput.outgoingDeparture_isSome_iff]
  refine ⟨_, hroute, ?_⟩
  refine ⟨hus.trans F5.symm, ?_, ?_⟩
  · rw [huf, primaryVertex_val I o ω hR hcut (j + 1)]
  · apply (P1.cutParameter_le_iff _ _ _).mpr
    have h64 : (((j + 1 - (Deterministic.Slots.transitionLength : ℤ) : ℤ)) : ℝ) = (j : ℝ) - 63 := by
      simp [Deterministic.Slots.transitionLength]
      ring
    rw [h64]
    simp only [hε] at F1
    linarith

/-- **Almost surely every incoming arrival and outgoing departure exists.** `hU1` is the statement
that the selected links exist (`UsedLink` spelled out). -/
theorem routes_ae
    (hU1 : ∀ (S : Schedule μ) (I : Run P p S), Closure.Improvement.Side I →
      ∀ᵐ ω ∂I.Q F, ∀ w j row,
        ((∃ o : Fin 2, ∃ i : ℤ, w = primaryKey o ∧ j = i ∧
            row = Recipes.Primary.primaryRow I i) ∨
          ∃ o side : Fin 2, ∃ i : ℤ, ∃ t : Fin 62, w = Closure.Improvement.transitionKey I o side i ∧
            j = Closure.Improvement.transitionStart side i + 1 + (t : ℕ) ∧
            row = Closure.Improvement.transitionRow I side i j) →
        ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I w j row ω = some κ ∧
          Closure.Output.vertexCost hPF hp hMoment hμ I w j row ω κ =
            (phasedInfimum hPF hp hMoment hμ I w j row ω).toReal)
    (I : Run P p S) (hI : Closure.Improvement.Side I) (o : Fin 2) :
    ∀ᵐ ω ∂I.Q F, ∀ k,
      (Closure.Output.incomingArrival hPF hp hMoment hμ I o k ω).isSome ∧
        (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o k ω).isSome := by
  filter_upwards [ae_baseline_tracking I hPF o, PilotPrimary.ae_cutHit I hPF hI o,
    PilotPrimary.ae_transitionHit I hPF hI o, hU1 S I hI] with ω hR hcut hT hL k
  have hsel : ∀ (side : Fin 2) (J : ℤ), Closure.Improvement.transitionStart side k + 1 ≤ J →
      J ≤ Closure.Improvement.transitionStart side k + 62 →
      ∃ κ, Closure.Output.selectedCode hPF hp hMoment hμ I (transitionKey I o side k) J
        (Closure.Improvement.transitionRow I side k J) ω = some κ := by
    intro side J h1 h2
    have ht : (J - (Closure.Improvement.transitionStart side k + 1)).toNat < 62 := by omega
    have h0 := Int.toNat_of_nonneg
      (show (0 : ℤ) ≤ J - (Closure.Improvement.transitionStart side k + 1) by omega)
    obtain ⟨κ, hκ, -⟩ := hL (transitionKey I o side k) J
      (Closure.Improvement.transitionRow I side k J)
      (Or.inr ⟨o, side, k, ⟨_, ht⟩, rfl, by dsimp only; omega, rfl⟩)
    exact ⟨κ, hκ⟩
  exact ⟨incoming_isSome hPF hp hMoment hμ I o ω k hR hcut (hT 0 k).1 (hT 0 k).2
      (fun J h1 h2 => hsel 0 J h1 h2),
    outgoing_isSome hPF hp hMoment hμ I o ω k hR hcut (hT 1 k).1 (hT 1 k).2
      (fun J h1 h2 => hsel 1 J h1 h2)⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
