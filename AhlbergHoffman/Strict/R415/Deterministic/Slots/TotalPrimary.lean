/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Meetings
public import AhlbergHoffman.Strict.Interfaces.SI

/-! # Total primary cuts and crossings on every input

When the local meeting window of wall `i` is
empty, the primary cut falls back to the first baseline vertex at or after the
nominal cut `i`. This is an actual baseline vertex, and the resulting cuts are
ordered on every input, so the total family of baseline pieces is defined without
testing the nonlocal tracking event. A crossing replaces the baseline piece only
when an optional selected route passes the local attachment tests; otherwise the
actual baseline is kept. The successful branch has the exact cost of the attached
crossing.
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-- The baseline occurrence of the cut near nominal parameter `t` on wall `W`: the
canonical meeting if the local window is nonempty, else `⌈cutParameter R t⌉`. -/
def primaryCutOccurrence (R W : ParametrizedWalk) (t s offset ε δ : ℝ) : ℤ :=
  if hn : ∃ a b, P1.windowMeeting (t - ε) (t + ε)
      (t * s - offset - δ) (t * s - offset + δ) (R, W) a b then
    (P1.canonicalWindowPair _ _ _ _ ⟨(R, W), hn⟩).1
  else ⌈cutParameter R t⌉

theorem primaryCutOccurrence_eq (R W : ParametrizedWalk) (t s offset ε δ : ℝ)
    (hn : ∃ a b, P1.windowMeeting (t - ε) (t + ε)
      (t * s - offset - δ) (t * s - offset + δ) (R, W) a b) :
    primaryCutOccurrence R W t s offset ε δ =
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W), hn⟩).1 := by
  exact dite_eq_left hn

theorem primaryCutOccurrence_clock_or_fallback (R W : ParametrizedWalk) (t s offset ε δ : ℝ) :
    (t - ε ≤ R.1.2 (primaryCutOccurrence R W t s offset ε δ) ∧
      R.1.2 (primaryCutOccurrence R W t s offset ε δ) ≤ t + ε) ∨
      primaryCutOccurrence R W t s offset ε δ = ⌈cutParameter R t⌉ := by
  unfold primaryCutOccurrence
  split_ifs with hn
  · left
    have hh := (P1.canonicalWindowPair_spec _ _ _ _ ⟨(R, W), hn⟩).1
    exact ⟨hh.1, hh.2.1⟩
  · exact Or.inr rfl

/-- Successive total cuts are ordered on every input, whichever branch each uses. -/
theorem primaryCutOccurrence_order (R W V : ParametrizedWalk) (t s o₀ o₁ ε δ : ℝ)
    (hε : 2 * ε < 1) :
    primaryCutOccurrence R W t s o₀ ε δ ≤ primaryCutOccurrence R V (t + 1) s o₁ ε δ := by
  rcases primaryCutOccurrence_clock_or_fallback R W t s o₀ ε δ with hL | hL <;>
    rcases primaryCutOccurrence_clock_or_fallback R V (t + 1) s o₁ ε δ with hR | hR
  · apply occurrence_le_of_clock_le R
    linarith only [hL.2, hR.1, hε]
  · rw [hR]
    have hh : (primaryCutOccurrence R W t s o₀ ε δ : ℝ) ≤ cutParameter R (t + 1) := by
      by_contra hn
      have hc := P1.clock_monotone R (le_of_not_ge hn)
      rw [P1.clock_cutParameter] at hc
      linarith only [hc, hL.2, hε]
    exact_mod_cast hh.trans (Int.le_ceil _)
  · rw [hL]
    apply Int.ceil_le.mpr
    by_contra hn
    have hc := P1.clock_monotone R (le_of_not_ge hn)
    rw [P1.clock_cutParameter] at hc
    linarith only [hc, hR.1, hε]
  · rw [hL, hR]
    exact Int.ceil_mono (P1.cutParameter_mono R (by linarith))

/-- On a nonempty window the total cut is the canonical common vertex with the wall. -/
theorem primaryCut_vertex_eq_wall (R W : ParametrizedWalk) (t s o ε δ : ℝ)
    (hn : ∃ a b, P1.windowMeeting (t - ε) (t + ε)
      (t * s - o - δ) (t * s - o + δ) (R, W) a b) :
    R.1.1 (primaryCutOccurrence R W t s o ε δ) =
      W.1.1 (P1.canonicalWindowPair _ _ _ _ ⟨(R, W), hn⟩).2 := by
  rw [primaryCutOccurrence_eq R W t s o ε δ hn]
  exact (P1.canonicalWindowPair_spec _ _ _ _ ⟨(R, W), hn⟩).1.2.2.2.2

def totalPrimaryVertex (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (offset : ℤ → ℝ) (i : ℤ) : ℤ × ℤ :=
  R.1.1 (primaryCutOccurrence R (W i) i s (offset i) ε δ)

/-- The total baseline piece of slot `i`; it is an actual forward baseline walk on
every input. -/
def totalPrimaryBaseline (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (offset : ℤ → ℝ) (hε : 2 * ε < 1) (i : ℤ) :
    grid.Walk (totalPrimaryVertex R W s ε δ offset i)
      (totalPrimaryVertex R W s ε δ offset (i + 1)) :=
  forwardPortion R (primaryCutOccurrence R (W i) i s (offset i) ε δ)
    (primaryCutOccurrence R (W (i + 1)) (i + 1 : ℤ) s (offset (i + 1)) ε δ)
    (by simpa only [Int.cast_add, Int.cast_one] using
      primaryCutOccurrence_order R (W i) (W (i + 1)) i s (offset i) (offset (i + 1)) ε δ hε)

/-- On the tracking event the total cut is the canonical cut of `PrimaryMeetings`. -/
theorem PrimaryMeetings.totalPrimaryVertex_eq {R : ParametrizedWalk} {W : ℤ → ParametrizedWalk}
    {s ε δ : ℝ} {offset : ℤ → ℝ} (D : PrimaryMeetings R W s ε δ offset) (i : ℤ) :
    primaryCutOccurrence R (W i) i s (offset i) ε δ = (D.pair i).1 ∧
      totalPrimaryVertex R W s ε δ offset i = D.vertex i := by
  have h := primaryCutOccurrence_eq R (W i) i s (offset i) ε δ (D.nonempty i)
  exact ⟨h, congrArg R.1.1 h⟩

/-- The total crossing rule: the attached route when an optional selected route
`((a, b), p)` passes the local attachment tests, otherwise the actual baseline. -/
def totalPrimaryCrossing (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (o : ℤ → ℝ) (hε : 2 * ε < 1) (i : ℤ)
    (q : Option ((ℤ × ℤ) × SIPath)) :
    grid.Walk (totalPrimaryVertex R W s ε δ o i) (totalPrimaryVertex R W s ε δ o (i + 1)) :=
  match q with
  | none => totalPrimaryBaseline R W s ε δ o hε i
  | some ((a, b), p) =>
    if h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
        (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r then
      if h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
          ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
          (R, W (i + 1)) l r then
        let l := (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2
        let r := (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2
        if ht : p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧ l ≤ a ∧ b ≤ r then
          (((forwardPortion (W i) l a ht.2.2.1).append (p.walk.copy ht.1 ht.2.1)).append
            (forwardPortion (W (i + 1)) b r ht.2.2.2)).copy
              (primaryCut_vertex_eq_wall R (W i) i s (o i) ε δ h₀).symm
              (primaryCut_vertex_eq_wall R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ h₁).symm
        else totalPrimaryBaseline R W s ε δ o hε i
      else totalPrimaryBaseline R W s ε δ o hε i
    else totalPrimaryBaseline R W s ε δ o hε i

/-- The successful branch has exactly the center-adjusted link cost plus the two
residual wall arms; no positivity, disjointness or moment assumption is used. -/
theorem totalPrimaryCrossing_cost (R : ParametrizedWalk) (W : ℤ → ParametrizedWalk)
    (s ε δ : ℝ) (o : ℤ → ℝ) (hε : 2 * ε < 1) (i a b : ℤ) (p : SIPath)
    (h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r)
    (h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
      (R, W (i + 1)) l r)
    (ht : p.start = (W i).1.1 a ∧ p.finish = (W (i + 1)).1.1 b ∧
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 ≤ a ∧
      b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2)
    (h : Plane →L[ℝ] ℝ) (ω : Config) (g k : ℤ → ℝ) (u v : ℝ) :
    let l := (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2
    let r := (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2
    correctedPathCost h ω (totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)))
        (P2.interpolatedGauge h ω (W i) g l) (P2.interpolatedGauge h ω (W (i + 1)) k r) =
      vertexCenterCost h ω (W i) (W (i + 1)) g k u v a b (p.walk.copy ht.1 ht.2.1) +
        correctedOccurrenceCost h ω (W i) g l u +
        correctedOccurrenceCost h ω (W (i + 1)) k v r := by
  dsimp only
  let l := (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2
  let r := (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2
  let path := ((forwardPortion (W i) l a ht.2.2.1).append (p.walk.copy ht.1 ht.2.1)).append
    (forwardPortion (W (i + 1)) b r ht.2.2.2)
  have hp : totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)) =
      path.copy (primaryCut_vertex_eq_wall R (W i) i s (o i) ε δ h₀).symm
        (primaryCut_vertex_eq_wall R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ h₁).symm := by
    unfold totalPrimaryCrossing
    exact (dite_eq_left h₀).trans ((dite_eq_left h₁).trans (dite_eq_left ht))
  have he : correctedPathCost h ω
      (totalPrimaryCrossing R W s ε δ o hε i (some ((a, b), p)))
      (P2.interpolatedGauge h ω (W i) g l) (P2.interpolatedGauge h ω (W (i + 1)) k r) =
      correctedPathCost h ω path (P2.interpolatedGauge h ω (W i) g l)
        (P2.interpolatedGauge h ω (W (i + 1)) k r) := by
    rw [hp]
    simp only [correctedPathCost, Glue.walkCost_copy, totalPrimaryVertex,
      primaryCut_vertex_eq_wall R (W i) i s (o i) ε δ h₀,
      primaryCut_vertex_eq_wall R (W (i + 1)) (i + 1 : ℤ) s (o (i + 1)) ε δ h₁, path, l, r]
  rw [he]
  dsimp only [path]
  rw [correctedPathCost_append h ω _ _ _ (P2.interpolatedGauge h ω (W (i + 1)) k b),
    correctedPathCost_append h ω _ _ _ (P2.interpolatedGauge h ω (W i) g a),
    correctedPathCost_forwardPortion, correctedPathCost_forwardPortion]
  simp only [vertexCenterCost, correctedOccurrenceCost, P2.rawOccurrenceCost]
  ring

end AhlbergHoffman.Strict.R415.Deterministic.Slots
