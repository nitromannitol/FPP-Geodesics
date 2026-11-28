/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LinkColumn
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.CostBoxes
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Localized
import Mathlib.Tactic

/-! # The localized fields are the current ones where the read edges lie in their boxes

A signed road-interval cost reads the environment only on the edges of its interval
(`rawOccurrenceCost_congr_on`); an interpolated gauge only on its marked period and the part of it
before the evaluation point (`interpolatedGauge_congr_on`). The local meetings are the canonical
ones whenever a window meeting exists (`localMeetPair_eq`). With these, every localized field
equals the current one as soon as the read windows of `costPieceEdges` lie in their boxes and the
canonical cuts and transition meetings exist.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates (comparisonFrame direction)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Interval reads -/

theorem occurrenceOverlap_eq_zero_of {u v : ℝ} {k : ℤ} (h : ¬ (u < (k : ℝ) + 1 ∧ (k : ℝ) < v)) :
    Roads.occurrenceOverlap u v k = 0 := by
  unfold Roads.occurrenceOverlap
  apply max_eq_left
  rcases not_and_or.mp h with h1 | h1
  · have h1 := not_lt.mp h1
    have := min_le_right v ((k : ℝ) + 1)
    have := le_max_left u (k : ℝ)
    linarith
  · have h1 := not_lt.mp h1
    have := min_le_left v ((k : ℝ) + 1)
    have := le_max_right u (k : ℝ)
    linarith

theorem fractionalOccurrenceCost_congr {env₁ env₂ : Config} {R : ParametrizedWalk} {u v : ℝ}
    (hagree : ∀ k : ℤ, u < (k : ℝ) + 1 → (k : ℝ) < v →
      env₁ (walkEdge R k) = env₂ (walkEdge R k)) :
    Roads.fractionalOccurrenceCost env₁ R u v = Roads.fractionalOccurrenceCost env₂ R u v := by
  unfold Roads.fractionalOccurrenceCost
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : u < (k : ℝ) + 1 ∧ (k : ℝ) < v
  · change _ * ((env₁ (walkEdge R k) : ℝ)) = _ * ((env₂ (walkEdge R k) : ℝ))
    rw [hagree k hk.1 hk.2]
  · rw [occurrenceOverlap_eq_zero_of hk, zero_mul, zero_mul]

/-- A signed interval cost reads the environment only on the edges of a window containing its
two endpoints. -/
theorem rawOccurrenceCost_congr_on (h : Plane →L[ℝ] ℝ) {env₁ env₂ : Config} {R : ParametrizedWalk}
    {lo hi u v : ℝ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hagree : ∀ e ∈ Closure.intervalEdges R lo hi, env₁ e = env₂ e) :
    P2.rawOccurrenceCost h env₁ R u v = P2.rawOccurrenceCost h env₂ R u v := by
  have hlh : lo ≤ hi := hu.1.trans hu.2
  have key : ∀ {x y : ℝ}, x ∈ Icc lo hi → y ∈ Icc lo hi → x ≤ y →
      P2.rawOccurrenceCost h env₁ R x y = P2.rawOccurrenceCost h env₂ R x y := by
    intro x y hx hy hxy
    rw [P2.rawOccurrenceCost_eq h env₁ R hxy, P2.rawOccurrenceCost_eq h env₂ R hxy]
    congr 1
    refine fractionalOccurrenceCost_congr fun k h1 h2 => hagree _ ⟨k, ?_, ?_, rfl⟩
    · rw [min_eq_left hlh]; linarith [hx.1]
    · rw [max_eq_right hlh]; linarith [hy.2]
  rcases le_total u v with huv | hvu
  · exact key hu hv huv
  · have e : ∀ env : Config,
        P2.rawOccurrenceCost h env R u v = -P2.rawOccurrenceCost h env R v u := by
      intro env
      simp only [P2.rawOccurrenceCost]
      ring
    rw [e, e, key hv hu hvu]

theorem mem_window_of_clock {R : ParametrizedWalk} {a b u : ℝ} (ha : a ≤ R.1.2 u)
    (hb : R.1.2 u < b) : u ∈ Icc (cutParameter R a) (cutParameter R b) :=
  ⟨(P1.cutParameter_le_iff R a u).mpr ha, ((P1.lt_cutParameter_iff R b u).mpr hb).le⟩

theorem cutParameter_mem_window (R : ParametrizedWalk) {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    cutParameter R t ∈ Icc (cutParameter R a) (cutParameter R b) :=
  ⟨P1.cutParameter_mono R ha, P1.cutParameter_mono R hb⟩

/-- An interpolated gauge reads the environment only on its marked period, which lies in any
window extending one unit beyond the clock of the evaluation point. -/
theorem interpolatedGauge_congr_on (h : Plane →L[ℝ] ℝ) {env₁ env₂ : Config}
    {R : ParametrizedWalk} (g : ℤ → ℝ) {a b u : ℝ} (ha : a + 1 ≤ R.1.2 u) (hb : R.1.2 u + 1 ≤ b)
    (hagree : ∀ e ∈ Closure.windowEdges R a b, env₁ e = env₂ e) :
    P2.interpolatedGauge h env₁ R g u = P2.interpolatedGauge h env₂ R g u := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊R.1.2 u⌋ := ⟨_, rfl⟩
  have hk0 : (k : ℝ) ≤ R.1.2 u := hk ▸ Int.floor_le _
  have hk1 : R.1.2 u < (k : ℝ) + 1 := hk ▸ Int.lt_floor_add_one _
  have hmk : cutParameter R k ∈ Icc (cutParameter R a) (cutParameter R b) :=
    cutParameter_mem_window R (by linarith) (by linarith)
  have hmk1 : cutParameter R ((k : ℝ) + 1) ∈ Icc (cutParameter R a) (cutParameter R b) :=
    cutParameter_mem_window R (by linarith) (by linarith)
  have hmu : u ∈ Icc (cutParameter R a) (cutParameter R b) :=
    mem_window_of_clock (by linarith) (by linarith)
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod]
  rw [← hk, rawOccurrenceCost_congr_on h hmk hmu hagree,
    rawOccurrenceCost_congr_on h hmk hmk1 hagree]

/-- The corrected occurrence cost between two points one unit inside a window. -/
theorem correctedOccurrenceCost_congr_on (h : Plane →L[ℝ] ℝ) {env₁ env₂ : Config}
    {R : ParametrizedWalk} (g : ℤ → ℝ) {a b u v : ℝ} (hu₁ : a + 1 ≤ R.1.2 u)
    (hu₂ : R.1.2 u + 1 ≤ b) (hv₁ : a + 1 ≤ R.1.2 v) (hv₂ : R.1.2 v + 1 ≤ b)
    (hagree : ∀ e ∈ Closure.windowEdges R a b, env₁ e = env₂ e) :
    Deterministic.Slots.correctedOccurrenceCost h env₁ R g u v =
      Deterministic.Slots.correctedOccurrenceCost h env₂ R g u v := by
  simp only [Deterministic.Slots.correctedOccurrenceCost]
  rw [rawOccurrenceCost_congr_on h (mem_window_of_clock (by linarith) (by linarith))
      (mem_window_of_clock (by linarith) (by linarith)) hagree,
    interpolatedGauge_congr_on h g hu₁ hu₂ hagree, interpolatedGauge_congr_on h g hv₁ hv₂ hagree]

/-- The masked environment is the environment on any set of edges inside its box. -/
theorem masked_agree (I : Run P p S) (w : WorldKey) {T A : Set Edge} (ω : I.Ω) (hA : A ⊆ T) :
    ∀ e ∈ A, maskedEnvironment I w T ω e = Gauges.environment I w ω e := fun _ he =>
  ite_eq_left (hA he)

/-! ### Meetings -/

theorem localMeetPair_eq {R W : ParametrizedWalk} {a b c d : ℝ}
    (h : ∃ i j, P1.windowMeeting a b c d (R, W) i j) :
    localMeetPair R W a b c d = Recipes.Primary.meetPair R W a b c d := by
  simp only [localMeetPair, Recipes.Primary.meetPair, dite_eq_left h]

theorem meetPair_window {R W : ParametrizedWalk} {a b c d : ℝ}
    (h : ∃ i j, P1.windowMeeting a b c d (R, W) i j) :
    P1.windowMeeting a b c d (R, W) (Recipes.Primary.meetPair R W a b c d).1
      (Recipes.Primary.meetPair R W a b c d).2 := by
  simp only [Recipes.Primary.meetPair, dite_eq_left h]
  exact (P1.canonicalWindowPair_spec a b c d ⟨(R, W), h⟩).1

/-- With a window meeting, the local wall meeting is the canonical one, and its clocks lie in
their windows. -/
theorem wallMeeting_spec (I : Run P p S) (w : WorldKey) (R : ParametrizedWalk) (t₀ h₀ : ℝ)
    (j : ℤ) (ω : I.Ω)
    (hhit : ∃ a b, P1.windowMeeting (t₀ - Recipes.Primary.cutRadius I)
      (t₀ + Recipes.Primary.cutRadius I)
      (h₀ - wallHeight I w j ω - Recipes.Primary.heightRadius I)
      (h₀ - wallHeight I w j ω + Recipes.Primary.heightRadius I) (R, Links.wall I w j ω) a b) :
    localWallMeeting I w R t₀ h₀ j ω = wallMeeting I w R t₀ h₀ j ω ∧
      t₀ - Recipes.Primary.cutRadius I ≤ R.1.2 (wallMeeting I w R t₀ h₀ j ω).1 ∧
      R.1.2 (wallMeeting I w R t₀ h₀ j ω).1 ≤ t₀ + Recipes.Primary.cutRadius I ∧
      h₀ - wallHeight I w j ω - Recipes.Primary.heightRadius I ≤
        (Links.wall I w j ω).1.2 (wallMeeting I w R t₀ h₀ j ω).2 ∧
      (Links.wall I w j ω).1.2 (wallMeeting I w R t₀ h₀ j ω).2 ≤
        h₀ - wallHeight I w j ω + Recipes.Primary.heightRadius I := by
  obtain ⟨h1, h2, h3, h4, -⟩ := meetPair_window hhit
  exact ⟨localMeetPair_eq hhit, h1, h2, h3, h4⟩

theorem cutPair_spec (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) (hcut : CutHit I o i ω) :
    localCutPair I o i ω = cutPair I o i ω ∧
      (i : ℝ) - Recipes.Primary.cutRadius I ≤ (baselineRoad I o ω).1.2 (cutPair I o i ω).1 ∧
      (baselineRoad I o ω).1.2 (cutPair I o i ω).1 ≤ (i : ℝ) + Recipes.Primary.cutRadius I ∧
      (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω -
          Recipes.Primary.heightRadius I ≤
        (Links.wall I (primaryKey o) i ω).1.2 (cutPair I o i ω).2 ∧
      (Links.wall I (primaryKey o) i ω).1.2 (cutPair I o i ω).2 ≤
        (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω +
          Recipes.Primary.heightRadius I :=
  wallMeeting_spec I (primaryKey o) (baselineRoad I o ω) i (i * Recipes.Primary.slope I) i ω hcut

theorem transitionMeeting_spec (I : Run P p S) (o side : Fin 2) (i : ℤ) (R : ParametrizedWalk)
    (lift : ℝ) (j : ℤ) (ω : I.Ω)
    (hhit : ∃ a b, P1.windowMeeting ((j : ℝ) - Recipes.Primary.cutRadius I)
      ((j : ℝ) + Recipes.Primary.cutRadius I)
      (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
        wallHeight I (transitionKey I o side i) j ω - Recipes.Primary.heightRadius I)
      (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
        wallHeight I (transitionKey I o side i) j ω + Recipes.Primary.heightRadius I)
      (R, Links.wall I (transitionKey I o side i) j ω) a b) :
    localTransitionMeeting I o side i R lift j ω = transitionMeeting I o side i R lift j ω ∧
      (j : ℝ) - Recipes.Primary.cutRadius I ≤ R.1.2 (transitionMeeting I o side i R lift j ω).1 ∧
      R.1.2 (transitionMeeting I o side i R lift j ω).1 ≤ (j : ℝ) + Recipes.Primary.cutRadius I ∧
      ((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
          wallHeight I (transitionKey I o side i) j ω - Recipes.Primary.heightRadius I ≤
        (Links.wall I (transitionKey I o side i) j ω).1.2
          (transitionMeeting I o side i R lift j ω).2 ∧
      (Links.wall I (transitionKey I o side i) j ω).1.2
          (transitionMeeting I o side i R lift j ω).2 ≤
        ((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
          wallHeight I (transitionKey I o side i) j ω + Recipes.Primary.heightRadius I :=
  wallMeeting_spec I (transitionKey I o side i) R j _ j ω hhit

/-! ### Constants -/

theorem slope_pos (I : Run P p S) : 0 < Recipes.Primary.slope I := s_pos' I

theorem slope_lt (I : Run P p S) : Recipes.Primary.slope I < 1 / 4 := s_lt_quarter' I

theorem cutRadius_bounds (I : Run P p S) :
    0 ≤ Recipes.Primary.cutRadius I ∧ Recipes.Primary.cutRadius I ≤ 1 / 100 := by
  have h0 := slope_pos I
  have h1 := slope_lt I
  simp only [Recipes.Primary.cutRadius]
  constructor <;> linarith

theorem center_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Links.center I w j row ω = cutParameter (Links.wall I w j ω) (row - wallHeight I w j ω) :=
  rfl

theorem center_mem_window (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) {a b : ℝ}
    (ha : a ≤ row - wallHeight I w j ω) (hb : row - wallHeight I w j ω ≤ b) :
    Links.center I w j row ω ∈
      Icc (cutParameter (Links.wall I w j ω) a) (cutParameter (Links.wall I w j ω) b) := by
  rw [center_eq]
  exact cutParameter_mem_window _ ha hb

/-- The rows of a transition chain stay within `80 s` of the world start. -/
theorem abs_transitionRow_le (I : Run P p S) (side : Fin 2) (i j : ℤ) (h1 : -62 ≤ j - i)
    (h2 : j - i ≤ 62) : |transitionRow I side i j| ≤ 80 * (I.plan.g.s : ℝ) := by
  have hs0 := s_pos' I
  have hjr' : (-62 : ℝ) ≤ (j : ℝ) - i ∧ (j : ℝ) - i ≤ 62 :=
    ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  simp only [transitionRow, transitionRowAbs, Recipes.Primary.slope,
    Deterministic.Slots.incomingRow, Deterministic.Slots.outgoingRow]
  have p1 := mul_nonneg hs0.le (sub_nonneg.mpr hjr'.2)
  have p2 := mul_nonneg hs0.le (show (0 : ℝ) ≤ (j : ℝ) - i + 62 by linarith [hjr'.1])
  rw [abs_le]
  split_ifs with h0
  · constructor <;> nlinarith [hjr'.1, hjr'.2, p1, p2]
  · push_cast
    constructor <;> nlinarith [hjr'.1, hjr'.2, p1, p2]

/-! ### Transition windows -/

theorem transition_wall_agree (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω)
    (htr : Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i) (j : ℤ)
    (hj0 : transitionStart side i + 1 ≤ j) (hj1 : j ≤ transitionStart side i + 63) :
    ∀ e ∈ Closure.windowEdges (Links.wall I (transitionKey I o side i) j ω)
      (-80 * (I.plan.g.s : ℝ) - 2 - wallHeight I (transitionKey I o side i) j ω)
      (80 * (I.plan.g.s : ℝ) + 2 - wallHeight I (transitionKey I o side i) j ω),
      transitionEnv I o side i ω e = transitionEnvironment I o side i ω e := by
  intro e he
  refine masked_agree I (transitionKey I o side i) ω htr e (Or.inl (Or.inr (Set.mem_iUnion.mpr
    ⟨⟨(j - transitionStart side i - 1).toNat, by omega⟩, ?_⟩)))
  have hj : transitionStart side i + 1 + (((j - transitionStart side i - 1).toNat : ℕ) : ℤ) = j := by
    omega
  dsimp only
  rw [hj]
  exact he

theorem transition_baseline_agree (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω)
    (htr : Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i) :
    ∀ e ∈ Closure.windowEdges (baselineRoad I o ω) ((i : ℝ) - 66) ((i : ℝ) + 66),
      transitionEnv I o side i ω e = transitionEnvironment I o side i ω e := fun e he =>
  masked_agree I (transitionKey I o side i) ω htr e (Or.inl (Or.inl (Or.inl he)))

theorem transition_spare_agree (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω)
    (htr : Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i) :
    ∀ e ∈ Closure.windowEdges (spareRoad I o ω) ((i : ℝ) - 66) ((i : ℝ) + 66),
      transitionEnv I o side i ω e = transitionEnvironment I o side i ω e := fun e he =>
  masked_agree I (transitionKey I o side i) ω htr e (Or.inl (Or.inl (Or.inr he)))

/-! ### The two spare completions -/

/-- The spare comparison completion retains the same band as the spare road's own completion. -/
theorem retainedRegion_spareComparisonKey (I : Run P p S) (o : Fin 2) :
    Gauges.retainedRegion I (spareComparisonKey o) = Gauges.retainedRegion I (spareKey o) := by
  have hfst : (spareComparisonKey o).1 = WorldKind.spare := rfl
  have h1 : (spareComparisonKey o).1 ≠ WorldKind.primary := by rw [hfst]; decide
  have h2 : (spareComparisonKey o).1 = WorldKind.spare ∨
      (spareComparisonKey o).1 = WorldKind.spareBaseline := Or.inl hfst
  rw [PilotReplacement.retainedRegion_spareKey]
  simp only [Gauges.retainedRegion, h1, h2, ite_false, ite_true]
  ext x
  simp only [Set.mem_ofPred_eq, spareComparisonKey, PilotReplacement.meshPoint_zero_key]

theorem retained_spareComparisonKey (I : Run P p S) (o : Fin 2) :
    Gauges.retained I (spareComparisonKey o) = Gauges.retained I (spareKey o) := by
  simp only [Gauges.retained, retainedRegion_spareComparisonKey]

/-- On a retained edge the two spare environments read the same actual weight. -/
theorem environment_spareComparison_eq (I : Run P p S) (o : Fin 2) (ω : I.Ω) {e : Edge}
    (he : e ∈ Gauges.retained I (spareKey o)) :
    Gauges.environment I (spareComparisonKey o) ω e = Gauges.environment I (spareKey o) ω e := by
  have he' : e ∈ Gauges.retained I (spareComparisonKey o) := by
    rw [retained_spareComparisonKey]
    exact he
  change ω (.inl (if e ∈ Gauges.retained I (spareComparisonKey o) then none else
      some (spareComparisonKey o), e)) =
    ω (.inl (if e ∈ Gauges.retained I (spareKey o) then none else some (spareKey o), e))
  rw [ite_eq_left he', ite_eq_left he]

/-- On the tracking event every vertex of the spare road is within `2 s / 1000` of height `10 s`. -/
theorem spare_vertex_height (I : Run P p S) (hI : Side I) (o : Fin 2) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (z : ℤ) :
    |PilotReplacement.transCoord I o (toPlane ((spareRoad I o ω).1.1 z)) -
      10 * (I.plan.g.s : ℝ)| ≤ 2 * ((I.plan.g.s : ℝ) / 1000) := by
  set R := spareRoad I o ω
  set D := toPlane (Gauges.displacement I (spareCopy I o) ω)
  have hori : Gauges.orientation (spareKey o) = o := Gauges.orientation_worldKey _ o 0
  have ht : ∀ u : ℝ, ‖I.plan.g.frame ((1 / (I.n : ℝ)) • (walkPoint R u - D) -
      R.1.2 u • direction I (Gauges.orientation (spareKey o)))‖ ≤ (I.plan.g.s : ℝ) / 1000 := by
    intro u
    have h := htrack (spareKey o) (spareCopy I o) u
    rw [copyDirection_eq_direction I _ o (PilotReplacement.copyOrientation_spareCopy I o)] at h
    rw [hori]
    exact h
  have hDdef : D = toPlane (Gauges.copyOrigin I (spareCopy I o)) := by
    simp only [D, PilotReplacement.displacement_spareCopy]
  have hmesh (x : Plane) : mesh I (spareKey o) x = comparisonFrame I o ((1 / (I.n : ℝ)) • x) := by
    simp only [mesh, spareKey, Gauges.orientation_worldKey, Gauges.origin_worldKey, toPlane_zero,
      sub_zero]
  have hD1 : mesh I (spareKey o) D 1 = 10 * (I.plan.g.s : ℝ) := by
    rw [hmesh, hDdef]
    exact transCoord_spareOrigin I hI o
  obtain ⟨-, m1⟩ := improved_vertex_mesh I (spareKey o) R D ht z
  rw [hD1, hmesh] at m1
  exact m1

/-- On the tracking event every edge of the spare road is retained by the spare completions. -/
theorem spareRoad_edge_retained (I : Run P p S) (hI : Side I) (o : Fin 2) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω) (k : ℤ) :
    walkEdge (spareRoad I o ω) k ∈ Gauges.retained I (spareKey o) := by
  have hs0 := s_pos' I
  have hv (z : ℤ) : toPlane ((spareRoad I o ω).1.1 z) ∈ Gauges.retainedRegion I (spareKey o) := by
    rw [PilotReplacement.retainedRegion_spareKey]
    have := spare_vertex_height I hI o ω htrack z
    show |PilotReplacement.transCoord I o _ - 10 * (I.plan.g.s : ℝ)| ≤
      4 * ((I.plan.g.s : ℝ) / 1000)
    linarith
  intro x y hxy
  change s((spareRoad I o ω).1.1 k, (spareRoad I o ω).1.1 (k + 1)) = s(x, y) at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact ⟨hv k, hv (k + 1)⟩
  · rw [← h1, ← h2]
    exact ⟨hv (k + 1), hv k⟩

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Links -/

/-- **The localized crossing cost is the current one** when the link's read edges lie in its
box. -/
theorem localCost_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hbox : Closure.linkCostEdges I w j row ω ⊆ linkBox I w j row)
    (c : Links.Crossing I w j row ω) :
    localCost hPF hp hMoment hμ I w j row ω c = phasedCost hPF hp hMoment hμ I w j row ω c := by
  have hs0 := s_pos' I
  have hs1 := s_lt_quarter' I
  have hagree := masked_agree I w ω hbox
  have hW (b : Fin 2) : ∀ e ∈ Closure.windowEdges (Links.wall I w (j + b.val) ω)
      (row - 2 - wallHeight I w (j + b.val) ω) (row + 2 - wallHeight I w (j + b.val) ω),
      maskedEnvironment I w (linkBox I w j row) ω e = Gauges.environment I w ω e :=
    fun e he => hagree e (Or.inl (Set.mem_iUnion.mpr ⟨b, he⟩))
  have hW0 := hW 0
  have hW1 := hW 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at hW0 hW1
  have hpath : ∀ e ∈ Closure.crossingEdges c.path,
      maskedEnvironment I w (linkBox I w j row) ω e = Gauges.environment I w ω e :=
    fun e he => hagree e (Or.inr ⟨c, he⟩)
  have hc0 := wall_clock_center I w j row ω
  have hc1 := wall_clock_center I w (j + 1) row ω
  have hl := abs_le.mp c.left_window
  have hr := abs_le.mp c.right_window
  rw [hc0] at hl
  rw [hc1] at hr
  have m0 := center_mem_window I w j row ω (a := row - 2 - wallHeight I w j ω)
    (b := row + 2 - wallHeight I w j ω) (by linarith) (by linarith)
  have m1 := center_mem_window I w (j + 1) row ω (a := row - 2 - wallHeight I w (j + 1) ω)
    (b := row + 2 - wallHeight I w (j + 1) ω) (by linarith) (by linarith)
  have ml : c.leftOccurrence ∈ Icc (cutParameter (Links.wall I w j ω)
      (row - 2 - wallHeight I w j ω)) (cutParameter (Links.wall I w j ω)
      (row + 2 - wallHeight I w j ω)) :=
    mem_window_of_clock (by linarith) (by linarith)
  have mr : c.rightOccurrence ∈ Icc (cutParameter (Links.wall I w (j + 1) ω)
      (row - 2 - wallHeight I w (j + 1) ω)) (cutParameter (Links.wall I w (j + 1) ω)
      (row + 2 - wallHeight I w (j + 1) ω)) :=
    mem_window_of_clock (by linarith) (by linarith)
  unfold localCost phasedCost localInterpolatedGauge phasedInterpolatedGauge
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · exact rawOccurrenceCost_congr_on _ m0 ml hW0
        · rw [metricGraphWalkCost_congr c.path hpath]
      · exact rawOccurrenceCost_congr_on _ mr m1 hW1
    · exact interpolatedGauge_congr_on _ _ (by rw [hc0]; linarith) (by rw [hc0]; linarith) hW0
  · exact interpolatedGauge_congr_on _ _ (by rw [hc1]; linarith) (by rw [hc1]; linarith) hW1

/-- **The localized link infimum is the current one** when the link's read edges lie in its
box. -/
theorem localInfimum_eq (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hbox : Closure.linkCostEdges I w j row ω ⊆ linkBox I w j row) :
    localInfimum hPF hp hMoment hμ I w j row ω = phasedInfimum hPF hp hMoment hμ I w j row ω := by
  unfold localInfimum phasedInfimum
  congr 1
  funext c
  rw [localCost_eq hPF hp hMoment hμ I w j row ω hbox c]

/-! ### The primary slot -/

theorem localCutGauge_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) (hcut : CutHit I o i ω)
    (hbox : Closure.windowEdges (primaryWall I o i ω)
      ((i : ℝ) * Recipes.Primary.slope I - 2 - wallHeight I (primaryKey o) i ω)
      ((i : ℝ) * Recipes.Primary.slope I + 2 - wallHeight I (primaryKey o) i ω) ⊆
        cutBox I (primaryKey o) i) :
    localCutGauge hPF hp hMoment hμ I o i ω = cutGauge hPF hp hMoment hμ I o i ω := by
  obtain ⟨e0, -, -, w0, w1⟩ := cutPair_spec I o i ω hcut
  have hr := heightRadius_le I
  have hag := masked_agree I (primaryKey o) ω hbox
  simp only [primaryWall] at hag
  unfold localCutGauge cutGauge localInterpolatedGauge phasedInterpolatedGauge
  rw [localCutPoint_of_cutHit hcut, e0]
  exact interpolatedGauge_congr_on _ _ (by linarith) (by linarith) hag

theorem slot_baseline_agree (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hslot : Closure.slotCostEdges hPF hp hMoment hμ I o i ω ⊆ slotBox I (primaryKey o) i) :
    ∀ e ∈ Closure.windowEdges (baselineRoad I o ω) ((i : ℝ) - 1) ((i : ℝ) + 2),
      maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω e =
        Gauges.environment I (primaryKey o) ω e := fun e he =>
  masked_agree I (primaryKey o) ω hslot e (Or.inl (Or.inl (Or.inl (Or.inl he))))

theorem slot_wall_agree (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hslot : Closure.slotCostEdges hPF hp hMoment hμ I o i ω ⊆ slotBox I (primaryKey o) i)
    (b : Fin 2) :
    ∀ e ∈ Closure.windowEdges (primaryWall I o (i + b.val) ω)
      ((i : ℝ) * Recipes.Primary.slope I - 2 - wallHeight I (primaryKey o) (i + b.val) ω)
      ((i : ℝ) * Recipes.Primary.slope I + 3 - wallHeight I (primaryKey o) (i + b.val) ω),
      maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω e =
        Gauges.environment I (primaryKey o) ω e := fun e he =>
  masked_agree I (primaryKey o) ω hslot e (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨b, he⟩)))))

theorem localBaseline_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hcut0 : CutHit I o i ω) (hcut1 : CutHit I o (i + 1) ω)
    (hslot : Closure.slotCostEdges hPF hp hMoment hμ I o i ω ⊆ slotBox I (primaryKey o) i)
    (hg0 : localCutGauge hPF hp hMoment hμ I o i ω = cutGauge hPF hp hMoment hμ I o i ω)
    (hg1 : localCutGauge hPF hp hMoment hμ I o (i + 1) ω =
      cutGauge hPF hp hMoment hμ I o (i + 1) ω) :
    localBaseline hPF hp hMoment hμ I o i ω = baseline hPF hp hMoment hμ I o i ω := by
  obtain ⟨e0, b0, b0', -, -⟩ := cutPair_spec I o i ω hcut0
  obtain ⟨e1, b1, b1', -, -⟩ := cutPair_spec I o (i + 1) ω hcut1
  push_cast at b1 b1'
  have hcr := cutRadius_bounds I
  simp only [localBaseline, baseline, localBaselineCost, baselineCost, hg0, hg1, e0, e1]
  rw [rawOccurrenceCost_congr_on (u := ((cutPair I o i ω).1 : ℝ))
    (v := ((cutPair I o (i + 1) ω).1 : ℝ)) _ (mem_window_of_clock (by linarith) (by linarith))
    (mem_window_of_clock (by linarith) (by linarith))
    (slot_baseline_agree hPF hp hMoment hμ I o i ω hslot)]
  rfl

theorem localError_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hcut0 : CutHit I o i ω) (hcut1 : CutHit I o (i + 1) ω)
    (hslot : Closure.slotCostEdges hPF hp hMoment hμ I o i ω ⊆ slotBox I (primaryKey o) i) :
    localError hPF hp hMoment hμ I o i ω = error hPF hp hMoment hμ I o i ω := by
  obtain ⟨e0, -, -, w0, w0'⟩ := cutPair_spec I o i ω hcut0
  obtain ⟨e1, -, -, w1, w1'⟩ := cutPair_spec I o (i + 1) ω hcut1
  push_cast at w1 w1'
  have hW0 := slot_wall_agree hPF hp hMoment hμ I o i ω hslot 0
  have hW1 := slot_wall_agree hPF hp hMoment hμ I o i ω hslot 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
    primaryWall] at hW0 hW1
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hr := heightRadius_le I
  have hc0 := wall_clock_center I (primaryKey o) i (Recipes.Primary.primaryRow I i) ω
  have hc1 := wall_clock_center I (primaryKey o) (i + 1) (Recipes.Primary.primaryRow I i) ω
  have hrow : Recipes.Primary.primaryRow I i =
      (i : ℝ) * Recipes.Primary.slope I + Recipes.Primary.slope I / 2 := by
    simp only [Recipes.Primary.primaryRow]
    ring
  have hw1 : ((i : ℝ) + 1) * Recipes.Primary.slope I =
      (i : ℝ) * Recipes.Primary.slope I + Recipes.Primary.slope I := by ring
  simp only [localError, error, localResidualArms, residualArms,
    localCutPoint_of_cutHit hcut0, localCutPoint_of_cutHit hcut1, e0, e1, primaryCenter,
    primaryWall, primaryEnvironment]
  congr 2
  · exact correctedOccurrenceCost_congr_on _ _ (by linarith) (by linarith)
      (by rw [hc0]; linarith) (by rw [hc0]; linarith) hW0
  · exact correctedOccurrenceCost_congr_on _ _ (by rw [hc1]; linarith) (by rw [hc1]; linarith)
      (by linarith) (by linarith) hW1

theorem localX_eq (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (i : ℤ) (ω : I.Ω)
    (hbox : Closure.linkCostEdges I
      (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) i
      (((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ)) ω ⊆
        linkBox I (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) i
          (((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ))) :
    localX hPF hp hMoment hμ I a i ω = phasedX hPF hp hMoment hμ I a i ω := by
  simp only [localX, phasedX, localInfimum_eq hPF hp hMoment hμ I _ _ _ ω hbox]

theorem localRecipeRows_eq (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ)
    (ω : I.Ω)
    (hbox : Closure.linkCostEdges I
      (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) j
      ((k : ℝ) / (I.plan.phaseSize : ℝ)) ω ⊆
        linkBox I (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) j
          ((k : ℝ) / (I.plan.phaseSize : ℝ))) :
    localRecipeRows hPF hp hMoment hμ I a j k ω = phasedRecipeRows hPF hp hMoment hμ I a j k ω := by
  simp only [localRecipeRows, phasedRecipeRows, localRowValue, phasedRowValue,
    localInfimum_eq hPF hp hMoment hμ I _ _ _ ω hbox]

/-- The localized spare period (masked in the road's own completion) is the current one (read in
the spare comparison completion): the period's edges lie in the spare box and in the common
retained band of the two completions. -/
theorem localSpare_eq (I : Run P p S) (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω)
    (hbox : Closure.windowEdges (spareRoad I o ω) (i : ℝ) ((i : ℝ) + 1) ⊆ spareBox I o i) :
    localSpare hPF hp hMoment hμ I o i ω = spare hPF hp hMoment hμ I o i ω := by
  have hle : cutParameter (spareRoad I o ω) (i : ℝ) ≤ cutParameter (spareRoad I o ω) ((i : ℝ) + 1) :=
    P1.cutParameter_mono _ (by linarith)
  have hag : ∀ e ∈ Closure.windowEdges (spareRoad I o ω) (i : ℝ) ((i : ℝ) + 1),
      maskedEnvironment I (spareKey o) (spareBox I o i) ω e = spareEnvironment I o ω e := by
    intro e he
    rw [masked_agree I (spareKey o) ω hbox e he]
    obtain ⟨k, -, -, hk⟩ := he
    have he' : e = walkEdge (spareRoad I o ω) k := Subtype.ext hk
    rw [he']
    exact (environment_spareComparison_eq I o ω (spareRoad_edge_retained I hI o ω htrack k)).symm
  simp only [localSpare, spare, P2.correctedPeriod]
  rw [rawOccurrenceCost_congr_on _ (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hag]

/-! ### Transitions -/

theorem localChainEnds_eq (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω)
    (htr : Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i) (first last : ℤ)
    (hf : |(Links.wall I (transitionKey I o side i) (transitionStart side i + 1) ω).1.2 first +
      wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω| ≤
        80 * (I.plan.g.s : ℝ) + 1)
    (hl : |(Links.wall I (transitionKey I o side i) (transitionStart side i + 63) ω).1.2 last +
      wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω| ≤
        80 * (I.plan.g.s : ℝ) + 1) :
    localChainEnds hPF hp hMoment hμ I o side i first last ω =
      chainEnds hPF hp hMoment hμ I o side i first last ω := by
  have hW0 := transition_wall_agree I o side i ω htr (transitionStart side i + 1) le_rfl
    (by omega)
  have hW1 := transition_wall_agree I o side i ω htr (transitionStart side i + 63) (by omega)
    le_rfl
  have r0 := abs_le.mp (abs_transitionRow_le I side i (transitionStart side i + 1)
    (by simp only [transitionStart]; split_ifs <;> omega)
    (by simp only [transitionStart]; split_ifs <;> omega))
  have r1 := abs_le.mp (abs_transitionRow_le I side i (transitionStart side i + 62)
    (by simp only [transitionStart]; split_ifs <;> omega)
    (by simp only [transitionStart]; split_ifs <;> omega))
  have hf' := abs_le.mp hf
  have hl' := abs_le.mp hl
  have hc0 := wall_clock_center I (transitionKey I o side i) (transitionStart side i + 1)
    (transitionRow I side i (transitionStart side i + 1)) ω
  have hc1 := wall_clock_center I (transitionKey I o side i) (transitionStart side i + 63)
    (transitionRow I side i (transitionStart side i + 62)) ω
  unfold localChainEnds chainEnds transitionCenterGauge localInterpolatedGauge
    phasedInterpolatedGauge
  simp only [transitionCenter, transitionWall, transitionEnv, transitionEnvironment] at hW0 hW1 ⊢
  congr 1
  · congr 1
    · congr 1
      · exact rawOccurrenceCost_congr_on _ (mem_window_of_clock (by linarith) (by linarith))
          (center_mem_window _ _ _ _ _ (by linarith) (by linarith)) hW0
      · exact interpolatedGauge_congr_on _ _ (by rw [hc0]; linarith) (by rw [hc0]; linarith) hW0
    · exact interpolatedGauge_congr_on _ _ (by rw [hc1]; linarith) (by rw [hc1]; linarith) hW1
  · exact rawOccurrenceCost_congr_on _ (center_mem_window _ _ _ _ _ (by linarith) (by linarith))
      (mem_window_of_clock (by linarith) (by linarith)) hW1

theorem localChainInterior_eq (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω)
    (htr : Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i)
    (hlink : ∀ j : ℤ, Closure.linkCostEdges I (transitionKey I o side i) j
      (transitionRow I side i j) ω ⊆
        linkBox I (transitionKey I o side i) j (transitionRow I side i j)) :
    localChainInterior hPF hp hMoment hμ I o side i ω =
      chainInterior hPF hp hMoment hμ I o side i ω := by
  unfold localChainInterior chainInterior localTransitionLink transitionLink
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [localInfimum_eq hPF hp hMoment hμ I _ _ _ ω (hlink _)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have ht := t.isLt
    set j := transitionStart side i + 2 + ((t : ℕ) : ℤ) with hj
    have hW := transition_wall_agree I o side i ω htr j (by omega) (by omega)
    have r0 := abs_le.mp (abs_transitionRow_le I side i (transitionStart side i + 1 + ((t : ℕ) : ℤ))
      (by simp only [transitionStart]; split_ifs <;> omega)
      (by simp only [transitionStart]; split_ifs <;> omega))
    have r1 := abs_le.mp (abs_transitionRow_le I side i j
      (by simp only [hj, transitionStart]; split_ifs <;> omega)
      (by simp only [hj, transitionStart]; split_ifs <;> omega))
    have hc0 := wall_clock_center I (transitionKey I o side i) j
      (transitionRow I side i (transitionStart side i + 1 + ((t : ℕ) : ℤ))) ω
    have hc1 := wall_clock_center I (transitionKey I o side i) j (transitionRow I side i j) ω
    simp only [transitionCenter, transitionWall, transitionEnv, transitionEnvironment] at hW ⊢
    exact correctedOccurrenceCost_congr_on _ _ (by rw [hc0]; linarith) (by rw [hc0]; linarith)
      (by rw [hc1]; linarith) (by rw [hc1]; linarith) hW

theorem localIncomingRaw_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hcut : CutHit I o i ω)
    (htr : Closure.transitionCostEdges I o 0 i ω ⊆ transitionBox I o 0 i)
    (hlink : ∀ j : ℤ, Closure.linkCostEdges I (transitionKey I o 0 i) j
      (transitionRow I 0 i j) ω ⊆ linkBox I (transitionKey I o 0 i) j (transitionRow I 0 i j))
    (hfirst : ∃ a b, P1.windowMeeting (((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      ((((i + 1) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        wallHeight I (transitionKey I o 0 i) (i + 1) ω - Recipes.Primary.heightRadius I)
      ((((i + 1) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        wallHeight I (transitionKey I o 0 i) (i + 1) ω + Recipes.Primary.heightRadius I)
      (baselineRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 1) ω) a b)
    (hlast : ∃ a b, P1.windowMeeting (((i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      ((((i + 63) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        wallHeight I (transitionKey I o 0 i) (i + 63) ω - Recipes.Primary.heightRadius I)
      ((((i + 63) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        wallHeight I (transitionKey I o 0 i) (i + 63) ω + Recipes.Primary.heightRadius I)
      (spareRoad I o ω, Links.wall I (transitionKey I o 0 i) (i + 63) ω) a b) :
    localIncomingRaw hPF hp hMoment hμ I o i ω = incomingRaw hPF hp hMoment hμ I o i ω := by
  obtain ⟨ec, c1, c2, -, -⟩ := cutPair_spec I o i ω hcut
  obtain ⟨ef, f1, f2, f3, f4⟩ :=
    transitionMeeting_spec I o 0 i (baselineRoad I o ω) 0 (i + 1) ω hfirst
  obtain ⟨el, l1, l2, l3, l4⟩ :=
    transitionMeeting_spec I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i + 63) ω hlast
  have hcr := cutRadius_bounds I
  have hr := heightRadius_le I
  have hr0 := heightRadius_nonneg I
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hst : transitionStart 0 i = i := by simp [transitionStart]
  push_cast at f1 f2 f3 f4 l1 l2 l3 l4
  unfold localIncomingRaw incomingRaw
  rw [ec, ef, el]
  congr 1
  · congr 1
    · congr 1
      · exact rawOccurrenceCost_congr_on _ (mem_window_of_clock (by linarith) (by linarith))
          (mem_window_of_clock (by linarith) (by linarith)) (transition_baseline_agree I o 0 i ω htr)
      · apply localChainEnds_eq hPF hp hMoment hμ I o 0 i ω htr
        · rw [hst, abs_le]; constructor <;> linarith
        · rw [hst, abs_le]; constructor <;> linarith
    · exact localChainInterior_eq hPF hp hMoment hμ I o 0 i ω htr hlink
  · exact rawOccurrenceCost_congr_on _ (mem_window_of_clock (by linarith) (by linarith))
      (cutParameter_mem_window _ (by push_cast; linarith) (by push_cast; linarith))
      (transition_spare_agree I o 0 i ω htr)

theorem localOutgoingRaw_eq (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω)
    (hcut : CutHit I o (i + 1) ω)
    (htr : Closure.transitionCostEdges I o 1 i ω ⊆ transitionBox I o 1 i)
    (hlink : ∀ j : ℤ, Closure.linkCostEdges I (transitionKey I o 1 i) j
      (transitionRow I 1 i j) ω ⊆ linkBox I (transitionKey I o 1 i) j (transitionRow I 1 i j))
    (hfirst : ∃ a b, P1.windowMeeting (((i - 62 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i - 62 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      ((((i - 62) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        wallHeight I (transitionKey I o 1 i) (i - 62) ω - Recipes.Primary.heightRadius I)
      ((((i - 62) - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        wallHeight I (transitionKey I o 1 i) (i - 62) ω + Recipes.Primary.heightRadius I)
      (spareRoad I o ω, Links.wall I (transitionKey I o 1 i) (i - 62) ω) a b)
    (hlast : ∃ a b, P1.windowMeeting ((i : ℝ) - Recipes.Primary.cutRadius I)
      ((i : ℝ) + Recipes.Primary.cutRadius I)
      (((i - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        wallHeight I (transitionKey I o 1 i) i ω - Recipes.Primary.heightRadius I)
      (((i - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        wallHeight I (transitionKey I o 1 i) i ω + Recipes.Primary.heightRadius I)
      (baselineRoad I o ω, Links.wall I (transitionKey I o 1 i) i ω) a b) :
    localOutgoingRaw hPF hp hMoment hμ I o i ω = outgoingRaw hPF hp hMoment hμ I o i ω := by
  obtain ⟨ec, c1, c2, -, -⟩ := cutPair_spec I o (i + 1) ω hcut
  obtain ⟨ef, f1, f2, f3, f4⟩ :=
    transitionMeeting_spec I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I) (i - 62) ω hfirst
  obtain ⟨el, l1, l2, l3, l4⟩ :=
    transitionMeeting_spec I o 1 i (baselineRoad I o ω) 0 i ω hlast
  have hcr := cutRadius_bounds I
  have hr := heightRadius_le I
  have hr0 := heightRadius_nonneg I
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hsl : Recipes.Primary.slope I = (I.plan.g.s : ℝ) := rfl
  have hst1 : transitionStart 1 i + 1 = i - 62 := by simp [transitionStart]; ring
  have hst63 : transitionStart 1 i + 63 = i := by simp [transitionStart]
  push_cast at c1 c2 f1 f2 f3 f4 l1 l2 l3 l4
  unfold localOutgoingRaw outgoingRaw
  rw [ec, ef, el]
  congr 1
  · congr 1
    · congr 1
      · exact rawOccurrenceCost_congr_on _
          (cutParameter_mem_window _ (by push_cast; linarith) (by push_cast; linarith))
          (mem_window_of_clock (by linarith) (by linarith)) (transition_spare_agree I o 1 i ω htr)
      · apply localChainEnds_eq hPF hp hMoment hμ I o 1 i ω htr
        · rw [hst1, abs_le]; constructor <;> linarith
        · rw [hst63, abs_le]; constructor <;> linarith
    · exact localChainInterior_eq hPF hp hMoment hμ I o 1 i ω htr hlink
  · exact rawOccurrenceCost_congr_on _ (mem_window_of_clock (by linarith) (by linarith))
      (mem_window_of_clock (by linarith) (by linarith)) (transition_baseline_agree I o 1 i ω htr)

/-- **The localized transition is the current one**, given its two canonical meetings (the
unfolded `TransitionHit`). -/
theorem localTransition_eq (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece)
    (hcut : ∀ k, CutHit I o k ω)
    (hfirst : ∃ a b, P1.windowMeeting
      (((transitionStart side i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω -
        Recipes.Primary.heightRadius I)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω +
        Recipes.Primary.heightRadius I)
      (if side = 0 then baselineRoad I o ω else spareRoad I o ω,
        Links.wall I (transitionKey I o side i) (transitionStart side i + 1) ω) a b)
    (hlast : ∃ a b, P1.windowMeeting
      (((transitionStart side i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω -
        Recipes.Primary.heightRadius I)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω +
        Recipes.Primary.heightRadius I)
      (if side = 0 then spareRoad I o ω else baselineRoad I o ω,
        Links.wall I (transitionKey I o side i) (transitionStart side i + 63) ω) a b) :
    localTransition hPF hp hMoment hμ I o side i ω = transition hPF hp hMoment hμ I o side i ω := by
  have hcg (k : ℤ) : localCutGauge hPF hp hMoment hμ I o k ω = cutGauge hPF hp hMoment hμ I o k ω :=
    localCutGauge_eq hPF hp hMoment hμ I o k ω (hcut k) (hbox (.cut o k))
  have htr : Closure.transitionCostEdges I o side i ω ⊆ transitionBox I o side i :=
    hbox (.transition o side i)
  have hlink : ∀ j : ℤ, Closure.linkCostEdges I (transitionKey I o side i) j
      (transitionRow I side i j) ω ⊆ linkBox I (transitionKey I o side i) j (transitionRow I side i j) :=
    fun j => hbox (.link (transitionKey I o side i) j (transitionRow I side i j))
  by_cases hs : side = 0
  · subst hs
    have hst : transitionStart 0 i = i := by simp [transitionStart]
    rw [hst] at hfirst hlast
    simp only [↓reduceIte] at hfirst hlast
    simp only [localTransition, transition, ↓reduceIte, hcg,
      localIncomingRaw_eq hPF hp hMoment hμ I o i ω (hcut i) htr hlink hfirst hlast]
  · obtain rfl : side = 1 := Fin.eq_one_of_ne_zero side hs
    have hst1 : transitionStart 1 i + 1 = i - 62 := by simp [transitionStart]; ring
    have hst63 : transitionStart 1 i + 63 = i := by simp [transitionStart]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [hst1] at hfirst
    rw [hst63] at hlast
    simp only [h10, ↓reduceIte] at hfirst hlast
    simp only [localTransition, transition, h10, ↓reduceIte, hcg,
      localOutgoingRaw_eq hPF hp hMoment hμ I o i ω (hcut (i + 1)) htr hlink hfirst hlast]

/-- **All localized fields of slot `i` are the current ones** when every cost piece reads only
edges of its box, the canonical cuts exist, and the transition meetings exist. -/
theorem localFields_eq (I : Run P p S) (hI : Side I) (o : Fin 2) (ω : I.Ω)
    (htrack : Closure.allRoadsTrack I ω)
    (hbox : ∀ piece, Closure.costPieceEdges hPF hp hMoment hμ I ω piece ⊆
      Closure.costPieceBox I piece)
    (hcut : ∀ k, CutHit I o k ω)
    (hfirst : ∀ (side : Fin 2) (i : ℤ), ∃ a b, P1.windowMeeting
      (((transitionStart side i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω -
        Recipes.Primary.heightRadius I)
      (((transitionStart side i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 0 else 10 * Recipes.Primary.slope I) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 1) ω +
        Recipes.Primary.heightRadius I)
      (if side = 0 then baselineRoad I o ω else spareRoad I o ω,
        Links.wall I (transitionKey I o side i) (transitionStart side i + 1) ω) a b)
    (hlast : ∀ (side : Fin 2) (i : ℤ), ∃ a b, P1.windowMeeting
      (((transitionStart side i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((transitionStart side i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω -
        Recipes.Primary.heightRadius I)
      (((transitionStart side i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I +
          (if side = 0 then 10 * Recipes.Primary.slope I else 0) -
        wallHeight I (transitionKey I o side i) (transitionStart side i + 63) ω +
        Recipes.Primary.heightRadius I)
      (if side = 0 then spareRoad I o ω else baselineRoad I o ω,
        Links.wall I (transitionKey I o side i) (transitionStart side i + 63) ω) a b)
    (i : ℤ) (side : Fin 2) :
    localPrimaryMinimum hPF hp hMoment hμ I o i ω = primaryMinimum hPF hp hMoment hμ I o i ω ∧
      localBaseline hPF hp hMoment hμ I o i ω = baseline hPF hp hMoment hμ I o i ω ∧
      localError hPF hp hMoment hμ I o i ω = error hPF hp hMoment hμ I o i ω ∧
      localTransition hPF hp hMoment hμ I o side i ω =
        transition hPF hp hMoment hμ I o side i ω ∧
      localSpare hPF hp hMoment hμ I o i ω = spare hPF hp hMoment hμ I o i ω ∧
      localCutGauge hPF hp hMoment hμ I o i ω = cutGauge hPF hp hMoment hμ I o i ω ∧
      (∀ a, localX hPF hp hMoment hμ I a i ω = phasedX hPF hp hMoment hμ I a i ω) ∧
      ∀ (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ),
        localRecipeRows hPF hp hMoment hμ I a j k ω =
          phasedRecipeRows hPF hp hMoment hμ I a j k ω := by
  have hcg (k : ℤ) : localCutGauge hPF hp hMoment hμ I o k ω = cutGauge hPF hp hMoment hμ I o k ω :=
    localCutGauge_eq hPF hp hMoment hμ I o k ω (hcut k) (hbox (.cut o k))
  have hB := localBaseline_eq hPF hp hMoment hμ I o i ω (hcut i) (hcut (i + 1)) (hbox (.slot o i))
    (hcg i) (hcg (i + 1))
  have hE := localError_eq hPF hp hMoment hμ I o i ω (hcut i) (hcut (i + 1)) (hbox (.slot o i))
  have hX (a : Fin (I.plan.links : ℕ)) :
      localX hPF hp hMoment hμ I a i ω = phasedX hPF hp hMoment hμ I a i ω :=
    localX_eq hPF hp hMoment hμ I a i ω
      (hbox (.link (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) i
        (((i : ℝ) + 1 / 2) * (I.plan.g.s : ℝ))))
  refine ⟨?_, hB, hE,
    localTransition_eq hPF hp hMoment hμ I o side i ω hbox hcut (hfirst side i) (hlast side i),
    localSpare_eq hPF hp hMoment hμ I hI o i ω htrack (hbox (.spare o i)), hcg i, hX,
    fun a j k => localRecipeRows_eq hPF hp hMoment hμ I a j k ω
      (hbox (.link (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) j
        ((k : ℝ) / (I.plan.phaseSize : ℝ))))⟩
  simp only [localPrimaryMinimum, primaryMinimum, hB, hE, hX]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry
