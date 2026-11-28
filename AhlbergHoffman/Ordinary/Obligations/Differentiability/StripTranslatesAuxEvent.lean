/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Differentiability.StripTranslatesAuxGeometry
public import AhlbergHoffman.R413.Glue.Events
public import AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The strip events: cylinder property, measurability and translation

Auxiliary lemmas for `measure_iInter_compl_strip_le_pow`. For a center `c` the event
`stripEvent m₀ a b R ε s i j c` says that there is a lattice path from the column `i` to the column
`j` inside the strip `|r - c| ≤ R s` with defect below `-ε s`. It is a measurable event which only
depends on the weights of the edges of the strip (`dependsOn_stripEvent`,
`measurableSet_stripEvent`), and translation by a vertical vector `v` carries the event of center `0`
into that of center `r(v)` (`measure_stripEvent_zero_le`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Ordinary.StripTranslatesAux

/-- The path `z` of length `n` witnesses the event of the strip `|r - c| ≤ R s`. -/
def GoodPath (m₀ a b R ε : ℝ) (s : ℕ) (i j : ℤ) (c : ℝ) (n : ℕ) (z : ℕ → ℤ × ℤ) (ω : Config) :
    Prop :=
  R413.IsLPath z n ∧ (z 0).1 = i ∧ (z n).1 = j ∧ (∀ k ≤ n, |R413.rc b (z k) - c| ≤ R * s) ∧
    R413.segCost ω z 0 n < R413.linZ m₀ a b (z n) - R413.linZ m₀ a b (z 0) - ε * s

/-- There is a path from column `i` to column `j` inside the strip `|r - c| ≤ R s` with defect below
`-ε s`. -/
def stripEvent (m₀ a b R ε : ℝ) (s : ℕ) (i j : ℤ) (c : ℝ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), GoodPath m₀ a b R ε s i j c n z ω}

variable {m₀ a b R ε : ℝ} {s : ℕ} {i j : ℤ} {c : ℝ}

/-! ### Dependence on the weights in the strip -/

lemma segCost_congr_path {n : ℕ} {z z' : ℕ → ℤ × ℤ} (h : ∀ k ≤ n, z k = z' k) (ω : Config) :
    R413.segCost ω z 0 n = R413.segCost ω z' 0 n := by
  unfold R413.segCost
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  rw [h k hk.2.le, h (k + 1) hk.2]

lemma goodPath_congr {n : ℕ} {z z' : ℕ → ℤ × ℤ} (h : ∀ k ≤ n, z k = z' k) (ω : Config) :
    GoodPath m₀ a b R ε s i j c n z ω ↔ GoodPath m₀ a b R ε s i j c n z' ω := by
  unfold GoodPath
  rw [segCost_congr_path h ω, h 0 (Nat.zero_le _), h n le_rfl]
  have hL : R413.IsLPath z n ↔ R413.IsLPath z' n := by
    unfold R413.IsLPath
    refine forall₂_congr fun k hk => ?_
    rw [h k hk.le, h (k + 1) hk]
  have hS : (∀ k ≤ n, |R413.rc b (z k) - c| ≤ R * s) ↔ (∀ k ≤ n, |R413.rc b (z' k) - c| ≤ R * s) := by
    refine forall₂_congr fun k hk => ?_
    rw [h k hk]
  rw [hL, hS]

lemma GoodPath.segCost_eq {n : ℕ} {z : ℕ → ℤ × ℤ} {ω ω' : Config}
    (hg : GoodPath m₀ a b R ε s i j c n z ω) (h : ∀ e ∈ stripEdges b c (R * s), ω e = ω' e) :
    R413.segCost ω z 0 n = R413.segCost ω' z 0 n := by
  unfold R413.segCost
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  have hadj := hg.1 k hk.2
  have hmem : R413.toEdge (z k) (z (k + 1)) ∈ stripEdges b c (R * s) := by
    intro u hu
    rw [R413.coe_toEdge hadj] at hu
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    · exact hg.2.2.2.1 k hk.2.le
    · exact hg.2.2.2.1 (k + 1) hk.2
  rw [h _ hmem]

lemma GoodPath.congr_weights {n : ℕ} {z : ℕ → ℤ × ℤ} {ω ω' : Config}
    (hg : GoodPath m₀ a b R ε s i j c n z ω) (h : ∀ e ∈ stripEdges b c (R * s), ω e = ω' e) :
    GoodPath m₀ a b R ε s i j c n z ω' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [← GoodPath.segCost_eq ⟨h1, h2, h3, h4, h5⟩ h]
  exact h5

/-- The strip event only depends on the weights of the edges of the strip. -/
lemma dependsOn_stripEvent :
    DependsOn (· ∈ stripEvent m₀ a b R ε s i j c) (stripEdges b c (R * s)) := by
  intro ω ω' h
  apply propext
  constructor
  · rintro ⟨z, n, hz⟩
    exact ⟨z, n, hz.congr_weights h⟩
  · rintro ⟨z, n, hz⟩
    exact ⟨z, n, hz.congr_weights fun e he => (h e he).symm⟩

/-! ### Measurability -/

lemma measurable_segCost (z : ℕ → ℤ × ℤ) (n : ℕ) :
    Measurable fun ω : Config => R413.segCost ω z 0 n := by
  unfold R413.segCost
  exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply (R413.toEdge (z k) (z (k + 1)))).coe_nnreal_real

lemma measurableSet_goodPath (n : ℕ) (z : ℕ → ℤ × ℤ) :
    MeasurableSet {ω : Config | GoodPath m₀ a b R ε s i j c n z ω} := by
  by_cases h : R413.IsLPath z n ∧ (z 0).1 = i ∧ (z n).1 = j ∧ ∀ k ≤ n, |R413.rc b (z k) - c| ≤ R * s
  · have : {ω : Config | GoodPath m₀ a b R ε s i j c n z ω} = {ω : Config | R413.segCost ω z 0 n <
        R413.linZ m₀ a b (z n) - R413.linZ m₀ a b (z 0) - ε * s} := by
      ext ω
      exact ⟨fun hh => hh.2.2.2.2, fun hh => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hh⟩⟩
    rw [this]
    exact measurableSet_lt (measurable_segCost z n) measurable_const
  · have : {ω : Config | GoodPath m₀ a b R ε s i j c n z ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3, h4, -⟩
      exact h ⟨h1, h2, h3, h4⟩
    rw [this]
    exact MeasurableSet.empty

/-- The finite vertex list `w` continued by its last vertex. -/
def extend (n : ℕ) (w : Fin (n + 1) → ℤ × ℤ) : ℕ → ℤ × ℤ :=
  fun k => w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

lemma stripEvent_eq_iUnion (m₀ a b R ε : ℝ) (s : ℕ) (i j : ℤ) (c : ℝ) :
    stripEvent m₀ a b R ε s i j c =
      ⋃ p : Σ n : ℕ, Fin (n + 1) → ℤ × ℤ, {ω : Config | GoodPath m₀ a b R ε s i j c p.1
        (extend p.1 p.2) ω} := by
  ext ω
  simp only [stripEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨z, n, hz⟩
    refine ⟨⟨n, fun k => z k⟩, ?_⟩
    exact (goodPath_congr (fun k hk => by simp [extend, min_eq_left hk]) ω).1 hz
  · rintro ⟨⟨n, w⟩, hw⟩
    exact ⟨extend n w, n, hw⟩

/-- The strip event is measurable. -/
lemma measurableSet_stripEvent :
    MeasurableSet (stripEvent m₀ a b R ε s i j c) := by
  rw [stripEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun p => measurableSet_goodPath p.1 _

/-! ### Translation -/

lemma linZ_add_sub_add (m₀ a b : ℝ) (y y' v : ℤ × ℤ) :
    R413.linZ m₀ a b (y' + v) - R413.linZ m₀ a b (y + v) = R413.linZ m₀ a b y' - R413.linZ m₀ a b y := by
  simp only [R413.linZ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

lemma rc_add (b : ℝ) (y v : ℤ × ℤ) : R413.rc b (y + v) = R413.rc b y + R413.rc b v := by
  simp only [R413.rc, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

/-- Translating a path of the strip of center `0` by the vertical vector `v` gives a path of the strip of
center `r(v)`. -/
lemma preimage_stripEvent_subset (v : ℤ × ℤ) (hv : v.1 = 0) :
    (fun ω : Config => ω ∘ Bridge.edgeShift v) ⁻¹' stripEvent m₀ a b R ε s i j 0 ⊆
      stripEvent m₀ a b R ε s i j (R413.rc b v) := by
  rintro ω ⟨z', n, hz1, hz2, hz3, hz4, hz5⟩
  refine ⟨fun k => z' k + v, n, fun k hk => (R413.grid_adj_add_iff v).2 (hz1 k hk), ?_, ?_, ?_, ?_⟩
  · simp [hz2, hv]
  · simp [hz3, hv]
  · intro k hk
    have := hz4 k hk
    rw [rc_add]
    simpa using this
  · have hc := R413.segCost_comp_edgeShift ω v (fun k => z' k + v) (i := 0) (l := n)
      (fun k hk => by simpa using (R413.grid_adj_add_iff v).2 (hz1 k hk))
    simp only [zero_add, add_sub_cancel_right] at hc
    rw [← hc, linZ_add_sub_add]
    exact hz5

/-- The event of center `r(v)` is at least as likely as that of center `0`, for a vertical vector `v`. -/
lemma measure_stripEvent_zero_le {P : Measure Config} {F : Measure NNReal} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (v : ℤ × ℤ) (hv : v.1 = 0) :
    P (stripEvent m₀ a b R ε s i j 0) ≤ P (stripEvent m₀ a b R ε s i j (R413.rc b v)) := by
  rw [← R413.measure_preimage_comp_edgeShift hP v]
  exact measure_mono (preimage_stripEvent_subset v hv)

end AhlbergHoffman.Ordinary.StripTranslatesAux
