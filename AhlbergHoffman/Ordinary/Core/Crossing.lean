/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Glue.Events

/-!
# The crossing event of a rare length (narrow window)

Source: Part I, Section 4: "For integer `s, n ≥ 1`, let `E(s, n)` be the event
of a crossing from column `0` to column `n` in `0 ≤ x ≤ n`, `|r| ≤ 8s`, with cost less than `m₀ n + K s`", where
`x(z) = z₁`, `r(z) = z₂ − τ z₁` (Part I, Section 3). The path language (vertex sequences `z : ℕ → ℤ × ℤ` with `R413.IsLPath`, cost
`R413.segCost`, transverse coordinate `R413.rc`) is that of the existing `R413.crossEvent`, whose window
`D(s, n) = {−n ≤ x ≤ 2n}` is wider; the paper's narrow window is used here, because the continuation step (Part I, Section 5)
uses `x(y − o) ≥ 0` at every vertex of the translated crossing.
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary

/-- The narrow crossing window `{0 ≤ x ≤ n, |r| ≤ 8s}` for the direction `(1, τ)` (Part I, Section 4). -/
def crossingWindow (τ : ℝ) (s n : ℕ) : Set (ℤ × ℤ) :=
  {y | 0 ≤ y.1 ∧ y.1 ≤ n ∧ |R413.rc τ y| ≤ 8 * s}

/-- **The crossing event `E(s, n)`** (Part I, Section 4): a nearest-neighbour path from column `0` to column `n`
inside the narrow window, of cost less than `m₀ n + K s`. -/
def crossingEvent (m₀ τ K : ℝ) (s n : ℕ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (l : ℕ), R413.IsLPath z l ∧ (z 0).1 = 0 ∧ (z l).1 = n ∧
    (∀ k ≤ l, z k ∈ crossingWindow τ s n) ∧ R413.segCost ω z 0 l < m₀ * n + K * s}

/-- The narrow window is contained in the window `D(s, n)` of `R413.crossEvent`. -/
theorem crossingWindow_subset_dRegion (τ : ℝ) (s n : ℕ) : crossingWindow τ s n ⊆ R413.DRegion τ s n := by
  rintro y ⟨h0, h1, h2⟩
  exact ⟨by omega, by omega, h2⟩

/-- The crossing event grows with the width when `K ≥ 0` (Part I, Section 5: `E(w, n) ⊂ E(s, n)`). -/
theorem crossingEvent_mono_width (m₀ τ : ℝ) {K : ℝ} (hK : 0 ≤ K) {w s : ℕ} (h : w ≤ s) (n : ℕ) :
    crossingEvent m₀ τ K w n ⊆ crossingEvent m₀ τ K s n := by
  rintro ω ⟨z, l, hz, h0, hl, hw, hc⟩
  have hws : (w : ℝ) ≤ s := by exact_mod_cast h
  refine ⟨z, l, hz, h0, hl, fun k hk => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := hw k hk
    exact ⟨a, b, c.trans (by linarith)⟩
  · have := mul_le_mul_of_nonneg_left hws hK
    linarith

/-- The narrow crossing event is contained in the crossing event `R413.crossEvent` of the wider window. -/
theorem crossingEvent_subset_crossEvent (m₀ τ K : ℝ) (s n : ℕ) :
    crossingEvent m₀ τ K s n ⊆ R413.crossEvent m₀ τ K s n := by
  rintro ω ⟨z, l, hz, h0, hl, hw, hc⟩
  exact ⟨z, l, hz, h0, hl, fun k hk => crossingWindow_subset_dRegion τ s n (hw k hk), hc⟩

/-- The cost of a fixed vertex sequence is a measurable function of the configuration. -/
theorem measurable_segCost (z : ℕ → ℤ × ℤ) (i j : ℕ) : Measurable fun ω : Config => R413.segCost ω z i j :=
  Finset.measurable_sum (f := fun (k : ℕ) (ω : Config) => (ω (R413.toEdge (z k) (z (k + 1))) : ℝ)) _ fun k _ =>
    (measurable_pi_apply (R413.toEdge (z k) (z (k + 1)))).coe_nnreal_real

/-- The crossing event is measurable for the product σ-algebra of `Config`. -/
theorem measurableSet_crossingEvent (m₀ τ K : ℝ) (s n : ℕ) : MeasurableSet (crossingEvent m₀ τ K s n) := by
  -- the path is determined by its first `l + 1` vertices, which range over a countable set
  let ext : (l : ℕ) → (Fin (l + 1) → ℤ × ℤ) → ℕ → ℤ × ℤ := fun l w k => w ⟨min k l, by omega⟩
  have hext : crossingEvent m₀ τ K s n = ⋃ (l : ℕ) (w : Fin (l + 1) → ℤ × ℤ),
      {ω : Config | (R413.IsLPath (ext l w) l ∧ ((ext l w) 0).1 = 0 ∧ ((ext l w) l).1 = n ∧
        ∀ k ≤ l, (ext l w) k ∈ crossingWindow τ s n) ∧ R413.segCost ω (ext l w) 0 l < m₀ * n + K * s} := by
    ext ω
    simp only [crossingEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, l, hz, h0, hl, hw, hc⟩
      have hk : ∀ k ≤ l, ext l (fun i => z i) k = z k := fun k hk => by simp [ext, Nat.min_eq_left hk]
      refine ⟨l, fun i => z i, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro k hkl
        rw [hk k hkl.le, hk (k + 1) hkl]
        exact hz k hkl
      · rw [hk 0 (Nat.zero_le _)]; exact h0
      · rw [hk l le_rfl]; exact hl
      · intro k hkl
        rw [hk k hkl]; exact hw k hkl
      · rw [R413.segCost, Finset.sum_congr rfl (g := fun k => (ω (R413.toEdge (z k) (z (k + 1))) : ℝ))]
        · exact hc
        · intro k hkm
          have hkl : k < l := (Finset.mem_Ico.1 hkm).2
          rw [hk k hkl.le, hk (k + 1) hkl]
    · rintro ⟨l, w, ⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨ext l w, l, h1, h2, h3, h4, h5⟩
  rw [hext]
  refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun w => ?_
  have h1 : MeasurableSet {ω : Config | R413.segCost ω (ext l w) 0 l < m₀ * n + K * s} :=
    measurableSet_lt (measurable_segCost _ _ _) measurable_const
  exact (MeasurableSet.const _).inter h1

end AhlbergHoffman.Ordinary
