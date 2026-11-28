/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.Meas.Rays
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Infra.RayGlue

/-!
# Step codes of rays

Nearest-neighbour paths from a vertex encoded by their steps in `Fin 4`, and the `𝓕`-closedness of
the family of coded rays all of whose vertices satisfy a measurable constraint.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open MeasureTheory AhlbergHoffman
open scoped NNReal

/-- The nearest-neighbour path from `x` with steps `Planar.unitVec (ξ n)`. -/
def stepPath (x : ℤ × ℤ) (ξ : ℕ → Fin 4) : ℕ → ℤ × ℤ
  | 0 => x
  | n + 1 => stepPath x ξ n + Planar.unitVec (ξ n)

theorem adj_stepPath (x : ℤ × ℤ) (ξ : ℕ → Fin 4) (n : ℕ) :
    grid.Adj (stepPath x ξ n) (stepPath x ξ (n + 1)) := by
  rw [Glue.grid_eq_squareLattice, Planar.adj_iff_exists_unitVec]
  exact ⟨ξ n, rfl⟩

/-- Every nearest-neighbour path from `x` is a step path. -/
theorem exists_stepPath_eq {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (h0 : g 0 = x)
    (hadj : ∀ n, grid.Adj (g n) (g (n + 1))) : ∃ ξ : ℕ → Fin 4, stepPath x ξ = g := by
  have h : ∀ n, ∃ i : Fin 4, g (n + 1) = g n + Planar.unitVec i := fun n => by
    have := hadj n
    rw [Glue.grid_eq_squareLattice, Planar.adj_iff_exists_unitVec] at this
    exact this
  choose ξ hξ using h
  refine ⟨ξ, funext fun n => ?_⟩
  induction n with
  | zero => simp [stepPath, h0]
  | succ n ih => rw [stepPath, ih, hξ n]

theorem stepPath_congr (x : ℤ × ℤ) {ξ ξ' : ℕ → Fin 4} {m : ℕ} (h : ∀ i < m, ξ i = ξ' i) :
    ∀ j ≤ m, stepPath x ξ j = stepPath x ξ' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [stepPath, stepPath, ih (by omega), h j (by omega)]

/-- Geodesicity of a path from its initial segments. -/
theorem isRay_iff_initial (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsRay ω g ↔ (∀ k, grid.Adj (g k) (g (k + 1))) ∧ ∀ n : ℕ,
      ∑ j ∈ Finset.range n, edgeWeightMeas ω (g j) (g (j + 1)) = passageTime ω (g 0) (g n) := by
  rw [isRay_iff]
  refine and_congr_right fun hg => ⟨fun h n => by simpa using h 0 n, fun h i n => ?_⟩
  have hsum := Finset.sum_range_add (fun j => edgeWeightMeas ω (g j) (g (j + 1))) i n
  have h1 := h (i + n)
  have h2 := h i
  have htri := Shape.passageTime_triangle ω (g 0) (g i) (g (i + n))
  have hle : passageTime ω (g i) (g (i + n)) ≤
      ∑ j ∈ Finset.range n, edgeWeightMeas ω (g (i + j)) (g (i + j + 1)) := by
    rw [← walkCost_raySegment ω g hg i n]
    exact Shape.passageTime_le_walkCost ω _
  refine le_antisymm ?_ hle
  have a : ((∑ j ∈ Finset.range n, edgeWeightMeas ω (g (i + j)) (g (i + j + 1)) : ℝ≥0) : ℝ) ≤
      passageTime ω (g i) (g (i + n)) := by
    have e1 : ((∑ j ∈ Finset.range (i + n), edgeWeightMeas ω (g j) (g (j + 1)) : ℝ≥0) : ℝ) =
        ((∑ j ∈ Finset.range i, edgeWeightMeas ω (g j) (g (j + 1)) : ℝ≥0) : ℝ) +
        ((∑ j ∈ Finset.range n, edgeWeightMeas ω (g (i + j)) (g (i + j + 1)) : ℝ≥0) : ℝ) := by
      rw [hsum]; push_cast; rfl
    rw [h1] at e1
    rw [h2] at e1
    have htri' : ((passageTime ω (g 0) (g (i + n)) : ℝ≥0) : ℝ) ≤
        (passageTime ω (g 0) (g i) : ℝ) + passageTime ω (g i) (g (i + n)) := by
      exact_mod_cast htri
    linarith
  exact_mod_cast a

/-- Rays from `x` all of whose vertices `y` satisfy a measurable constraint `ω ∈ V y` form an `𝓕`-closed family. -/
theorem isFClosed_rays_constrained (x : ℤ × ℤ) (V : ℤ × ℤ → Set Config)
    (hV : ∀ y, MeasurableSet (V y)) :
    IsFClosed (fun ω : Config => {ξ : ℕ → Fin 4 | IsRay ω (stepPath x ξ) ∧ ∀ k, ω ∈ V (stepPath x ξ k)}) := by
  classical
  let ext : ∀ k, (Fin (k + 1) → Fin 4) → ℕ → Fin 4 := fun k u n =>
    if h : n < k + 1 then u ⟨n, h⟩ else 0
  refine ⟨fun k u => {ω | ∑ j ∈ Finset.range (k + 1),
      edgeWeightMeas ω (stepPath x (ext k u) j) (stepPath x (ext k u) (j + 1)) =
        passageTime ω x (stepPath x (ext k u) (k + 1))} ∩
    ⋂ j ∈ Finset.range (k + 2), V (stepPath x (ext k u) j), ?_, ?_⟩
  · intro k u
    refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ fun j _ => hV _)
    refine measurableSet_eq_fun (Finset.measurable_sum _ fun j _ => measurable_edgeWeightMeas _ _)
      (Shape.measurable_passageTime _ _)
  · intro ω
    ext ξ
    have hag : ∀ k, ∀ j ≤ k + 1, stepPath x (ext k fun i => ξ i) j = stepPath x ξ j := by
      intro k
      refine stepPath_congr x (m := k + 1) fun i hi => ?_
      show (if h : i < k + 1 then ξ ((⟨i, h⟩ : Fin (k + 1)) : ℕ) else 0) = ξ i
      simp only [hi, dite_true]
    have hs : ∀ k, ∑ j ∈ Finset.range (k + 1),
        edgeWeightMeas ω (stepPath x (ext k fun i => ξ i) j)
          (stepPath x (ext k fun i => ξ i) (j + 1)) =
        ∑ j ∈ Finset.range (k + 1), edgeWeightMeas ω (stepPath x ξ j) (stepPath x ξ (j + 1)) := by
      intro k
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [hag k j (by omega), hag k (j + 1) (by omega)]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hv⟩ k
      rw [isRay_iff_initial] at hr
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hag k (k + 1) le_rfl, hs k]
        have e : stepPath x ξ 0 = x := rfl
        simpa [e] using hr.2 (k + 1)
      · rw [hag k j (by omega)]; exact hv j
    · intro h
      refine ⟨?_, fun k => ?_⟩
      · rw [isRay_iff_initial]
        refine ⟨adj_stepPath x ξ, fun n => ?_⟩
        cases n with
        | zero => simp [stepPath, Shape.passageTime_self]
        | succ k =>
          have := (h k).1
          rw [hag k (k + 1) le_rfl, hs k] at this
          have e : stepPath x ξ 0 = x := rfl
          rw [e]; exact this
      · have := (h k).2 k (by omega)
        rwa [hag k k (by omega)] at this

end AhlbergHoffman.Bigeo.Part1
