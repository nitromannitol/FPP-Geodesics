/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import Mathlib.Logic.Equiv.Fin.Rotate
public import AhlbergHoffman.A2.PartA.EndOrderAuxMain
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxPlanar
public import AhlbergHoffman.A2.PartA.VariationSumAux

/-!
# The circular order of ends and `4T` Busemann variation

Pathwise statements on the metric event.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

/-- **Circular order**: on the metric event, three rays with
pairwise distinct ends (no two coalesce) are in one of the two counterclockwise orders (their disjoint
tails exit large boxes in an order that stabilizes). -/
theorem endsCCW_or_endsCCW {ω : Config} (hω : IsMetricConfig ω) {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : g₁ ∈ rays ω (g₁ 0)) (h₂ : g₂ ∈ rays ω (g₂ 0)) (h₃ : g₃ ∈ rays ω (g₃ 0))
    (h₁₂ : ¬ Coalesce g₁ g₂) (h₂₃ : ¬ Coalesce g₂ g₃) (h₁₃ : ¬ Coalesce g₁ g₃) :
    EndsCCW g₁ g₂ g₃ ∨ EndsCCW g₁ g₃ g₂ := by
  exact endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 h₁.2) (Glue.isRay_planar hω.1 h₂.2) (Glue.isRay_planar hω.1 h₃.2)
    (finite_range_inter_of_not_coalesce hω h₁ h₂ h₁₂)
    (finite_range_inter_of_not_coalesce hω h₂ h₃ h₂₃)
    (finite_range_inter_of_not_coalesce hω h₁ h₃ h₁₃)

/-- **The order of ends is an order of global ends**: on the
metric event, the counterclockwise order depends only on the ends: replacing a ray by a ray with the same
end (coalescing with it) does not change it. -/
theorem endsCCW_congr_coalesce {ω : Config} (_hω : IsMetricConfig ω) {g g' h k : ℕ → ℤ × ℤ}
    (_hg : g ∈ rays ω (g 0)) (_hg' : g' ∈ rays ω (g' 0)) (hc : Coalesce g g') :
    EndsCCW g h k ↔ EndsCCW g' h k := by
  exact endsCCW_congr_coalesce_aux hc

/-- **Four-ray non-alternation**: on the metric event, four rays
whose ends are in counterclockwise cyclic order cannot have Busemann values `B_{g_i}(x, y)` strictly
alternating across a threshold `s`. -/
theorem not_busemann_alternate {ω : Config} (hω : IsMetricConfig ω) {g : Fin 4 → ℕ → ℤ × ℤ}
    (hg : ∀ i, g i ∈ rays ω (g i 0)) (h012 : EndsCCW (g 0) (g 1) (g 2))
    (h023 : EndsCCW (g 0) (g 2) (g 3)) {B : Fin 4 → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : ∀ i, IsBusemann ω (g i) (B i)) (x y : ℤ × ℤ) (s : ℝ) :
    ¬ (B 0 x y < s ∧ s < B 1 x y ∧ B 2 x y < s ∧ s < B 3 x y) := by
  rintro ⟨h0, h1, h2, h3⟩
  have hp : ∀ i, Planar.IsRay Planar.squareLattice (g i) :=
    fun i => Glue.isRay_planar hω.1 (hg i).2
  have h02 : ¬ Coalesce (g 0) (g 2) := not_coalesce_of_endsCCW (hp 0) (hp 2) h012
  have h13 : ¬ Coalesce (g 1) (g 3) := by
    intro hc
    have ho := (endsCCW_congr_coalesce_planar (hp 1) (hp 3) hc).mp h012.rotate
    exact h023.not_swap ho.rotate.rotate
  have ht0 : ∀ᶠ k in atTop, (passageTime ω x (g 0 k) : ℝ) - passageTime ω y (g 0 k) < s :=
    (hB 0 x y).eventually (Iio_mem_nhds h0)
  have ht1 : ∀ᶠ k in atTop, s < (passageTime ω x (g 1 k) : ℝ) - passageTime ω y (g 1 k) :=
    (hB 1 x y).eventually (Ioi_mem_nhds h1)
  have ht2 : ∀ᶠ k in atTop, (passageTime ω x (g 2 k) : ℝ) - passageTime ω y (g 2 k) < s :=
    (hB 2 x y).eventually (Iio_mem_nhds h2)
  have ht3 : ∀ᶠ k in atTop, s < (passageTime ω x (g 3 k) : ℝ) - passageTime ω y (g 3 k) :=
    (hB 3 x y).eventually (Ioi_mem_nhds h3)
  apply not_endsCCW_of_disjoint_connected_sets
    (S := {z | (passageTime ω x z : ℝ) - passageTime ω y z < s})
    (T := {z | s < (passageTime ω x z : ℝ) - passageTime ω y z})
    (Set.disjoint_left.mpr fun z hz hz' =>
      lt_asymm (show (passageTime ω x z : ℝ) - passageTime ω y z < s from hz)
        (show s < (passageTime ω x z : ℝ) - passageTime ω y z from hz')) ?_ ?_ hp
    (finite_range_inter_of_not_coalesce hω (hg 0) (hg 2) h02)
    (finite_range_inter_of_not_coalesce hω (hg 1) (hg 3) h13) h012 h023 ht0 ht1 ht2 ht3
  · intro u hu v hv
    rw [← Glue.grid_eq_squareLattice]
    exact exists_walk_in_passageTime_sub_lt hω x y s hu hv
  · intro u hu v hv
    rw [← Glue.grid_eq_squareLattice]
    exact exists_walk_in_passageTime_sub_gt hω x y s hu hv

/-- **Circular variation estimate**: on the metric event, for a finite
list of rays whose ends are in counterclockwise cyclic order, the cyclic total variation of the Busemann
values at `(x, y)` is at most `4 T(x, y)`. -/
theorem sum_abs_busemann_sub_le {ω : Config} (hω : IsMetricConfig ω) {k : ℕ}
    {g : Fin k → ℕ → ℤ × ℤ} (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hccw : ∀ i j l : Fin k, i < j → j < l → EndsCCW (g i) (g j) (g l))
    {B : Fin k → ℤ × ℤ → ℤ × ℤ → ℝ} (hB : ∀ i, IsBusemann ω (g i) (B i)) (x y : ℤ × ℤ) :
    ∑ i : Fin k, |B (finRotate k i) x y - B i x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  let v : Fin k → ℝ := fun i => B i x y
  have hno : NoStrictFourAlternation v := by
    intro p i j l m s hij hjl hlm
    let ix : Fin 4 → Fin k := fun a =>
      if a.val = 0 then finCycle p i else
      if a.val = 1 then finCycle p j else
      if a.val = 2 then finCycle p l else finCycle p m
    let r : Fin 4 → ℕ → ℤ × ℤ := fun a => g (ix a)
    let b : Fin 4 → ℤ × ℤ → ℤ × ℤ → ℝ := fun a => B (ix a)
    have hr : ∀ a, r a ∈ rays ω (r a 0) := by
      intro a
      fin_cases a
      · simpa [r, ix] using hg (finCycle p i)
      · simpa [r, ix] using hg (finCycle p j)
      · simpa [r, ix] using hg (finCycle p l)
      · simpa [r, ix] using hg (finCycle p m)
    have hb : ∀ a, IsBusemann ω (r a) (b a) := by
      intro a
      fin_cases a
      · simpa [r, b, ix] using hB (finCycle p i)
      · simpa [r, b, ix] using hB (finCycle p j)
      · simpa [r, b, ix] using hB (finCycle p l)
      · simpa [r, b, ix] using hB (finCycle p m)
    have h012 : EndsCCW (r 0) (r 1) (r 2) := by
      have h := endsCCW_finCycle_family hccw p i j l hij hjl
      simpa [r, ix] using h
    have h023 : EndsCCW (r 0) (r 2) (r 3) := by
      have h := endsCCW_finCycle_family hccw p i l m (lt_trans hij hjl) hlm
      simpa [r, ix] using h
    have hnot := not_busemann_alternate hω (g := r) hr h012 h023 (B := b) hb x y s
    simpa [v, b, ix] using hnot
  let T : ℝ := (passageTime ω x y : ℝ)
  have hTnonneg : 0 ≤ T := by exact NNReal.coe_nonneg _
  have hlo : ∀ i, -T ≤ v i := by
    intro i
    have habs := R418.isBusemann_abs_le (hB i) x y
    exact (abs_le.mp (by simpa [T, v] using habs)).1
  have hhi : ∀ i, v i ≤ T := by
    intro i
    have habs := R418.isBusemann_abs_le (hB i) x y
    exact (abs_le.mp (by simpa [T, v] using habs)).2
  have hsum := sum_abs_finRotate_le_two_mul_range hno (lo := -T) (hi := T)
    (by linarith) hlo hhi
  calc
    ∑ i : Fin k, |B (finRotate k i) x y - B i x y|
        ≤ 2 * (T - -T) := by simpa [v] using hsum
    _ = 4 * (passageTime ω x y : ℝ) := by simp [T]; ring

end AhlbergHoffman.A2.PartA
