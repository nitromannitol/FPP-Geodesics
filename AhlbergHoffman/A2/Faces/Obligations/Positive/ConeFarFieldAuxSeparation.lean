/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Positive.ConeFarFieldAux
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ConeFarFieldAuxWalk
public import AhlbergHoffman.A2.Faces.Obligations.Positive.ConeFarFieldAuxGeometry

/-! # A common side for compact sets of exterior directions -/

public section

open Set Filter

namespace AhlbergHoffman.A2.Faces

/-- On any compact set of unit directions disjoint from a compact connected hemisphere arc,
all sufficiently distant vertices lie on a common side of a line whose two tails have their
limiting directions in the arc. -/
theorem coneFarField_compact_exterior {a b : ℕ → ℤ × ℤ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    {S : Set Plane} (hS : IsCompact S) (hS1 : ∀ u ∈ S, ‖u‖ = 1) (hSc : IsConnected S)
    {w : Plane} (hw : ‖w‖ = 1) (hSw : ∀ u ∈ S, 0 < inner ℝ w u)
    (hda : dir a ⊆ S) (hdb : dir b ⊆ S)
    {K : Set Plane} (hK : IsCompact K) (hK1 : ∀ u ∈ K, ‖u‖ = 1)
    (hKS : Disjoint K S) :
    ∃ R : ℝ, ∀ z z' : ℤ × ℤ, R ≤ ‖toPlane z‖ → R ≤ ‖toPlane z'‖ →
      unitDir z ∈ K → unitDir z' ∈ K →
      (Planar.IsLeftOf (Planar.lineOfRays a b) z ↔
        Planar.IsLeftOf (Planar.lineOfRays a b) z') := by
  classical
  have hsep (i : K) : ∃ f : Plane →L[ℝ] ℝ, (∀ u ∈ S, 0 < f u) ∧ f i < 0 :=
    coneFarField_separate hS hS1 hSc hw hSw (hK1 i i.2)
      (fun h => Set.disjoint_left.mp hKS i.2 h)
  choose f hfS hfi using hsep
  have hfa (i : K) := coneFarField_linear_tendsto ha hS hSc.nonempty hda (f i) (hfS i)
  have hfb (i : K) := coneFarField_linear_tendsto hb hS hSc.nonempty hdb (f i) (hfS i)
  choose Ba hBa using fun i => coneFarField_lower_bound (hfa i)
  choose Bb hBb using fun i => coneFarField_lower_bound (hfb i)
  let B (i : K) := min (Ba i) (Bb i)
  have hB (i : K) (n : ℤ) : B i < f i (toPlane (Planar.lineOfRays a b n)) := by
    rcases Planar.range_lineOfRays_subset a b (Set.mem_range_self n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk]
      exact (min_le_left _ _).trans_lt (hBa i k)
    · rw [← hk]
      exact (min_le_right _ _).trans_lt (hBb i k)
  let U (i : K) : Set Plane := {u | f i u < f i i / 2}
  have hUo (i : K) : IsOpen (U i) := isOpen_lt (f i).continuous continuous_const
  have hiU (i : K) : (i : Plane) ∈ U i := by
    change f i i < f i i / 2
    linarith [hfi i]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo (fun u hu =>
    Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hiU ⟨u, hu⟩⟩)
  choose N hN using fun i : K => exists_nat_gt ((|B i| + 1) / (-f i i / 2))
  have hanchor : ∀ᶠ k in atTop, ∀ i ∈ t, -B i ≤ f i (toPlane (a k)) :=
    (Filter.eventually_all_finset t).mpr (fun i _ => (hfa i).eventually_ge_atTop (-B i))
  obtain ⟨k, hk⟩ := hanchor.exists
  let y : ℤ × ℤ := -a k
  have hy (i : K) (hi : i ∈ t) : f i (toPlane y) ≤ B i := by
    have he : toPlane y = -toPlane (a k) := by
      ext j
      fin_cases j <;> simp [y, toPlane]
    rw [he, map_neg]
    linarith [hk i hi]
  let R : ℝ := (t.sup N : ℕ) + 1
  have hside (z : ℤ × ℤ) (hz : R ≤ ‖toPlane z‖) (hzK : unitDir z ∈ K) :
      Planar.IsLeftOf (Planar.lineOfRays a b) z ↔
        Planar.IsLeftOf (Planar.lineOfRays a b) y := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hzK)
    obtain ⟨hit, hzi⟩ := Set.mem_iUnion.mp hi
    have hzi' : f i (unitDir z) < f i i / 2 := hzi
    have hm : 0 < -f i i / 2 := by linarith [hfi i]
    have hNi : (N i : ℝ) ≤ (t.sup N : ℕ) := by
      exact_mod_cast (Finset.le_sup hit : N i ≤ t.sup N)
    have hlarge : (|B i| + 1) / (-f i i / 2) ≤ ‖toPlane z‖ :=
      (hN i).le.trans (hNi.trans (by dsimp [R] at hz; linarith))
    have hprod := (div_le_iff₀ hm).mp hlarge
    have hid : f i (toPlane z) = ‖toPlane z‖ * f i (unitDir z) := by
      conv_lhs => rw [← coneFarField_norm_smul_unitDir z]
      rw [map_smul, smul_eq_mul]
    have hzB : f i (toPlane z) ≤ B i := by
      rw [hid]
      have hmul := mul_le_mul_of_nonneg_left hzi'.le (norm_nonneg (toPlane z))
      have hneg := neg_abs_le (B i)
      nlinarith
    exact coneFarField_linear_side (f i) (B i) (hB i) hzB (hy i hit)
  exact ⟨R, fun z z' hz hz' hzK hzK' => (hside z hz hzK).trans (hside z' hz' hzK').symm⟩

end AhlbergHoffman.A2.Faces
