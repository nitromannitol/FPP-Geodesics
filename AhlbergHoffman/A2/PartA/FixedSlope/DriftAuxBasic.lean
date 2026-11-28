/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
public import AhlbergHoffman.A2.PartA.FixedSlope.MetricAux
public import AhlbergHoffman.Infra.Convex.Ray
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.R418.Trap.Walk

/-!
(First part, split off from `DriftAux.lean` to keep files under 1,500 lines.)

# Restricted Busemann drift for a fixed half-plane

An ordinary ray with a specified linear Busemann slope determines a restricted Busemann
function in the half-plane containing it. The boundary values have the same sublinear drift.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private theorem fixed_normal_step_abs (n : Z2) (hn : n ∈ eightNormals)
    {x y : Z2} (hxy : grid.Adj x y) :
    |normalCoord n y - normalCoord n x| ≤ 1 := by
  obtain ⟨d, hd⟩ := R418.Exist.exists_unitVec_of_adj hxy
  rw [hd]
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases d <;>
    norm_num [normalCoord, Planar.unitVec]

private def fixedFavorableCoord (c x y : ℤ) : ℤ :=
  if c = 1 then max x y else if c = -1 then min x y else x

private theorem fixed_favorableCoord_left {c x y : ℤ}
    (hc : c = -1 ∨ c = 0 ∨ c = 1) : c * x ≤ c * fixedFavorableCoord c x y := by
  rcases hc with hc | hc | hc
  · subst c
    simp [fixedFavorableCoord]
  · subst c
    simp [fixedFavorableCoord]
  · subst c
    simp [fixedFavorableCoord]

private theorem fixed_favorableCoord_right {c x y : ℤ}
    (hc : c = -1 ∨ c = 0 ∨ c = 1) : c * y ≤ c * fixedFavorableCoord c x y := by
  rcases hc with hc | hc | hc
  · subst c
    simp [fixedFavorableCoord]
  · subst c
    simp [fixedFavorableCoord]
  · subst c
    simp [fixedFavorableCoord]

private theorem fixed_detour_support (n a x w : Z2)
    (hn₁ : n.1 = -1 ∨ n.1 = 0 ∨ n.1 = 1)
    (hn₂ : n.2 = -1 ∨ n.2 = 0 ∨ n.2 = 1)
    (hx : normalCoord n a ≤ normalCoord n x)
    (h₁ : n.1 * x.1 ≤ n.1 * w.1) (h₂ : n.2 * x.2 ≤ n.2 * w.2)
    {z : Z2}
    (hz : z ∈ ((Planar.hWalk x.2 x.1 w.1).append (Planar.vWalk w.1 x.2 w.2)).support) :
    z ∈ fixedHalfPlane n a := by
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · obtain ⟨hz₂, hz₁⟩ := Planar.mem_support_hWalk hz
    have hinc : n.1 * x.1 ≤ n.1 * z.1 := by
      rcases hn₁ with h | h | h
      · rw [h] at h₁ ⊢
        rcases hz₁ with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ <;> omega
      · rw [h]
        simp
      · rw [h] at h₁ ⊢
        rcases hz₁ with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ <;> omega
    have heq : n.2 * z.2 = n.2 * x.2 := by rw [hz₂]
    change normalCoord n a ≤ normalCoord n z
    unfold normalCoord at hx ⊢
    omega
  · obtain ⟨hz₁, hz₂⟩ := Planar.mem_support_vWalk hz
    have hinc : n.2 * x.2 ≤ n.2 * z.2 := by
      rcases hn₂ with h | h | h
      · rw [h] at h₂ ⊢
        rcases hz₂ with hleft | hright <;> omega
      · rw [h]
        simp
      · rw [h] at h₂ ⊢
        rcases hz₂ with hleft | hright <;> omega
    have heq : n.1 * z.1 = n.1 * w.1 := by rw [hz₁]
    have h₁' : n.1 * x.1 ≤ n.1 * z.1 := h₁.trans (by rw [heq])
    change normalCoord n a ≤ normalCoord n z
    unfold normalCoord at hx ⊢
    omega

private theorem fixedHalfPlane_walk (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (x y : fixedHalfPlane n a) :
    ∃ q : grid.Walk (x : Z2) (y : Z2),
      ∀ z ∈ q.support, z ∈ fixedHalfPlane n a := by
  have hn' : n = (1, 0) ∨ n = (0, 1) ∨ n = (-1, 0) ∨ n = (0, -1) ∨
      n = (1, 1) ∨ n = (1, -1) ∨ n = (-1, 1) ∨ n = (-1, -1) := by
    simpa [eightNormals] using hn
  have hn₁ : n.1 = -1 ∨ n.1 = 0 ∨ n.1 = 1 := by
    rcases hn' with h | h | h | h | h | h | h | h <;> cases h <;> simp
  have hn₂ : n.2 = -1 ∨ n.2 = 0 ∨ n.2 = 1 := by
    rcases hn' with h | h | h | h | h | h | h | h <;> cases h <;> simp
  let w : Z2 := (fixedFavorableCoord n.1 (x : Z2).1 (y : Z2).1,
    fixedFavorableCoord n.2 (x : Z2).2 (y : Z2).2)
  have h₁x : n.1 * (x : Z2).1 ≤ n.1 * w.1 := by
    exact fixed_favorableCoord_left (x := (x : Z2).1) (y := (y : Z2).1) hn₁
  have h₂x : n.2 * (x : Z2).2 ≤ n.2 * w.2 := by
    exact fixed_favorableCoord_left (x := (x : Z2).2) (y := (y : Z2).2) hn₂
  have h₁y : n.1 * (y : Z2).1 ≤ n.1 * w.1 := by
    exact fixed_favorableCoord_right (x := (x : Z2).1) (y := (y : Z2).1) hn₁
  have h₂y : n.2 * (y : Z2).2 ≤ n.2 * w.2 := by
    exact fixed_favorableCoord_right (x := (x : Z2).2) (y := (y : Z2).2) hn₂
  let px : Planar.squareLattice.Walk (x : Z2) w :=
    (Planar.hWalk (x : Z2).2 (x : Z2).1 w.1).append
      (Planar.vWalk w.1 (x : Z2).2 w.2)
  let py : Planar.squareLattice.Walk (y : Z2) w :=
    (Planar.hWalk (y : Z2).2 (y : Z2).1 w.1).append
      (Planar.vWalk w.1 (y : Z2).2 w.2)
  have hpx : ∀ z ∈ px.support, z ∈ fixedHalfPlane n a := by
    intro z hz
    exact fixed_detour_support n a x w hn₁ hn₂ x.property h₁x h₂x (by simpa [px] using hz)
  have hpy : ∀ z ∈ py.support, z ∈ fixedHalfPlane n a := by
    intro z hz
    exact fixed_detour_support n a y w hn₁ hn₂ y.property h₁y h₂y (by simpa [py] using hz)
  rw [Glue.grid_eq_squareLattice]
  refine ⟨px.append py.reverse, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · exact hpx z hz
  · have hz' : z ∈ py.support := by
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hz
    exact hpy z hz'

private theorem fixed_restricted_exists_minimizer {ω : Config} (hω : IsMetricConfig ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) (x y : fixedHalfPlane n a) :
    ∃ q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω (fixedHalfPlane n a) q := by
  classical
  obtain ⟨q₀, hq₀⟩ := fixedHalfPlane_walk n hn a x y
  let C : ℝ := (walkCost ω q₀ : ℝ)
  have hB : {z : Z2 | (passageTime ω (x : Z2) z : ℝ) ≤ C}.Finite :=
    hω.2.1 (x : Z2) C
  let N := hB.toFinset.card + 1
  have hshort : ∀ q : grid.Walk (x : Z2) (y : Z2), q.IsPath →
      (∀ z ∈ q.support, z ∈ fixedHalfPlane n a) →
      (walkCost ω q : ℝ) ≤ C → q.length < N := by
    intro q hq hqH hqC
    have hsub : q.support.toFinset ⊆ hB.toFinset := by
      intro z hz
      apply (Set.Finite.mem_toFinset hB).2
      rw [List.mem_toFinset] at hz
      show (passageTime ω (x : Z2) z : ℝ) ≤ C
      have hpass := AhlbergHoffman.A2.passageTime_le_of_mem_support ω q hz
      have hpassR : (passageTime ω (x : Z2) z : ℝ) ≤ (walkCost ω q : ℝ) := by
        exact_mod_cast hpass
      exact hpassR.trans hqC
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support] at hcard
    dsimp [N]
    omega
  let S : Finset (grid.Walk (x : Z2) (y : Z2)) :=
    (AhlbergHoffman.A2.finite_setOf_length_lt (x : Z2) (y : Z2) N).toFinset.filter
      (fun q => q.IsPath ∧ (∀ z ∈ q.support, z ∈ fixedHalfPlane n a) ∧
        (walkCost ω q : ℝ) ≤ C)
  have hq₀bypassH : ∀ z ∈ q₀.bypass.support, z ∈ fixedHalfPlane n a := by
    intro z hz
    exact hq₀ z (SimpleGraph.Walk.support_bypass_subset_support q₀ hz)
  have hq₀bypassC : (walkCost ω q₀.bypass : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast AhlbergHoffman.A2.walkCost_bypass_le ω q₀
  have hq₀bypassLen := hshort q₀.bypass q₀.bypass_isPath hq₀bypassH hq₀bypassC
  have hq₀S : q₀.bypass ∈ S := by
    dsimp only [S]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, ⟨q₀.bypass_isPath, hq₀bypassH, hq₀bypassC⟩⟩
    exact hq₀bypassLen
  obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image (fun q => walkCost ω q) ⟨q₀.bypass, hq₀S⟩
  have hqdata := (Finset.mem_filter.mp hqS).2
  have hqpath : q.IsPath := hqdata.1
  have hqH : ∀ z ∈ q.support, z ∈ fixedHalfPlane n a := hqdata.2.1
  have hqC : (walkCost ω q : ℝ) ≤ C := hqdata.2.2
  have hred : ∀ q' : grid.Walk (x : Z2) (y : Z2),
      (∀ z ∈ q'.support, z ∈ fixedHalfPlane n a) →
      q'.bypass ∈ S ∨ C < (walkCost ω q'.bypass : ℝ) := by
    intro q' hq'H
    have hq'bypassH : ∀ z ∈ q'.bypass.support, z ∈ fixedHalfPlane n a := by
      intro z hz
      exact hq'H z (SimpleGraph.Walk.support_bypass_subset_support q' hz)
    by_cases hq'bypassC : (walkCost ω q'.bypass : ℝ) ≤ C
    · left
      dsimp only [S]
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨?_, ⟨q'.bypass_isPath, hq'bypassH, hq'bypassC⟩⟩
      exact hshort q'.bypass q'.bypass_isPath hq'bypassH hq'bypassC
    · right
      exact lt_of_not_ge hq'bypassC
  have hglobal : ∀ q' : grid.Walk (x : Z2) (y : Z2),
      (∀ z ∈ q'.support, z ∈ fixedHalfPlane n a) → walkCost ω q ≤ walkCost ω q' := by
    intro q' hq'H
    rcases hred q' hq'H with hq'bypassS | hq'bypassC
    · exact (hqmin q'.bypass hq'bypassS).trans
        (AhlbergHoffman.A2.walkCost_bypass_le ω q')
    · have hle : (walkCost ω q : ℝ) ≤ (walkCost ω q' : ℝ) := by
        exact (lt_of_le_of_lt hqC hq'bypassC).trans_le (by
          exact_mod_cast AhlbergHoffman.A2.walkCost_bypass_le ω q') |>.le
      exact_mod_cast hle
  have htime : (walkCost ω q : ℝ≥0∞) =
      fixedRestrictedTime ω (fixedHalfPlane n a) x y := by
    apply le_antisymm
    · change (walkCost ω q : ℝ≥0∞) ≤
        ⨅ r : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a}, (walkCost ω r.1 : ℝ≥0∞)
      apply le_iInf
      intro r
      exact ENNReal.coe_le_coe.mpr (hglobal r.1 r.2)
    · change (⨅ r : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a},
          (walkCost ω r.1 : ℝ≥0∞)) ≤ (walkCost ω q : ℝ≥0∞)
      exact iInf_le
        (fun r : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a} => (walkCost ω r.1 : ℝ≥0∞))
        (⟨q, hqH⟩ : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a})
  exact ⟨q, hqH, htime⟩

private theorem fixed_restrictedTime_finite {ω : Config}
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) (x y : fixedHalfPlane n a) :
    fixedRestrictedTime ω (fixedHalfPlane n a) x y ≠ ⊤ := by
  obtain ⟨q, hq⟩ := fixedHalfPlane_walk n hn a x y
  intro htop
  have hle : fixedRestrictedTime ω (fixedHalfPlane n a) x y ≤ (walkCost ω q : ℝ≥0∞) :=
    iInf_le_of_le ⟨q, hq⟩ le_rfl
  rw [htop] at hle
  norm_num at hle

private theorem fixed_walkCost_reverse (ω : Config) {u v : Z2} (q : grid.Walk u v) :
    walkCost ω q.reverse = walkCost ω q := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse,
    List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (SimpleGraph.Dart.edge_symm d)

private noncomputable def fixedD (ω : Config) (n a : Z2)
    (x y : fixedHalfPlane n a) : ℝ :=
  (fixedRestrictedTime ω (fixedHalfPlane n a) x y).toReal

private theorem fixed_restrictedTime_symm {ω : Config}
    (n : Z2) (a : Z2) (x y : fixedHalfPlane n a) :
    fixedD ω n a x y = fixedD ω n a y x := by
  classical
  have hle₁ : fixedRestrictedTime ω (fixedHalfPlane n a) x y ≤
      fixedRestrictedTime ω (fixedHalfPlane n a) y x := by
    change (⨅ q : {q : grid.Walk (x : Z2) (y : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a},
        (walkCost ω q.1 : ℝ≥0∞)) ≤
      (⨅ q : {q : grid.Walk (y : Z2) (x : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a},
        (walkCost ω q.1 : ℝ≥0∞))
    apply le_iInf
    intro q
    let q' := q.1.reverse
    have hq' : ∀ z ∈ q'.support, z ∈ fixedHalfPlane n a := by
      intro z hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact q.2 z hz
    have hcost : walkCost ω q' = walkCost ω q.1 := fixed_walkCost_reverse ω q.1
    calc
      (⨅ q : {q : grid.Walk (x : Z2) (y : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a},
        (walkCost ω q.1 : ℝ≥0∞)) ≤ (walkCost ω q' : ℝ≥0∞) :=
        iInf_le_of_le ⟨q', hq'⟩ le_rfl
      _ = (walkCost ω q.1 : ℝ≥0∞) := by rw [hcost]
  have hle₂ : fixedRestrictedTime ω (fixedHalfPlane n a) y x ≤
      fixedRestrictedTime ω (fixedHalfPlane n a) x y := by
    change (⨅ q : {q : grid.Walk (y : Z2) (x : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a},
        (walkCost ω q.1 : ℝ≥0∞)) ≤
      (⨅ q : {q : grid.Walk (x : Z2) (y : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a},
        (walkCost ω q.1 : ℝ≥0∞))
    apply le_iInf
    intro q
    let q' := q.1.reverse
    have hq' : ∀ z ∈ q'.support, z ∈ fixedHalfPlane n a := by
      intro z hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact q.2 z hz
    have hcost : walkCost ω q' = walkCost ω q.1 := fixed_walkCost_reverse ω q.1
    calc
      (⨅ q : {q : grid.Walk (y : Z2) (x : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a},
        (walkCost ω q.1 : ℝ≥0∞)) ≤ (walkCost ω q' : ℝ≥0∞) :=
        iInf_le_of_le ⟨q', hq'⟩ le_rfl
      _ = (walkCost ω q.1 : ℝ≥0∞) := by rw [hcost]
  have heq : fixedRestrictedTime ω (fixedHalfPlane n a) x y =
      fixedRestrictedTime ω (fixedHalfPlane n a) y x := le_antisymm hle₁ hle₂
  exact congrArg ENNReal.toReal heq

private theorem fixed_restrictedTime_triangle {ω : Config} (hω : IsMetricConfig ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (x y z : fixedHalfPlane n a) :
    fixedD ω n a x z ≤ fixedD ω n a x y + fixedD ω n a y z := by
  classical
  obtain ⟨qxy, hqxy⟩ := fixed_restricted_exists_minimizer hω n hn a x y
  obtain ⟨qyz, hqyz⟩ := fixed_restricted_exists_minimizer hω n hn a y z
  let q := qxy.append qyz
  have hqH : ∀ w ∈ q.support, w ∈ fixedHalfPlane n a := by
    intro w hw
    rw [SimpleGraph.Walk.support_append] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hqxy.1 w hw
    · exact hqyz.1 w (List.mem_of_mem_tail hw)
  have hleENN : fixedRestrictedTime ω (fixedHalfPlane n a) x z ≤
      (walkCost ω q : ℝ≥0∞) := by
    exact iInf_le_of_le ⟨q, hqH⟩ le_rfl
  have hleReal : fixedD ω n a x z ≤ (walkCost ω q : ℝ) := by
    dsimp [fixedD]
    exact (ENNReal.toReal_mono (by simp) hleENN).trans_eq (by simp)
  have hxy : fixedD ω n a x y = (walkCost ω qxy : ℝ) := by
    dsimp [fixedD]
    rw [← hqxy.2]
    simp
  have hyz : fixedD ω n a y z = (walkCost ω qyz : ℝ) := by
    dsimp [fixedD]
    rw [← hqyz.2]
    simp
  calc
    fixedD ω n a x z ≤ (walkCost ω q : ℝ) := hleReal
    _ = fixedD ω n a x y + fixedD ω n a y z := by
      rw [show q = qxy.append qyz from rfl, Glue.walkCost_append]
      push_cast
      rw [← hxy, ← hyz]

private theorem fixed_restricted_ray_time_eq {ω : Config}
    {n a : Z2} {g : ℕ → fixedHalfPlane n a}
    (hg : IsRay ω (fixedUnderlying g)) :
    ∀ i l, fixedD ω n a (g i) (g (i + l)) =
      (passageTime ω (g i : Z2) (g (i + l) : Z2) : ℝ) := by
  intro i l
  obtain ⟨hadj, hgeo⟩ := hg
  let q := raySegment (fixedUnderlying g) hadj i l
  have hqH : ∀ z ∈ q.support, z ∈ fixedHalfPlane n a := by
    intro z hz
    rw [AhlbergHoffman.Glue.support_raySegment] at hz
    simp only [List.mem_map, List.mem_range] at hz
    obtain ⟨k, -, rfl⟩ := hz
    exact (g (i + k)).property
  have hle₁ : fixedRestrictedTime ω (fixedHalfPlane n a) (g i) (g (i + l)) ≤
      (walkCost ω q : ℝ≥0∞) := iInf_le_of_le ⟨q, hqH⟩ le_rfl
  have hle₂ : (passageTime ω (g i : Z2) (g (i + l) : Z2) : ℝ≥0∞) ≤
      fixedRestrictedTime ω (fixedHalfPlane n a) (g i) (g (i + l)) := by
    change (passageTime ω (g i : Z2) (g (i + l) : Z2) : ℝ≥0∞) ≤
      ⨅ q : {q : grid.Walk (g i : Z2) (g (i + l) : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a}, (walkCost ω q.1 : ℝ≥0∞)
    apply le_iInf
    intro q
    exact ENNReal.coe_le_coe.mpr (AhlbergHoffman.Shape.passageTime_le_walkCost ω q.1)
  have hgeo' : (walkCost ω q : ℝ≥0∞) =
      (passageTime ω (g i : Z2) (g (i + l) : Z2) : ℝ≥0∞) := by
    exact_mod_cast hgeo i l
  have htime : fixedRestrictedTime ω (fixedHalfPlane n a) (g i) (g (i + l)) =
      (passageTime ω (g i : Z2) (g (i + l) : Z2) : ℝ≥0∞) := by
    apply le_antisymm
    · calc
        fixedRestrictedTime ω (fixedHalfPlane n a) (g i) (g (i + l)) ≤
            (walkCost ω q : ℝ≥0∞) := hle₁
        _ = (passageTime ω (g i : Z2) (g (i + l) : Z2) : ℝ≥0∞) := hgeo'
    · exact hle₂
  simp [fixedD, htime]

private theorem fixed_passageTime_ray_add {ω : Config} {g : ℕ → Z2}
    (hg : IsRay ω g) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (passageTime ω (g i) (g k) : ℝ) =
      (passageTime ω (g i) (g j) : ℝ) + passageTime ω (g j) (g k) := by
  obtain ⟨hadj, hgeo⟩ := hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hsum :
      (∑ t ∈ Finset.range (m + n),
        (ω ⟨s(g (i + t), g (i + t + 1)), hadj (i + t)⟩ : ℝ)) =
        (∑ t ∈ Finset.range m,
          (ω ⟨s(g (i + t), g (i + t + 1)), hadj (i + t)⟩ : ℝ)) +
        ∑ t ∈ Finset.range n,
          (ω ⟨s(g (i + m + t), g (i + m + t + 1)), hadj (i + m + t)⟩ : ℝ) := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hgeo₁ := hgeo i (m + n)
  have hgeo₂ := hgeo i m
  have hgeo₃ := hgeo (i + m) n
  change walkCost ω (raySegment g hadj i (m + n)) =
    passageTime ω (g i) (g (i + (m + n))) at hgeo₁
  change walkCost ω (raySegment g hadj i m) = passageTime ω (g i) (g (i + m)) at hgeo₂
  change walkCost ω (raySegment g hadj (i + m) n) =
    passageTime ω (g (i + m)) (g (i + m + n)) at hgeo₃
  calc
    (passageTime ω (g i) (g (i + m + n)) : ℝ) =
        (walkCost ω (raySegment g hadj i (m + n)) : ℝ) := by
          simpa [Nat.add_assoc] using (show
            (passageTime ω (g i) (g (i + (m + n))) : ℝ) =
              (walkCost ω (raySegment g hadj i (m + n)) : ℝ) by exact_mod_cast hgeo₁.symm)
    _ = ∑ t ∈ Finset.range (m + n),
        (ω ⟨s(g (i + t), g (i + t + 1)), hadj (i + t)⟩ : ℝ) :=
          AhlbergHoffman.R418.Exist.walkCost_raySegment ω g hadj i (m + n)
    _ = (∑ t ∈ Finset.range m,
          (ω ⟨s(g (i + t), g (i + t + 1)), hadj (i + t)⟩ : ℝ)) +
        ∑ t ∈ Finset.range n,
          (ω ⟨s(g (i + m + t), g (i + m + t + 1)), hadj (i + m + t)⟩ : ℝ) := hsum
    _ = (passageTime ω (g i) (g (i + m)) : ℝ) +
        (passageTime ω (g (i + m)) (g (i + m + n)) : ℝ) := by
          rw [← AhlbergHoffman.R418.Exist.walkCost_raySegment ω g hadj i m,
            ← AhlbergHoffman.R418.Exist.walkCost_raySegment ω g hadj (i + m) n]
          exact_mod_cast congrArg₂ (· + ·) hgeo₂ hgeo₃

private theorem fixed_restricted_normalized_antitone {ω : Config} (hω : IsMetricConfig ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) {g : ℕ → fixedHalfPlane n a}
    (hg : IsRay ω (fixedUnderlying g)) (x : fixedHalfPlane n a) :
    Antitone (fun k => fixedD ω n a x (g k) - fixedD ω n a (g 0) (g k)) := by
  intro k l hkl
  have htri := fixed_restrictedTime_triangle hω n hn a x (g k) (g l)
  have hleft : fixedD ω n a (g 0) (g l) = (passageTime ω (g 0) (g l) : ℝ) := by
    simpa using fixed_restricted_ray_time_eq (ω := ω) (n := n) (a := a) hg 0 l
  have hright₁ : fixedD ω n a (g 0) (g k) = (passageTime ω (g 0) (g k) : ℝ) := by
    simpa using fixed_restricted_ray_time_eq (ω := ω) (n := n) (a := a) hg 0 k
  have hright₂ : fixedD ω n a (g k) (g l) =
      (passageTime ω (g k) (g l) : ℝ) := by
    simpa [Nat.add_sub_of_le hkl] using
      fixed_restricted_ray_time_eq (ω := ω) (n := n) (a := a) hg k (l - k)
  have haddD : fixedD ω n a (g 0) (g l) =
      fixedD ω n a (g 0) (g k) + fixedD ω n a (g k) (g l) := by
    calc
      fixedD ω n a (g 0) (g l) = (passageTime ω (g 0) (g l) : ℝ) := hleft
      _ = (passageTime ω (g 0) (g k) : ℝ) +
          (passageTime ω (g k) (g l) : ℝ) :=
        fixed_passageTime_ray_add hg (Nat.zero_le k) hkl
      _ = fixedD ω n a (g 0) (g k) + fixedD ω n a (g k) (g l) := by
        rw [← hright₁, ← hright₂]
  linarith

private theorem fixed_restricted_normalized_bddBelow {ω : Config}
    (hω : IsMetricConfig ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {g : ℕ → fixedHalfPlane n a}
    (x : fixedHalfPlane n a) :
    BddBelow (Set.range fun k => fixedD ω n a x (g k) - fixedD ω n a (g 0) (g k)) := by
  refine ⟨-fixedD ω n a (g 0) x, ?_⟩
  rintro _ ⟨k, rfl⟩
  have htri := fixed_restrictedTime_triangle hω n hn a (g 0) x (g k)
  linarith

private noncomputable def fixedRestrictedLimit (ω : Config) (n : Z2) (a : Z2)
    (g : ℕ → fixedHalfPlane n a) (x : fixedHalfPlane n a) : ℝ :=
  ⨅ k, fixedD ω n a x (g k) - fixedD ω n a (g 0) (g k)

private theorem fixed_tendsto_restrictedLimit {ω : Config} (hω : IsMetricConfig ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) {g : ℕ → fixedHalfPlane n a}
    (hg : IsRay ω (fixedUnderlying g)) (x : fixedHalfPlane n a) :
    Tendsto (fun k => fixedD ω n a x (g k) - fixedD ω n a (g 0) (g k)) atTop
      (𝓝 (fixedRestrictedLimit ω n a g x)) :=
  tendsto_atTop_ciInf (fixed_restricted_normalized_antitone hω n hn a hg x)
    (fixed_restricted_normalized_bddBelow hω n hn a (g := g) x)

private theorem fixed_uniformShape_root_tendsto {ω : Config} {μ : PlaneNorm}
    (hshape : R418.UniformShape μ ω) {x : Z2} {g : ℕ → Z2}
    (hesc : Tendsto g atTop cofinite) :
    Tendsto (fun k => |(passageTime ω x (g k) : ℝ) - μ.1 (toPlane (g k))| /
      ‖toPlane (g k)‖) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    R418.tendsto_norm_toPlane_cofinite.comp hesc
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨K, hK0, hK⟩ := hshape η hη
  let C := η * ‖toPlane x‖ + K + μ.1 (toPlane x)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  filter_upwards [hnorm.eventually (eventually_gt_atTop (2 * C / ε))] with k hz
  have hthreshold : 0 ≤ 2 * C / ε := div_nonneg (by positivity) hε.le
  have hzpos : 0 < ‖toPlane (g k)‖ := lt_of_le_of_lt hthreshold hz
  have hshape' := hK x (g k)
  have hshift : |μ.1 (toPlane (g k)) - μ.1 (toPlane (g k - x))| ≤ μ.1 (toPlane x) := by
    calc
      |μ.1 (toPlane (g k)) - μ.1 (toPlane (g k - x))| ≤
          μ.1 (toPlane (g k) - toPlane (g k - x)) :=
            abs_sub_map_le_sub μ.1 (toPlane (g k)) (toPlane (g k - x))
      _ = μ.1 (toPlane x) := by
        rw [R418.toPlane_sub]
        simp
  have hnum : |(passageTime ω x (g k) : ℝ) - μ.1 (toPlane (g k))| ≤
      η * ‖toPlane (g k)‖ + C := by
    rw [abs_sub_comm (passageTime ω x (g k) : ℝ) (μ.1 (toPlane (g k)))]
    have hshape'' := hshape'
    rw [← R418.toPlane_sub] at hshape''
    have hshapeRev : |μ.1 (toPlane (g k - x)) - (passageTime ω x (g k) : ℝ)| ≤
        η * (‖toPlane x‖ + ‖toPlane (g k)‖) + K := by
      simpa [abs_sub_comm] using hshape''
    calc
      |μ.1 (toPlane (g k)) - (passageTime ω x (g k) : ℝ)| =
          |((μ.1 (toPlane (g k)) - μ.1 (toPlane (g k - x))) +
            (μ.1 (toPlane (g k - x)) - (passageTime ω x (g k) : ℝ)))| := by ring_nf
      _ ≤ |μ.1 (toPlane (g k)) - μ.1 (toPlane (g k - x))| +
          |μ.1 (toPlane (g k - x)) - (passageTime ω x (g k) : ℝ)| :=
            abs_add_le _ _
      _ ≤ μ.1 (toPlane x) +
          (η * (‖toPlane x‖ + ‖toPlane (g k)‖) + K) :=
            add_le_add hshift hshapeRev
      _ = η * ‖toPlane (g k)‖ + C := by dsimp [C]; ring
  have hratio : |(passageTime ω x (g k) : ℝ) - μ.1 (toPlane (g k))| /
        ‖toPlane (g k)‖ ≤ η + C / ‖toPlane (g k)‖ :=
    (div_le_iff₀ hzpos).2 (by
      calc
        |(passageTime ω x (g k) : ℝ) - μ.1 (toPlane (g k))| ≤
            η * ‖toPlane (g k)‖ + C := hnum
        _ = (η + C / ‖toPlane (g k)‖) * ‖toPlane (g k)‖ := by field_simp)
  have hsmall : C / ‖toPlane (g k)‖ < ε / 2 := by
    rw [div_lt_iff₀ hzpos]
    rw [div_lt_iff₀ hε] at hz
    nlinarith
  have hlt : |(passageTime ω x (g k) : ℝ) - μ.1 (toPlane (g k))| /
      ‖toPlane (g k)‖ < ε := calc
    |(passageTime ω x (g k) : ℝ) - μ.1 (toPlane (g k))| / ‖toPlane (g k)‖ ≤
        η + C / ‖toPlane (g k)‖ := hratio
    _ < ε := by dsimp [η]; linarith
  simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))] using hlt

private theorem fixed_linearRay_normal_escape {ω : Config} (hω : IsMetricConfig ω)
    (μ : PlaneNorm) (hshape : R418.UniformShape μ ω) (r : Plane →L[ℝ] ℝ)
    (hr : IsSupporting μ r) (n : Z2)
    (hpos : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    {g : ℕ → Z2} (hg : IsRay ω g) (hlinear : BusemannLinearTo ω g r) :
    Tendsto (fun k => normalCoord n (g k)) atTop atTop := by
  obtain ⟨B0, hB0, hlin⟩ := hlinear
  have hesc : Tendsto g atTop cofinite := R418.Deductions.tendsto_cofinite_of_isRay hω.1 hg
  have hnorm : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    R418.tendsto_norm_toPlane_cofinite.comp hesc
  have hshapeRay := fixed_uniformShape_root_tendsto hshape hesc (x := g 0)
  have hlinRay := hlin.comp hesc
  have hdefect : Tendsto (fun k =>
      |μ.1 (toPlane (g k)) - r (toPlane (g k))| / ‖toPlane (g k)‖) atTop (𝓝 0) := by
    have hcal (k : ℕ) : B0 (g 0) (g k) = (passageTime ω (g 0) (g k) : ℝ) :=
      R418.isBusemann_calibration hB0 hg (Nat.zero_le k)
    have hadd (k : ℕ) : B0 0 (g k) = B0 0 (g 0) + B0 (g 0) (g k) :=
      R418.isBusemann_add hB0 0 (g 0) (g k)
    have hconst : Tendsto (fun k => |B0 0 (g 0)| / ‖toPlane (g k)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hnorm)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have h1 := hshapeRay.eventually (gt_mem_nhds hε3)
    have h2 := hlinRay.eventually (gt_mem_nhds hε3)
    have h3 := hconst.eventually (gt_mem_nhds hε3)
    have hnormPos := hnorm.eventually_gt_atTop 0
    filter_upwards [h1, h2, h3, hnormPos] with k h1 h2 h3 hnormk
    have hdecomp : μ.1 (toPlane (g k)) - r (toPlane (g k)) =
        (μ.1 (toPlane (g k)) - (passageTime ω (g 0) (g k) : ℝ)) +
          ((B0 0 (g k) - r (toPlane (g k))) - B0 0 (g 0)) := by
      rw [hadd k, hcal k]
      ring
    have hnum : |μ.1 (toPlane (g k)) - r (toPlane (g k))| ≤
        |(passageTime ω (g 0) (g k) : ℝ) - μ.1 (toPlane (g k))| +
          |B0 0 (g k) - r (toPlane (g k))| + |B0 0 (g 0)| := by
      rw [hdecomp]
      calc
        |(μ.1 (toPlane (g k)) - (passageTime ω (g 0) (g k) : ℝ)) +
              ((B0 0 (g k) - r (toPlane (g k))) - B0 0 (g 0))| ≤
            |μ.1 (toPlane (g k)) - (passageTime ω (g 0) (g k) : ℝ)| +
              |(B0 0 (g k) - r (toPlane (g k))) - B0 0 (g 0)| := abs_add_le _ _
        _ ≤ |(passageTime ω (g 0) (g k) : ℝ) - μ.1 (toPlane (g k))| +
            (|B0 0 (g k) - r (toPlane (g k))| + |B0 0 (g 0)|) := by
              apply add_le_add
              · rw [abs_sub_comm]
              · simpa using (abs_sub_le (B0 0 (g k) - r (toPlane (g k))) 0
                  (B0 0 (g 0)))
        _ = _ := by ring
    have hratio : |μ.1 (toPlane (g k)) - r (toPlane (g k))| / ‖toPlane (g k)‖ ≤
        |(passageTime ω (g 0) (g k) : ℝ) - μ.1 (toPlane (g k))| / ‖toPlane (g k)‖ +
          |B0 0 (g k) - r (toPlane (g k))| / ‖toPlane (g k)‖ +
          |B0 0 (g 0)| / ‖toPlane (g k)‖ := by
      simpa only [add_div] using (div_le_div_of_nonneg_right hnum hnormk.le)
    change |B0 0 (g k) - r (toPlane (g k))| / ‖toPlane (g k)‖ < ε / 3 at h2
    have hsmall :
        |(passageTime ω (g 0) (g k) : ℝ) - μ.1 (toPlane (g k))| / ‖toPlane (g k)‖ +
          |B0 0 (g k) - r (toPlane (g k))| / ‖toPlane (g k)‖ +
          |B0 0 (g 0)| / ‖toPlane (g k)‖ < ε := by linarith
    simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))] using
      (lt_of_le_of_lt hratio hsmall)
  have hdefectSigned : Tendsto (fun k =>
      (μ.1 (toPlane (g k)) - r (toPlane (g k))) / ‖toPlane (g k)‖) atTop (𝓝 0) := by
    have hlow : Tendsto (fun k => -( |μ.1 (toPlane (g k)) - r (toPlane (g k))| /
        ‖toPlane (g k)‖)) atTop (𝓝 0) := by simpa using hdefect.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hdefect ?_ ?_
    · exact Eventually.of_forall fun k =>
        calc
          -( |μ.1 (toPlane (g k)) - r (toPlane (g k))| / ‖toPlane (g k)‖) =
              -|μ.1 (toPlane (g k)) - r (toPlane (g k))| / ‖toPlane (g k)‖ := by rw [neg_div]
          _ ≤ (μ.1 (toPlane (g k)) - r (toPlane (g k))) / ‖toPlane (g k)‖ :=
              div_le_div_of_nonneg_right (neg_abs_le _) (norm_nonneg _)
    · exact Eventually.of_forall fun k =>
        div_le_div_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hconvex := Convex.isSupporting_of_tendsto μ.2
    (Convex.IsSupporting.le μ.2 hr) hnorm hdefectSigned
  have hdir : dir g ⊆ contactArc μ r := by
    intro u hu
    apply hconvex.2 u
    simpa [unitDir] using hu.2
  have hdirected : R418.IsDirectedIn (contactArc μ r) g :=
    R418.Deductions.isDirectedIn_of_dir_subset hesc hdir
  have hlinearNormal := tendsto_linear_atTop_of_directed
    (Convex.isCompact_contactArc r) (Convex.IsSupporting.contactArc_nonempty hr)
    hdirected (R418.linearOfPair (n.1 : ℝ) (n.2 : ℝ)) (fun u hu => by
      simpa only [R418.linearOfPair_apply] using hpos u hu)
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  simpa only [R418.linearOfPair_toPlane, Int.cast_add, Int.cast_mul, normalCoord] using
    hlinearNormal

private theorem fixed_boundary_level (n a : Z2) (hn : n ∈ eightNormals)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p) (j : ℤ) :
    normalCoord n (p j : Z2) = normalCoord n a + cutThickness n := by
  rw [hp j]
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fixedBoundaryPoint, cutThickness, normalCoord, fixedTau] <;> ring

private theorem fixed_boundary_index (n a : Z2) (hn : n ∈ eightNormals)
    (p : ℤ → fixedHalfPlane n a) (hp : fixedBoundaryParam n a p)
    (z : Z2) (hz : normalCoord n z = normalCoord n (p 0 : Z2)) :
    ∃ i : ℤ, (p i : Z2) = z := by
  have hp0 := hp 0
  rw [hp0] at hz
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨z.2 - a.2, ?_⟩
    have hz' : z.1 = a.1 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (z.2 - a.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨a.1 - z.1, ?_⟩
    have hz' : z.2 = a.2 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (a.1 - z.1)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
  · refine ⟨a.2 - z.2, ?_⟩
    have hz' : z.1 = a.1 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (a.2 - z.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨z.1 - a.1, ?_⟩
    have hz' : z.2 = a.2 := by simpa [fixedBoundaryPoint, fixedTau, cutThickness,
      normalCoord] using hz
    rw [hp (z.1 - a.1)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
    · simp [fixedBoundaryPoint, fixedTau, cutThickness, hz']
  · refine ⟨z.2 - a.2, ?_⟩
    have hz' : z.1 + z.2 = a.1 + a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (z.2 - a.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨z.2 - a.2, ?_⟩
    have hz' : z.1 - z.2 = a.1 - a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (z.2 - a.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨a.2 - z.2, ?_⟩
    have hz' : -z.1 + z.2 = -a.1 + a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (a.2 - z.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
  · refine ⟨a.2 - z.2, ?_⟩
    have hz' : -z.1 - z.2 = -a.1 - a.2 + 1 := by
      norm_num [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] at hz
      omega
    rw [hp (a.2 - z.2)]
    apply Prod.ext
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]
      omega
    · simp [fixedBoundaryPoint, fixedTau, cutThickness]

private theorem fixed_boundary_point_add (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (hp : fixedBoundaryParam n a p) (j : ℤ) :
    (p j : Z2) = (p 0 : Z2) + j • fixedTau n := by
  rw [hp j, hp 0]
  simp [fixedBoundaryPoint]

private theorem fixed_boundary_norm_bound (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (hp : fixedBoundaryParam n a p) (j : ℤ) :
    ‖toPlane (p j : Z2)‖ ≤ ‖toPlane (p 0 : Z2)‖ + |(j : ℝ)| * ‖toPlane (fixedTau n)‖ := by
  rw [fixed_boundary_point_add n a p hp j, R418.toPlane_add, R418.toPlane_zsmul]
  calc
    ‖toPlane (p 0 : Z2) + (j : ℝ) • toPlane (fixedTau n)‖ ≤
        ‖toPlane (p 0 : Z2)‖ + ‖(j : ℝ) • toPlane (fixedTau n)‖ := norm_add_le _ _
    _ = ‖toPlane (p 0 : Z2)‖ + |(j : ℝ)| * ‖toPlane (fixedTau n)‖ := by
      rw [norm_smul, Real.norm_eq_abs]

private theorem fixed_exists_linearError_bound {f : ℤ → ℝ}
    (h : Tendsto (fun j => |f j| / |(j : ℝ)|) cofinite (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ K, 0 ≤ K ∧ ∀ j, |f j| ≤ η * |(j : ℝ)| + K := by
  have habs : Tendsto (fun j : ℤ => |(j : ℝ)|) cofinite atTop := by
    apply (tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
      Int.isClosedEmbedding_coe_real).congr'
    filter_upwards [] with j
    exact Real.norm_eq_abs (j : ℝ)
  have hev : ∀ᶠ j : ℤ in cofinite, |f j| / |(j : ℝ)| < η ∧ 0 < |(j : ℝ)| :=
    (h.eventually (gt_mem_nhds hη)).and (habs.eventually_gt_atTop 0)
  let F : Finset ℤ := (Filter.eventually_cofinite.1 hev).toFinset
  have hF : ∀ j, j ∉ F → |f j| / |(j : ℝ)| < η ∧ 0 < |(j : ℝ)| := by
    intro j hj
    simpa [F] using hj
  let K : ℝ := ∑ j ∈ F, |f j|
  refine ⟨K, ?_, fun j => ?_⟩
  · dsimp [K]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · by_cases hj : j ∈ F
    · have hsingle : |f j| ≤ K := by
        dsimp [K]
        exact Finset.single_le_sum (f := fun i : ℤ => |f i|)
          (fun _ _ => abs_nonneg _) hj
      have hηj : 0 ≤ η * |(j : ℝ)| := mul_nonneg hη.le (abs_nonneg _)
      linarith
    · obtain ⟨hsmall, hjpos⟩ := hF j hj
      have hsmall' : |f j| < η * |(j : ℝ)| := (div_lt_iff₀ hjpos).1 hsmall
      exact hsmall'.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end AhlbergHoffman.A2.PartA
