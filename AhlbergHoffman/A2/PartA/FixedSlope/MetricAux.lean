/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.BasicAux
import AhlbergHoffman.A2.Shape.GeodesicsAux
import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Restricted passage times in a fixed half-plane

For each of the eight axial and diagonal normals, the induced half-plane graph is connected. On a
metric configuration its restricted passage time is finite, is attained by a simple path, and its
minimizer is unique under the no-ties condition. Restricted passage times are measurable and have
finite sublevel sets.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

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
        rcases hz₂ with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ <;> omega
      · rw [h]
        simp
      · rw [h] at h₂ ⊢
        rcases hz₂ with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ <;> omega
    have heq : n.1 * z.1 = n.1 * w.1 := by rw [hz₁]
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

private theorem list_sublist_sum_lt_sum_of_ne {p q : List ℝ≥0} (h : p.Sublist q)
    (hne : p ≠ q) (hpos : ∀ x ∈ q, 0 < x) : p.sum < q.sum := by
  revert p h hne hpos
  induction q with
  | nil =>
      intro p h hne hpos
      cases h
      exact (hne rfl).elim
  | cons a q ih =>
      intro p h hne hpos
      cases h with
      | cons a h =>
          have hle : p.sum ≤ q.sum := h.sum_le_sum (fun x hx =>
            (hpos x (List.mem_cons_of_mem a hx)).le)
          have ha : 0 < a := hpos a (by simp)
          rw [List.sum_cons]
          exact lt_of_le_of_lt hle (lt_add_of_pos_left _ ha)
      | cons_cons b h =>
          rename_i p'
          have hne' : p' ≠ q := by
            intro heq
            apply hne
            simp [heq]
          have hpos' : ∀ x ∈ q, 0 < x := by
            intro x hx
            exact hpos x (List.mem_cons_of_mem a hx)
          simpa only [List.sum_cons, add_comm] using add_lt_add_left (ih h hne' hpos') a

private theorem fixed_walkCost_bypass_lt {ω : Config} (hω : IsMetricConfig ω)
    {u v : Z2} (p : grid.Walk u v) (hp : ¬ p.IsPath) :
    walkCost ω p.bypass < walkCost ω p := by
  unfold walkCost
  apply list_sublist_sum_lt_sum_of_ne (p.darts_bypass_sublist_darts.map _)
  · intro heq
    have hlt : p.bypass.length < p.length := by
      by_contra hnlt
      have hle := p.length_bypass_le_length
      have hlen : p.bypass.length = p.length := by omega
      have hsupport : p.bypass.support = p.support :=
        p.support_bypass_sublist_support.eq_of_length_le (by
          rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support]
          omega)
      exact hp (SimpleGraph.Walk.bypass_eq_self_iff_isPath.mp
        (SimpleGraph.Walk.ext_support hsupport))
    have hlen := congrArg List.length heq
    have hlen' : p.bypass.length = p.length := by
      simpa only [List.length_map, SimpleGraph.Walk.length_darts] using hlen
    omega
  · intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨d, -, rfl⟩ := ht
    exact hω.1 ⟨d.edge, d.edge_mem⟩

private theorem fixed_restricted_exists_minimizer {ω : Config} (hω : IsMetricConfig ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (x y : fixedHalfPlane n a) :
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
  have htime : (walkCost ω q : ℝ≥0∞) = fixedRestrictedTime ω (fixedHalfPlane n a) x y := by
    apply le_antisymm
    · change (walkCost ω q : ℝ≥0∞) ≤
        ⨅ r : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a}, (walkCost ω r.1 : ℝ≥0∞)
      apply le_iInf
      intro r
      exact ENNReal.coe_le_coe.mpr (hglobal r.1 r.2)
    · change (⨅ r : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a}, (walkCost ω r.1 : ℝ≥0∞)) ≤
        (walkCost ω q : ℝ≥0∞)
      exact iInf_le
        (fun r : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a} => (walkCost ω r.1 : ℝ≥0∞))
        (⟨q, hqH⟩ : {r : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ r.support, z ∈ fixedHalfPlane n a})
  exact ⟨q, hqH, htime⟩

private theorem fixed_restricted_existsUnique_minimizer {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    (x y : fixedHalfPlane n a) :
    ∃! q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω (fixedHalfPlane n a) q := by
  obtain ⟨p, hp⟩ := fixed_restricted_exists_minimizer hω n hn a x y
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hpath (r : grid.Walk (x : Z2) (y : Z2))
      (hr : fixedMinimizes ω (fixedHalfPlane n a) r) : r.IsPath := by
    by_contra hrpath
    have hrbypassH : ∀ z ∈ r.bypass.support, z ∈ fixedHalfPlane n a := by
      intro z hz
      exact hr.1 z (SimpleGraph.Walk.support_bypass_subset_support r hz)
    have hle : (walkCost ω r : ℝ≥0∞) ≤ (walkCost ω r.bypass : ℝ≥0∞) := by
      rw [hr.2]
      exact iInf_le
        (fun s : {s : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ s.support, z ∈ fixedHalfPlane n a} => (walkCost ω s.1 : ℝ≥0∞))
        (⟨r.bypass, hrbypassH⟩ : {s : grid.Walk (x : Z2) (y : Z2) //
          ∀ z ∈ s.support, z ∈ fixedHalfPlane n a})
    have hle' : walkCost ω r ≤ walkCost ω r.bypass := ENNReal.coe_le_coe.mp hle
    exact (not_lt_of_ge hle') (fixed_walkCost_bypass_lt hω r hrpath)
  have hpPath := hpath p hp
  have hqPath := hpath q hq
  have hcost : walkCost ω p = walkCost ω q := by
    exact_mod_cast hp.2.trans hq.2.symm
  exact (hties (x : Z2) (y : Z2) p q hpPath hqPath hcost).symm

theorem fixed_restricted_metric
    {ω : Config} (hω : IsMetricConfig ω) (hties : fixedNoTies ω)
    (n : Z2) (hn : n ∈ eightNormals) (a : Z2) :
    (∀ x y : fixedHalfPlane n a, fixedRestrictedTime ω (fixedHalfPlane n a) x y ≠ ⊤) ∧
    (∀ x y : fixedHalfPlane n a,
      ∃! q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω (fixedHalfPlane n a) q) ∧
    (∀ x y : fixedHalfPlane n a,
      Measurable (fun ω' => fixedRestrictedTime ω' (fixedHalfPlane n a) x y)) ∧
    ∀ (x : fixedHalfPlane n a) (C : ℝ),
      {y : fixedHalfPlane n a |
        (fixedRestrictedTime ω (fixedHalfPlane n a) x y).toReal ≤ C}.Finite := by
  classical
  have hfinite (x y : fixedHalfPlane n a) :
      fixedRestrictedTime ω (fixedHalfPlane n a) x y ≠ ⊤ := by
    obtain ⟨q, hq⟩ := fixed_restricted_exists_minimizer hω n hn a x y
    rw [← hq.2]
    simp
  have hunique (x y : fixedHalfPlane n a) :=
    fixed_restricted_existsUnique_minimizer hω hties n hn a x y
  have hmeas (x y : fixedHalfPlane n a) :
      Measurable (fun ω' => fixedRestrictedTime ω' (fixedHalfPlane n a) x y) := by
    change Measurable (fun ω' =>
      ⨅ q : {q : grid.Walk (x : Z2) (y : Z2) //
        ∀ z ∈ q.support, z ∈ fixedHalfPlane n a}, (walkCost ω' q.1 : ℝ≥0∞))
    apply Measurable.iInf
    intro q
    exact Measurable.coe_nnreal_ennreal (AhlbergHoffman.Shape.measurable_walkCost q.1)
  have hsublevel (x : fixedHalfPlane n a) (C : ℝ) :
      {y : fixedHalfPlane n a |
        (fixedRestrictedTime ω (fixedHalfPlane n a) x y).toReal ≤ C}.Finite := by
    let B : Set Z2 := {z | (passageTime ω (x : Z2) z : ℝ) ≤ C}
    have hB : B.Finite := hω.2.1 (x : Z2) C
    have hpre : {y : fixedHalfPlane n a | (y : Z2) ∈ B}.Finite :=
      hB.preimage (fun y hy y' hy' hEq => Subtype.ext hEq)
    apply hpre.subset
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    dsimp [B]
    have hdist : (passageTime ω (x : Z2) (y : Z2) : ℝ≥0∞) ≤
        fixedRestrictedTime ω (fixedHalfPlane n a) x y := by
      apply le_iInf
      intro q
      exact ENNReal.coe_le_coe.mpr (Glue.passageTime_le ω q.1)
    have hreal := ENNReal.toReal_mono (hfinite x y) hdist
    have hreal' : (passageTime ω (x : Z2) (y : Z2) : ℝ) ≤
        (fixedRestrictedTime ω (fixedHalfPlane n a) x y).toReal := by
      simpa using hreal
    exact hreal'.trans hy
  exact ⟨fun x y => hfinite x y, fun x y => hunique x y,
    fun x y => hmeas x y, hsublevel⟩

end AhlbergHoffman.A2.PartA
