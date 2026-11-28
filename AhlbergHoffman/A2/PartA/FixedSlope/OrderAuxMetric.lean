/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.MetricAux
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.A2.PartA.NonAlternationAuxPaths

/-! # Restricted distance inequalities and intersections of restricted rays -/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixedRestrictedTime_le_walkCost {ω : Config} {H : Set Z2} {x y : H}
    (q : grid.Walk (x : Z2) (y : Z2)) (hq : ∀ z ∈ q.support, z ∈ H) :
    fixedRestrictedTime ω H x y ≤ (walkCost ω q : ℝ≥0∞) := by
  unfold fixedRestrictedTime
  exact iInf_le _ (⟨q, hq⟩ :
    {q : grid.Walk (x : Z2) (y : Z2) // ∀ z ∈ q.support, z ∈ H})

theorem fixedRestrictedTime_triangle {ω : Config} {H : Set Z2} (x y z : H) :
    fixedRestrictedTime ω H x z ≤ fixedRestrictedTime ω H x y +
      fixedRestrictedTime ω H y z := by
  unfold fixedRestrictedTime
  apply ENNReal.le_iInf_add_iInf
  intro p q
  have h := fixedRestrictedTime_le_walkCost (ω := ω) (H := H) (p.1.append q.1)
    (fun w hw => ((SimpleGraph.Walk.mem_support_append_iff _ _).mp hw).elim
      (p.2 w) (q.2 w))
  simpa only [fixedRestrictedTime, Glue.walkCost_append, ENNReal.coe_add] using h

theorem fixedRestrictedTime_self (ω : Config) {H : Set Z2} (x : H) :
    fixedRestrictedTime ω H x x = 0 := by
  apply le_antisymm _ (zero_le)
  have h := fixedRestrictedTime_le_walkCost (ω := ω) (H := H)
    (SimpleGraph.Walk.nil : grid.Walk (x : Z2) (x : Z2))
    (by intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ x.property)
  simpa only [walkCost, SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil,
    ENNReal.coe_zero] using h

theorem fixedMinimizes_add_of_mem_support {ω : Config} {H : Set Z2} {x y : H}
    {q : grid.Walk (x : Z2) (y : Z2)} (hq : fixedMinimizes ω H q)
    {w : H} (hw : (w : Z2) ∈ q.support) :
    fixedRestrictedTime ω H x w + fixedRestrictedTime ω H w y =
      fixedRestrictedTime ω H x y := by
  apply le_antisymm _ (fixedRestrictedTime_triangle x w y)
  obtain ⟨k, hk, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
  have ht := fixedRestrictedTime_le_walkCost (ω := ω) (H := H)
    ((q.take k).copy rfl hk)
    (fun z hz => hq.1 z (by
      simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_take] at hz
      exact List.mem_of_mem_take hz))
  have hd := fixedRestrictedTime_le_walkCost (ω := ω) (H := H)
    ((q.drop k).copy hk rfl)
    (fun z hz => hq.1 z (by
      simp only [SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
      exact List.mem_of_mem_drop hz))
  simpa only [Glue.walkCost_copy, ← ENNReal.coe_add,
    R418.Trap.walkCost_take_add_drop, hq.2] using add_le_add ht hd

theorem fixedMinimizes_sub_le_of_mem_support {ω : Config} {H : Set Z2}
    (hfin : ∀ x y : H, fixedRestrictedTime ω H x y ≠ ⊤) {x y z w : H}
    {q : grid.Walk (x : Z2) (z : Z2)} (hq : fixedMinimizes ω H q)
    (hw : (w : Z2) ∈ q.support) :
    (fixedRestrictedTime ω H x w).toReal - (fixedRestrictedTime ω H y w).toReal ≤
      (fixedRestrictedTime ω H x z).toReal - (fixedRestrictedTime ω H y z).toReal := by
  have he := fixedMinimizes_add_of_mem_support hq hw
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at he'
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin y w, hfin w z⟩)
    (fixedRestrictedTime_triangle (ω := ω) y w z)
  rw [ENNReal.toReal_add (hfin _ _) (hfin _ _)] at ht
  linarith only [he', ht]

theorem fixed_restrictedRay_prefix {ω : Config} {H : Set Z2} {g : ℕ → H}
    (hg : fixedRestrictedRay ω H g) (k : ℕ) :
    ∃ q : grid.Walk (g 0 : Z2) (g k : Z2), fixedMinimizes ω H q ∧
      q.support = (List.range (k + 1)).map (fixedUnderlying g) ∧ q.length = k := by
  obtain ⟨hadj, hmin⟩ := hg
  refine ⟨Glue.rayPrefix (fixedUnderlying g) hadj k, ⟨?_, ?_⟩,
    Glue.support_rayPrefix _ _ _, Glue.length_rayPrefix _ _ _⟩
  · intro z hz
    rw [Glue.support_rayPrefix, List.mem_map] at hz
    obtain ⟨j, _, rfl⟩ := hz
    exact (g j).property
  · simpa only [Glue.rayPrefix, Glue.walkCost_copy, Nat.zero_add] using hmin 0 k

theorem fixed_restrictedRay_suffix {ω : Config} {H : Set Z2} {g : ℕ → H}
    (hg : fixedRestrictedRay ω H g) (k : ℕ) :
    fixedRestrictedRay ω H (fun j => g (k + j)) := by
  obtain ⟨hadj, hmin⟩ := hg
  refine ⟨fun j => by simpa only [Nat.add_assoc] using hadj (k + j), ?_⟩
  intro i l
  have hseg : raySegment (fixedUnderlying (fun j => g (k + j)))
      (fun j => by simpa only [Nat.add_assoc] using hadj (k + j)) i l =
      (raySegment (fixedUnderlying g) hadj (k + i) l).copy rfl
        (congrArg (fun t => (g t : Z2)) (Nat.add_assoc k i l)) := by
    apply SimpleGraph.Walk.ext_support
    simp only [SimpleGraph.Walk.support_copy, Glue.support_raySegment,
      fixedUnderlying, Nat.add_assoc]
  rw [hseg, Glue.walkCost_copy]
  simpa only [Nat.add_assoc] using hmin (k + i) l

theorem fixed_restrictedRay_treeLike {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {g h : ℕ → fixedHalfPlane n a}
    (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    (hh : fixedRestrictedRay ω (fixedHalfPlane n a) h) (h0 : g 0 = h 0) :
    Planar.TreeLike (fixedUnderlying g) (fixedUnderlying h) := by
  intro i j hij
  obtain ⟨p, hp, hps, hpl⟩ := fixed_restrictedRay_prefix hg i
  obtain ⟨q, hq, hqs, hql⟩ := fixed_restrictedRay_prefix hh j
  have hq' : fixedMinimizes ω (fixedHalfPlane n a)
      (q.copy (congrArg Subtype.val h0.symm) hij.symm) := by
    constructor
    · simpa only [SimpleGraph.Walk.support_copy] using hq.1
    · rw [Glue.walkCost_copy, hq.2, h0, Subtype.ext hij]
  have he := ((fixed_restricted_metric hω hties n hn a).2.1 (g 0) (g i)).unique hp hq'
  have hl := congrArg SimpleGraph.Walk.length he
  rw [SimpleGraph.Walk.length_copy, hpl, hql] at hl
  refine ⟨hl, ?_⟩
  intro k hk
  have hs := congrArg SimpleGraph.Walk.support he
  rw [SimpleGraph.Walk.support_copy, hps, hqs, ← hl] at hs
  have helem := congrArg (fun l => l[k]?) hs
  simpa only [List.getElem?_map, List.getElem?_range (by omega : k < i + 1),
    Option.map_some, Option.some.injEq] using helem

theorem fixed_restrictedRay_disjoint_tails {ω : Config} (hω : IsMetricConfig ω)
    (hties : fixedNoTies ω) (n : Z2) (hn : n ∈ eightNormals) (a : Z2)
    {g h : ℕ → fixedHalfPlane n a}
    (hg : fixedRestrictedRay ω (fixedHalfPlane n a) g)
    (hh : fixedRestrictedRay ω (fixedHalfPlane n a) h)
    (hnc : ¬ Coalesce (fixedUnderlying g) (fixedUnderlying h)) :
    ∃ K, ∀ i j, K ≤ i → K ≤ j → (g i : Z2) ≠ (h j : Z2) := by
  classical
  by_cases hm : ∃ i j, (g i : Z2) = (h j : Z2)
  · obtain ⟨i, j, hij⟩ := hm
    have ht := fixed_restrictedRay_treeLike hω hties n hn a
      (fixed_restrictedRay_suffix hg i) (fixed_restrictedRay_suffix hh j) (Subtype.ext hij)
    obtain ⟨d, hd⟩ : ∃ d, (g (i + d) : Z2) ≠ (h (j + d) : Z2) :=
      not_forall.mp (fun he => hnc ⟨i, j, he⟩)
    refine ⟨i + j + d, fun k l hk hl he => ?_⟩
    have he' : (g (i + (k - i)) : Z2) = (h (j + (l - j)) : Z2) := by
      simpa only [Nat.add_sub_of_le (by omega : i ≤ k),
        Nat.add_sub_of_le (by omega : j ≤ l)] using he
    exact hd ((ht (k - i) (l - j) he').2 d (by omega))
  · exact ⟨0, fun i j _ _ he => hm ⟨i, j, he⟩⟩

theorem fixedRestrictedLimits_eq_of_coalesce {ω : Config} {H : Set Z2}
    {g h : ℕ → H} {Bg Bh : H → H → ℝ}
    (hBg : fixedRestrictedLimits ω H g Bg) (hBh : fixedRestrictedLimits ω H h Bh)
    (hc : Coalesce (fixedUnderlying g) (fixedUnderlying h)) : Bg = Bh := by
  obtain ⟨i, j, hij⟩ := hc
  funext x y
  have hg := (hBg x y).comp (tendsto_add_atTop_nat i)
  have hh := (hBh x y).comp (tendsto_add_atTop_nat j)
  simp only [Function.comp_def, Nat.add_comm _ i] at hg
  simp only [Function.comp_def, Nat.add_comm _ j] at hh
  have he : (fun k => (fixedRestrictedTime ω H x (g (i + k))).toReal -
      (fixedRestrictedTime ω H y (g (i + k))).toReal) =
      (fun k => (fixedRestrictedTime ω H x (h (j + k))).toReal -
      (fixedRestrictedTime ω H y (h (j + k))).toReal) := by
    funext k
    rw [show g (i + k) = h (j + k) from Subtype.ext (hij k)]
  exact tendsto_nhds_unique hg (he ▸ hh)

end AhlbergHoffman.A2.PartA
