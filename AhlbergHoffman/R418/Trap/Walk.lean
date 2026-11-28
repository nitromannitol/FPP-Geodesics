/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Geometry
public import AhlbergHoffman.R418.Exist

/-!
# Finite geodesics from a root and the rooted path space

Pathwise facts for one configuration, used by the `trap` lemma:

* prefixes and suffixes of geodesic walks are geodesic (`isGeodesic_take`, `isGeodesic_drop`), and
  the passage time to a vertex of a geodesic walk is the sum of the weights along it
  (`passageTime_getVert`);
* with unique finite geodesics, a geodesic walk from `x` meeting a ray from `x` has followed it
  from the root (`walk_eq_ray_of_getVert_eq`): distinct rooted geodesics cannot separate and
  reunite;
* paths from `x` lie in the compact product `pathBox x` (`isCompact_pathBox`), and the cylinders
  `{f | ∀ i ≤ k, f i = h i}` are neighbourhoods (`agree_mem_nhds`); a limit of geodesic walks from
  `x` is a geodesic ray from `x` (`mem_rays_of_approx`).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.R418.Trap

open Exist (wt)

variable {ω : Config}

/-- Two paths agree up to index `k`. -/
def Agree (k : ℕ) (f g : ℕ → ℤ × ℤ) : Prop := ∀ i ≤ k, f i = g i

theorem Agree.symm {k : ℕ} {f g : ℕ → ℤ × ℤ} (h : Agree k f g) : Agree k g f :=
  fun i hi => (h i hi).symm

theorem Agree.mono {k l : ℕ} {f g : ℕ → ℤ × ℤ} (h : Agree k f g) (hlk : l ≤ k) : Agree l f g :=
  fun i hi => h i (hi.trans hlk)

/-! ### Costs along walks -/

theorem walkCost_eq_sum (ω : Config) : ∀ {u v : ℤ × ℤ} (p : grid.Walk u v),
    (walkCost ω p : ℝ) = ∑ k ∈ Finset.range p.length, wt ω (p.getVert k) (p.getVert (k + 1))
  | _, _, .nil => by simp [walkCost]
  | _, _, .cons h q => by
    rw [Glue.walkCost_cons, NNReal.coe_add, walkCost_eq_sum ω q, SimpleGraph.Walk.length_cons,
      Finset.sum_range_succ']
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    rw [add_comm]
    congr 1
    simp [wt, h]

theorem walkCost_take_add_drop (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) (n : ℕ) :
    walkCost ω (p.take n) + walkCost ω (p.drop n) = walkCost ω p := by
  rw [← Glue.walkCost_append, SimpleGraph.Walk.append_take_drop_eq]

theorem isGeodesic_take {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p) (n : ℕ) :
    IsGeodesic ω (p.take n) := by
  refine le_antisymm ?_ (Glue.passageTime_le ω _)
  by_contra hlt
  rw [not_le] at hlt
  have h1 := Glue.passageTime_le ω (p.drop n)
  have h2 := Shape.passageTime_triangle ω u (p.getVert n) v
  have h3 := walkCost_take_add_drop ω p n
  rw [hp] at h3
  have := add_lt_add_of_lt_of_le hlt h1
  rw [h3] at this
  exact absurd (h2.trans_lt this) (lt_irrefl _)

theorem isGeodesic_drop {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p) (n : ℕ) :
    IsGeodesic ω (p.drop n) := by
  refine le_antisymm ?_ (Glue.passageTime_le ω _)
  by_contra hlt
  rw [not_le] at hlt
  have h1 := Glue.passageTime_le ω (p.take n)
  have h2 := Shape.passageTime_triangle ω u (p.getVert n) v
  have h3 := walkCost_take_add_drop ω p n
  rw [hp] at h3
  have := add_lt_add_of_le_of_lt h1 hlt
  rw [h3] at this
  exact absurd (h2.trans_lt this) (lt_irrefl _)

/-- The passage time to a vertex of a geodesic walk is the cost along the walk. -/
theorem passageTime_getVert {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p) {j : ℕ}
    (hj : j ≤ p.length) : (passageTime ω u (p.getVert j) : ℝ) =
      ∑ k ∈ Finset.range j, wt ω (p.getVert k) (p.getVert (k + 1)) := by
  have h := isGeodesic_take hp j
  rw [IsGeodesic] at h
  rw [← h, walkCost_eq_sum, SimpleGraph.Walk.take_length, min_eq_left hj]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.take_getVert, min_eq_right hk.le,
    min_eq_right hk]

theorem getVert_rayPrefix (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1))) {m i : ℕ}
    (hi : i ≤ m) : (Glue.rayPrefix g hg m).getVert i = g i := by
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [Glue.length_rayPrefix]; exact hi)]
  simp [Glue.support_rayPrefix]

/-- A nearest-neighbour path whose prefixes from the root are geodesic is a geodesic ray. -/
theorem isRay_of_sums {h : ℕ → ℤ × ℤ} (hadj : ∀ k, grid.Adj (h k) (h (k + 1)))
    (hsum : ∀ m, (passageTime ω (h 0) (h m) : ℝ) =
      ∑ k ∈ Finset.range m, wt ω (h k) (h (k + 1))) : IsRay ω h := by
  rw [Exist.isRay_iff]
  refine ⟨hadj, fun i n => le_antisymm ?_ ?_⟩
  · have := Glue.passageTime_le ω (raySegment h hadj i n)
    have e := Exist.walkCost_raySegment ω h hadj i n
    have : (passageTime ω (h i) (h (i + n)) : ℝ) ≤ walkCost ω (raySegment h hadj i n) := by
      exact_mod_cast this
    rw [e] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    simp [wt, hadj (i + k)]
  · have h1 := hsum (i + n)
    have h2 := hsum i
    have h3 := Shape.passageTime_triangle ω (h 0) (h i) (h (i + n))
    have h3' : (passageTime ω (h 0) (h (i + n)) : ℝ) ≤
        passageTime ω (h 0) (h i) + passageTime ω (h i) (h (i + n)) := by exact_mod_cast h3
    rw [Finset.sum_range_add] at h1
    linarith

/-- **Rooted geodesics do not separate and reunite.** With unique finite geodesics, a geodesic walk
from `x` that visits a vertex of a geodesic ray from `x` has followed that ray from the root. -/
theorem walk_eq_ray_of_getVert_eq (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x z : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x)
    {j m : ℕ} (hj : j ≤ p.length) (h : p.getVert j = g m) :
    j = m ∧ ∀ i ≤ j, p.getVert i = g i := by
  obtain ⟨hg0, hadj, hgeo⟩ := hg
  set q := (p.take j).copy hg0.symm h
  have hq : IsGeodesic ω q := by
    have := isGeodesic_take hp j
    unfold IsGeodesic at this ⊢
    rw [Glue.walkCost_copy, this]
    simp only [hg0, h]
  have hr : IsGeodesic ω (Glue.rayPrefix g hadj m) := Glue.isGeodesic_rayPrefix hadj hgeo m
  have heq : q = Glue.rayPrefix g hadj m := (hu _ _).unique hq hr
  have hl := congrArg SimpleGraph.Walk.length heq
  simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, Glue.length_rayPrefix,
    min_eq_left hj] at hl
  refine ⟨hl, fun i hi => ?_⟩
  have hv := congrArg (fun r => SimpleGraph.Walk.getVert r i) heq
  simp only [q, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert, min_eq_right hi] at hv
  rw [hv, getVert_rayPrefix g hadj (hl ▸ hi)]

/-- The trapping rule for rays: once a ray from `x` is off two rays from `x`, it stays off them. -/
theorem ray_notMem_of_notMem (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x : ℤ × ℤ} {a b g : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hg : g ∈ rays ω x)
    {k : ℕ} (hk : g k ∉ range a ∪ range b) {j : ℕ} (hkj : k ≤ j) : g j ∉ range a ∪ range b := by
  rintro (⟨m, hm⟩ | ⟨m, hm⟩)
  · obtain ⟨-, h⟩ := Glue.treeLike_of_mem_rays hu hg ha j m hm.symm
    exact hk (Or.inl ⟨k, (h k hkj).symm⟩)
  · obtain ⟨-, h⟩ := Glue.treeLike_of_mem_rays hu hg hb j m hm.symm
    exact hk (Or.inr ⟨k, (h k hkj).symm⟩)

/-- The trapping rule for finite geodesics. -/
theorem walk_notMem_of_notMem (hu : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {x z : ℤ × ℤ} {p : grid.Walk x z} (hp : IsGeodesic ω p) {a b : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) {k : ℕ} (hk : p.getVert k ∉ range a ∪ range b)
    {j : ℕ} (hkj : k ≤ j) (hjl : j ≤ p.length) : p.getVert j ∉ range a ∪ range b := by
  rintro (⟨m, hm⟩ | ⟨m, hm⟩)
  · obtain ⟨-, h⟩ := walk_eq_ray_of_getVert_eq hu hp ha hjl hm.symm
    exact hk (Or.inl ⟨k, (h k hkj).symm⟩)
  · obtain ⟨-, h⟩ := walk_eq_ray_of_getVert_eq hu hp hb hjl hm.symm
    exact hk (Or.inr ⟨k, (h k hkj).symm⟩)

/-! ### The rooted path space -/

/-- Paths from `x` whose `i`-th vertex is within sup-distance `i` of `x`. -/
def pathBox (x : ℤ × ℤ) : Set (ℕ → ℤ × ℤ) :=
  Set.pi univ fun i => {y : ℤ × ℤ | |y.1 - x.1| ≤ i ∧ |y.2 - x.2| ≤ i}

theorem isCompact_pathBox (x : ℤ × ℤ) : IsCompact (pathBox x) := by
  refine isCompact_univ_pi fun i => ?_
  have : {y : ℤ × ℤ | |y.1 - x.1| ≤ i ∧ |y.2 - x.2| ≤ i} =
      Icc (x.1 - i) (x.1 + i) ×ˢ Icc (x.2 - i) (x.2 + i) := by
    ext y
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    omega
  rw [this]
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).isCompact

theorem mem_pathBox {x : ℤ × ℤ} {f : ℕ → ℤ × ℤ} (h0 : f 0 = x)
    (hstep : ∀ k, f (k + 1) = f k ∨ grid.Adj (f k) (f (k + 1))) : f ∈ pathBox x := by
  intro i _
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih (mem_univ _)
    rcases hstep i with h | h
    · rw [h]; exact ⟨by push_cast; omega, by push_cast; omega⟩
    · rw [Glue.grid_eq_squareLattice, Planar.squareLattice_adj_iff] at h
      show |(f (i + 1)).1 - x.1| ≤ ((i + 1 : ℕ) : ℤ) ∧ |(f (i + 1)).2 - x.2| ≤ ((i + 1 : ℕ) : ℤ)
      push_cast
      rw [abs_le] at ih1 ih2
      rw [abs_le, abs_le]
      omega

theorem getVert_mem_pathBox {x z : ℤ × ℤ} (p : grid.Walk x z) :
    (fun i => p.getVert i) ∈ pathBox x := by
  refine mem_pathBox p.getVert_zero fun k => ?_
  by_cases hk : k < p.length
  · exact Or.inr (p.adj_getVert_succ hk)
  · left
    rw [SimpleGraph.Walk.getVert_of_length_le _ (by omega),
      SimpleGraph.Walk.getVert_of_length_le _ (by omega)]

theorem mem_pathBox_of_mem_rays {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    g ∈ pathBox x :=
  mem_pathBox hg.1 fun k => Or.inr (hg.2.1 k)

/-- The cylinders are neighbourhoods. -/
theorem agree_mem_nhds (h : ℕ → ℤ × ℤ) (k : ℕ) : {f | Agree k f h} ∈ 𝓝 h := by
  have : {f : ℕ → ℤ × ℤ | Agree k f h} = ⋂ i ∈ Finset.range (k + 1), {f | f i = h i} := by
    ext f
    simp only [Agree, mem_ofPred_eq, mem_iInter, Finset.mem_range]
    exact ⟨fun hf i hi => hf i (by omega), fun hf i hi => hf i (by omega)⟩
  rw [this, Filter.biInter_finset_mem]
  intro i _
  exact (continuous_apply i).continuousAt.preimage_mem_nhds
    ((isOpen_discrete ({h i} : Set (ℤ × ℤ))).mem_nhds rfl)

/-- A cluster point of a family of paths is approximated on every cylinder. -/
theorem frequently_agree_of_mapClusterPt {ι : Type*} {l : Filter ι} {φ : ι → ℕ → ℤ × ℤ}
    {h : ℕ → ℤ × ℤ} (hc : MapClusterPt h l φ) (k : ℕ) : ∃ᶠ i in l, Agree k (φ i) h :=
  (mapClusterPt_iff_frequently.1 hc) _ (agree_mem_nhds h k)

/-- **Limits of geodesic walks are geodesic rays.** -/
theorem mem_rays_of_approx {x : ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (happrox : ∀ k, ∃ (z : ℤ × ℤ) (p : grid.Walk x z), IsGeodesic ω p ∧ k ≤ p.length ∧
      ∀ i ≤ k, p.getVert i = h i) : h ∈ rays ω x := by
  have h0 : h 0 = x := by
    obtain ⟨z, p, -, -, hp⟩ := happrox 0
    rw [← hp 0 le_rfl, SimpleGraph.Walk.getVert_zero]
  have hadj : ∀ k, grid.Adj (h k) (h (k + 1)) := by
    intro k
    obtain ⟨z, p, -, hl, hp⟩ := happrox (k + 1)
    rw [← hp k (by omega), ← hp (k + 1) le_rfl]
    exact p.adj_getVert_succ (by omega)
  refine ⟨h0, isRay_of_sums hadj fun m => ?_⟩
  obtain ⟨z, p, hp, hl, hph⟩ := happrox m
  have := passageTime_getVert hp hl
  rw [hph m le_rfl] at this
  rw [h0, this]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hph k hk.le, hph (k + 1) hk]

/-- Limits of rays from `x` are rays from `x`. -/
theorem mem_rays_of_approx_rays {x : ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (happrox : ∀ k, ∃ g ∈ rays ω x, Agree k g h) : h ∈ rays ω x := by
  refine mem_rays_of_approx fun k => ?_
  obtain ⟨g, hg, hgh⟩ := happrox k
  obtain ⟨hg0, hadj, hgeo⟩ := hg
  refine ⟨g k, (Glue.rayPrefix g hadj k).copy hg0 rfl, ?_, ?_, fun i hi => ?_⟩
  · unfold IsGeodesic
    rw [Glue.walkCost_copy]
    have := Glue.isGeodesic_rayPrefix hadj hgeo k
    rw [this, hg0]
  · simp [Glue.length_rayPrefix]
  · rw [SimpleGraph.Walk.getVert_copy, getVert_rayPrefix g hadj hi, hgh i hi]

/-- The prefix of a ray, as a geodesic walk from its root. -/
theorem exists_walk_of_ray {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (k : ℕ) :
    ∃ p : grid.Walk x (g k), IsGeodesic ω p ∧ p.length = k ∧ ∀ i ≤ k, p.getVert i = g i := by
  obtain ⟨hg0, hadj, hgeo⟩ := hg
  refine ⟨(Glue.rayPrefix g hadj k).copy hg0 rfl, ?_, ?_, fun i hi => ?_⟩
  · unfold IsGeodesic
    rw [Glue.walkCost_copy]
    have := Glue.isGeodesic_rayPrefix hadj hgeo k
    rw [this, hg0]
  · simp [Glue.length_rayPrefix]
  · rw [SimpleGraph.Walk.getVert_copy, getVert_rayPrefix g hadj hi]

end AhlbergHoffman.R418.Trap
