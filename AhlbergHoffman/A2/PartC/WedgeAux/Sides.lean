/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.PartC.WedgeAux.LineSides
public import AhlbergHoffman.A2.PartC.WedgeAux.Closure

/-! # Sides of a line of rays and the associated wedge -/

@[expose] public section

open AhlbergHoffman.Planar
open Filter
open Set

namespace AhlbergHoffman.A2.PartC

private theorem isRightOf_iff_local_turn {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hne : a ≠ b) (hline : IsLine squareLattice (lineOfRays a b)) {n : ℤ} {y : ℤ × ℤ}
    (hy : squareLattice.Adj (lineOfRays a b n) y)
    (hyline : y ∉ Set.range (lineOfRays a b)) :
    IsRightOf (lineOfRays a b) y ↔
      CcwSBtw (lineOfRays a b (n - 1) - lineOfRays a b n) (y - lineOfRays a b n)
        (lineOfRays a b (n + 1) - lineOfRays a b n) := by
  constructor
  · intro hright
    rcases isLeftNeighbor_or_isRightNeighbor hline hy hyline with hleft | hright'
    · exact False.elim (not_isLeftOf_and_isRightOf_lineOfRays hω ha hb hne y
        ⟨hleft.isLeftOf, hright⟩)
    · exact hright'.2.2
  · intro hturn
    exact IsRightNeighbor.isRightOf ⟨hy, hyline, hturn⟩

theorem treeSBtw_iff_isRightOf_lineOfRays {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp g : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hg : g ∈ rays ω x)
    (hne : Rm ≠ Rp) {n : ℕ} (hn : g n ∉ Set.range Rm ∪ Set.range Rp) :
    TreeSBtw Rm g Rp ↔ IsRightOf (lineOfRays Rm Rp) (g n) := by
  have hRmRay := Glue.isRay_planar hω.1 hRm.2
  have hRpRay := Glue.isRay_planar hω.1 hRp.2
  have hgRay := Glue.isRay_planar hω.1 hg.2
  have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
  have hg0 : g 0 = Rm 0 := hg.1.trans hRm.1.symm
  have hRmRpTree := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
  have hRmGTree := Glue.treeLike_of_mem_rays hω.2.2 hRm hg
  have hGRpTree := Glue.treeLike_of_mem_rays hω.2.2 hg hRp
  have hline : IsLine squareLattice (lineOfRays Rm Rp) :=
    isLine_lineOfRays hRmRay hRpRay h0 hRmRpTree hne
  have hna : g n ∉ Set.range Rm := fun hz => hn (Or.inl hz)
  have hnb : g n ∉ Set.range Rp := fun hz => hn (Or.inr hz)
  have hag : Rm ≠ g := fun e => hna ⟨n, by rw [e]⟩
  have hgb : g ≠ Rp := fun e => hnb ⟨n, by rw [e]⟩
  have sag := splitIndex_spec (hRm.1.trans hg.1.symm) hag
  have sgb := splitIndex_spec (hg.1.trans hRp.1.symm) hgb
  have hnag : splitIndex Rm g < n := by
    by_contra h
    simp only [not_lt] at h
    exact hna ⟨n, sag.1 n h⟩
  have hngb : splitIndex g Rp < n := by
    by_contra h
    simp only [not_lt] at h
    exact hnb ⟨n, (sgb.1 n h).symm⟩
  have hnegative : ∀ m : ℕ, lineOfRays Rm Rp (-(m : ℤ)) =
      Rm (splitIndex Rm Rp + m) := lineOfRays_neg' h0 hne
  have hpositive : ∀ m : ℕ, lineOfRays Rm Rp (m : ℤ) =
      Rp (splitIndex Rm Rp + m) := lineOfRays_natCast Rm Rp
  have hstem : ∀ k, k < splitIndex Rm Rp → Rm k ∉ Set.range (lineOfRays Rm Rp) := by
    intro k hk hz
    rcases mem_range_lineOfRays hz with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · have : k = i := (Glue.isRay_planar hω.1 hRm.2).injective he
      omega
    · obtain ⟨e, hpref⟩ := hRmRpTree k i he
      omega
  have hoff : ∀ k, splitIndex Rm g < k → splitIndex g Rp < k → k ≤ n →
      g k ∉ Set.range (lineOfRays Rm Rp) := by
    intro k hkg hkp hkn hz
    rcases mem_range_lineOfRays hz with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · obtain ⟨rfl, hpre⟩ := hRmGTree i k he.symm
      have hsplit := (splitIndex_spec (hRm.1.trans hg.1.symm) hag).2
      exact hsplit (hpre (splitIndex Rm g + 1) (by omega))
    · obtain ⟨rfl, hpre⟩ := hGRpTree k i he
      have hsplit := (splitIndex_spec (hg.1.trans hRp.1.symm) hgb).2
      exact hsplit (hpre (splitIndex g Rp + 1) (by omega))
  refine treeSBtw_iff_of_turns hRmRay hgRay hRpRay hg0 h0.symm hne
    hag hgb
    (IsRightOf (lineOfRays Rm Rp)) (Set.range (lineOfRays Rm Rp))
    (fun u v p hp => isRightOf_iff_of_walk p hp) (K := n) ?_ ?_ ?_ hstem
    hnag.le hngb.le hnag hngb hoff
  · intro k hk hkK y hy hyline
    let j := k - splitIndex Rm Rp
    have hj : 1 ≤ j := by dsimp [j]; omega
    have e0 : lineOfRays Rm Rp (-(j : ℤ)) = Rm k := by
      rw [hnegative]; dsimp [j]; congr 1; omega
    have eprev : lineOfRays Rm Rp (-(j : ℤ) + 1) = Rm (k - 1) := by
      have ej : (-(j : ℤ) + 1) = -((j - 1 : ℕ) : ℤ) := by dsimp [j]; omega
      rw [ej, hnegative]
      dsimp [j]
      congr 1; omega
    have enext : lineOfRays Rm Rp (-(j : ℤ) - 1) = Rm (k + 1) := by
      have ej : (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := by dsimp [j]; omega
      rw [ej, hnegative]
      dsimp [j]
      congr 1; omega
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (isRightOf_iff_local_turn hω hRm hRp hne hline hy hyline)
  · intro k hk hkK y hy hyline
    let j := k - splitIndex Rm Rp
    have e0 : lineOfRays Rm Rp (j : ℤ) = Rp k := by
      rw [hpositive]; dsimp [j]; congr 1; omega
    have eprev : lineOfRays Rm Rp ((j : ℤ) - 1) = Rp (k - 1) := by
      have ej : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by dsimp [j]; omega
      rw [ej, hpositive]
      apply congrArg Rp
      dsimp [j]
      omega
    have enext : lineOfRays Rm Rp ((j : ℤ) + 1) = Rp (k + 1) := by
      have ej : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
      rw [ej, hpositive]
      apply congrArg Rp
      dsimp [j]
      omega
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (isRightOf_iff_local_turn hω hRm hRp hne hline hy hyline)
  · intro y hy hyline
    have e0 : lineOfRays Rm Rp 0 = Rm (splitIndex Rm Rp) := by
      simpa using hnegative 0
    have eprev : lineOfRays Rm Rp (0 - 1) = Rm (splitIndex Rm Rp + 1) := by
      simpa using hnegative 1
    have enext : lineOfRays Rm Rp (0 + 1) = Rp (splitIndex Rm Rp + 1) := by
      simpa using hpositive 1
    rw [← e0] at hy
    simpa only [e0, eprev, enext] using
      (isRightOf_iff_local_turn hω hRm hRp hne hline hy hyline)

private def nearCoordinate (z a : ℤ) (δ : ℝ) : ℝ :=
  if a = z then (z : ℝ) + δ else (z : ℝ) + 1 - δ

private theorem nearCoordinate_mem_Ioo {z a : ℤ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : a = z ∨ a = z + 1) :
    (z : ℝ) < nearCoordinate z a δ ∧ nearCoordinate z a δ < z + 1 := by
  rcases ha with rfl | h
  · simp only [nearCoordinate, ↓reduceIte]
    constructor <;> linarith
  · have hne : a ≠ z := by omega
    simp only [nearCoordinate, hne, ↓reduceIte]
    constructor <;> linarith

private theorem nearCoordinate_dist (z a : ℤ) {δ : ℝ} (ha : a = z ∨ a = z + 1) :
    |nearCoordinate z a δ - a| = |δ| := by
  rcases ha with rfl | h
  · simp [nearCoordinate]
  · have hne : a ≠ z := by omega
    simp [nearCoordinate, h]

private theorem toPlane_mem_closure_openSquare_of_corner {z a : ℤ × ℤ}
    (h0 : a.1 = z.1 ∨ a.1 = z.1 + 1) (h1 : a.2 = z.2 ∨ a.2 = z.2 + 1) :
    toPlane a ∈ closure (openSquare z) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε 1 / 4
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; have := min_le_right ε 1; linarith
  have hδε : 2 * δ < ε := by dsimp [δ]; nlinarith [min_le_left ε 1, hε]
  let p : Plane := !₂[nearCoordinate z.1 a.1 δ, nearCoordinate z.2 a.2 δ]
  have hp : p ∈ openSquare z := by
    simp only [openSquare, Set.mem_ofPred_eq, p]
    exact ⟨(nearCoordinate_mem_Ioo hδ0 hδ1 h0).1,
      (nearCoordinate_mem_Ioo hδ0 hδ1 h0).2,
      (nearCoordinate_mem_Ioo hδ0 hδ1 h1).1,
      (nearCoordinate_mem_Ioo hδ0 hδ1 h1).2⟩
  have hdist : dist (toPlane a) p ≤ 2 * δ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hcoord0 := nearCoordinate_dist z.1 a.1 (δ := δ) h0
    have hcoord1 := nearCoordinate_dist z.2 a.2 (δ := δ) h1
    have hcoord0' : dist (a.1 : ℝ) (nearCoordinate z.1 a.1 δ) = δ := by
      rw [Real.dist_eq, abs_sub_comm, hcoord0, abs_of_pos hδ0]
    have hcoord1' : dist (a.2 : ℝ) (nearCoordinate z.2 a.2 δ) = δ := by
      rw [Real.dist_eq, abs_sub_comm, hcoord1, abs_of_pos hδ0]
    have ha0 : (toPlane a).ofLp 0 = a.1 := by simp [toPlane]
    have ha1 : (toPlane a).ofLp 1 = a.2 := by simp [toPlane]
    have hp0 : p.ofLp 0 = nearCoordinate z.1 a.1 δ := by simp [p]
    have hp1 : p.ofLp 1 = nearCoordinate z.2 a.2 δ := by simp [p]
    rw [ha0, ha1, hp0, hp1, hcoord0', hcoord1']
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · linarith only [sq_nonneg δ]
  exact ⟨p, hp, hdist.trans_lt hδε⟩

private theorem affineCombination_pos {x y s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < x + s * (y - x) := by
  by_cases hs : s = 0
  · simpa [hs] using hx
  by_cases hs' : s = 1
  · simpa [hs'] using hy
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
  have hslt : s < 1 := lt_of_le_of_ne hs1 (by simpa [eq_comm] using hs')
  have h1pos : 0 < 1 - s := by linarith
  have heq : x + s * (y - x) = (1 - s) * x + s * y := by ring
  rw [heq]
  positivity

private theorem affineCombination_mem_Ioo {l u x y s : ℝ} (hx0 : l < x) (hx1 : x < u)
    (hy0 : l < y) (hy1 : y < u) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    l < x + s * (y - x) ∧ x + s * (y - x) < u := by
  have hlo := affineCombination_pos (sub_pos.mpr hx0) (sub_pos.mpr hy0) hs0 hs1
  have hup := affineCombination_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1) hs0 hs1
  constructor
  · have heq : x + s * (y - x) - l = (x - l) + s * ((y - l) - (x - l)) := by ring
    rw [← sub_pos] at hlo
    nlinarith
  · have heq : u - (x + s * (y - x)) = (u - x) + s * ((u - y) - (u - x)) := by ring
    rw [← sub_pos] at hup
    nlinarith

private theorem convex_openSquare (z : ℤ × ℤ) : Convex ℝ (openSquare z) := by
  rw [convex_iff_segment_subset]
  intro p hp q hq t ht
  rw [segment_eq_image'] at ht
  rcases ht with ⟨s, hs, rfl⟩
  simp only [openSquare, Set.mem_ofPred_eq] at hp hq ⊢
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  simp only [WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hx := affineCombination_mem_Ioo hp0 hp1 hq0 hq1 hs.1 hs.2
  have hy := affineCombination_mem_Ioo hp2 hp3 hq2 hq3 hs.1 hs.2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

private noncomputable def squareCenter (z : ℤ × ℤ) : Plane :=
  !₂[(z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2]

private theorem squareCenter_mem_openSquare (z : ℤ × ℤ) : squareCenter z ∈ openSquare z := by
  norm_num [squareCenter, openSquare]

private theorem grid_adj_cases {a b : ℤ × ℤ} (h : grid.Adj a b) :
    (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
      (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with rfl | rfl
    · left; simp
    · right; simp
  · rcases h with rfl | rfl
    · left; simp
    · right; simp

private theorem edge_has_constant_coordinate {a b : ℤ × ℤ} (hab : grid.Adj a b) :
    a.1 = b.1 ∨ a.2 = b.2 := by
  rcases grid_adj_cases hab with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inr h
  · exact Or.inl h

private theorem mem_segment_has_integer_coordinate {a b : ℤ × ℤ} (hab : grid.Adj a b)
    {p : Plane} (hp : p ∈ segment ℝ (toPlane a) (toPlane b)) :
    p.ofLp 0 = (a.1 : ℝ) ∨ p.ofLp 1 = (a.2 : ℝ) := by
  obtain ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩ := (mem_segment_of_adj hab).mp hp
  rcases edge_has_constant_coordinate hab with h | h
  · left
    have hlo : (a.1 : ℝ) ≤ p.ofLp 0 := by simpa [h] using hxlo
    have hhi : p.ofLp 0 ≤ (a.1 : ℝ) := by simpa [h] using hxhi
    exact le_antisymm hhi hlo
  · right
    have hlo : (a.2 : ℝ) ≤ p.ofLp 1 := by simpa [h] using hylo
    have hhi : p.ofLp 1 ≤ (a.2 : ℝ) := by simpa [h] using hyhi
    exact le_antisymm hhi hlo

private theorem not_mem_Ioo_int {z n : ℤ} {t : ℝ}
    (ht0 : (z : ℝ) < t) (ht1 : t < z + 1) (ht : t = n) : False := by
  have h0 : z < n := by exact_mod_cast (ht ▸ ht0)
  have h1 : n < z + 1 := by exact_mod_cast (ht ▸ ht1)
  omega

private theorem adjacent_of_mem_rays {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (k : ℕ) : grid.Adj (g k) (g (k + 1)) := by
  obtain ⟨-, hadj, -⟩ := hg
  exact hadj k

private theorem openSquare_subset_compl_wedgeCurve {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) (z : ℤ × ℤ) :
    openSquare z ⊆ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ := by
  intro p hp hpcurve
  simp only [wedgeCurve, mem_iUnion, mem_union, exists_prop] at hpcurve
  obtain ⟨k, hk, hseg | hseg⟩ := hpcurve
  · have hadj := adjacent_of_mem_rays hRm k
    rcases mem_segment_has_integer_coordinate hadj hseg with h | h
    · simp only [openSquare, Set.mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.1 hp.2.1 h
    · simp only [openSquare, Set.mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.2.2.1 hp.2.2.2 h
  · have hadj := adjacent_of_mem_rays hRp k
    rcases mem_segment_has_integer_coordinate hadj hseg with h | h
    · simp only [openSquare, Set.mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.1 hp.2.1 h
    · simp only [openSquare, Set.mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.2.2.1 hp.2.2.2 h

private theorem isOpen_openSquare (z : ℤ × ℤ) : IsOpen (openSquare z) := by
  have hc0 : Continuous (fun p : Plane => p.ofLp 0) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun p : Plane => p.ofLp 1) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  have h0 : IsOpen ((fun p : Plane => p.ofLp 0) ⁻¹' Set.Ioo (z.1 : ℝ) (z.1 + 1)) :=
    isOpen_Ioo.preimage hc0
  have h1 : IsOpen ((fun p : Plane => p.ofLp 1) ⁻¹' Set.Ioo (z.2 : ℝ) (z.2 + 1)) :=
    isOpen_Ioo.preimage hc1
  have heq : openSquare z =
      (fun p : Plane => p.ofLp 0) ⁻¹' Set.Ioo (z.1 : ℝ) (z.1 + 1) ∩
        (fun p : Plane => p.ofLp 1) ⁻¹' Set.Ioo (z.2 : ℝ) (z.2 + 1) := by
    ext p
    simp [openSquare, Set.mem_inter_iff]
    tauto
  rw [heq]
  exact h0.inter h1

private theorem corner_component_eq_square_center {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) {y : ℤ × ℤ} {z : ℤ × ℤ}
    (hy : toPlane y ∈ closure (openSquare z))
    (hyY : toPlane y ∈ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane y) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (squareCenter z) := by
  let Y := (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
  have hseg : segment ℝ (toPlane y) (squareCenter z) ⊆ Y := by
    intro p hp
    rw [← insert_endpoints_openSegment] at hp
    simp only [mem_insert_iff] at hp
    rcases hp with hp | hp | hp
    · simpa [Y, hp] using hyY
    · subst p
      exact openSquare_subset_compl_wedgeCurve hω hRm hRp hne z
        (squareCenter_mem_openSquare z)
    · have hcenterInterior : squareCenter z ∈ interior (openSquare z) := by
        rw [(isOpen_openSquare z).interior_eq]
        exact squareCenter_mem_openSquare z
      have hpint : p ∈ interior (openSquare z) :=
        (convex_openSquare z).openSegment_closure_interior_subset_interior hy
          hcenterInterior hp
      rw [(isOpen_openSquare z).interior_eq] at hpint
      exact openSquare_subset_compl_wedgeCurve hω hRm hRp hne z hpint
  have hcomp : segment ℝ (toPlane y) (squareCenter z) ⊆
      connectedComponentIn Y (toPlane y) :=
    (convex_segment (toPlane y) (squareCenter z)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hseg
  have hcenter : squareCenter z ∈ connectedComponentIn Y (toPlane y) :=
    hcomp (right_mem_segment ℝ _ _)
  simpa [Y] using connectedComponentIn_eq hcenter

private noncomputable def edgeMidpoint (a b : ℤ × ℤ) : Plane :=
  toPlane a + (1 / 2 : ℝ) • (toPlane b - toPlane a)

private theorem edgeMidpoint_mem_segment (a b : ℤ × ℤ) :
    edgeMidpoint a b ∈ segment ℝ (toPlane a) (toPlane b) := by
  rw [segment_eq_image']
  refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
  rfl

private theorem edgeMidpoint_comm (a b : ℤ × ℤ) : edgeMidpoint a b = edgeMidpoint b a := by
  unfold edgeMidpoint
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private theorem edgeMidpoint_mem_adjacent_segment_same_start {a b c : ℤ × ℤ}
    (hab : grid.Adj a b) (hac : grid.Adj a c)
    (h : edgeMidpoint a b ∈ segment ℝ (toPlane a) (toPlane c)) : b = c := by
  obtain ⟨i, hi⟩ := (adj_iff_exists_unitVec).mp
    (AhlbergHoffman.Glue.grid_eq_squareLattice ▸ hab)
  obtain ⟨j, hj⟩ := (adj_iff_exists_unitVec).mp
    (AhlbergHoffman.Glue.grid_eq_squareLattice ▸ hac)
  have hb : b = a + unitVec i := hi
  have hc : c = a + unitVec j := hj
  subst b c
  rw [segment_eq_image'] at h
  rcases h with ⟨t, ht, hpoint⟩
  have hx := congrArg (fun p : Plane => p.ofLp 0) hpoint
  have hy := congrArg (fun p : Plane => p.ofLp 1) hpoint
  simp only [edgeMidpoint, toPlane, Prod.fst_add, Prod.snd_add, Int.cast_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hx hy
  have hx' : ((unitVec i).1 : ℝ) = 2 * (t * (unitVec j).1) := by
    linear_combination (-2) * hx
  have hy' : ((unitVec i).2 : ℝ) = 2 * (t * (unitVec j).2) := by
    linear_combination (-2) * hy
  clear hx hy hpoint
  fin_cases i <;> fin_cases j <;> simp [unitVec] at hx' hy' ⊢ <;>
    linarith only [ht.1, ht.2, hx', hy']

private theorem edgeMidpoint_mem_adjacent_segment {a b c d : ℤ × ℤ}
    (hab : grid.Adj a b) (hcd : grid.Adj c d)
    (h : edgeMidpoint a b ∈ segment ℝ (toPlane c) (toPlane d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ha | hb := endpoint_mem_segment_of_mem hab hcd (edgeMidpoint_mem_segment a b) h
  · rcases (toPlane_mem_segment_iff hcd).1 ha with hac | had
    · subst c
      exact Or.inl ⟨rfl, edgeMidpoint_mem_adjacent_segment_same_start hab hcd h⟩
    · subst d
      have h' : edgeMidpoint a b ∈ segment ℝ (toPlane a) (toPlane c) := by
        simpa only [segment_symm] using h
      have hEq := edgeMidpoint_mem_adjacent_segment_same_start hab hcd.symm h'
      exact Or.inr ⟨rfl, hEq⟩
  · rcases (toPlane_mem_segment_iff hcd).1 hb with hbc | hbd
    · subst c
      have h' : edgeMidpoint b a ∈ segment ℝ (toPlane b) (toPlane d) := by
        rw [edgeMidpoint_comm]
        exact h
      have hEq := edgeMidpoint_mem_adjacent_segment_same_start hab.symm hcd h'
      exact Or.inr ⟨hEq, rfl⟩
    · subst d
      have h' : edgeMidpoint b a ∈ segment ℝ (toPlane b) (toPlane c) := by
        rw [edgeMidpoint_comm]
        simpa only [segment_symm] using h
      have hEq := edgeMidpoint_mem_adjacent_segment_same_start hab.symm hcd.symm h'
      exact Or.inl ⟨hEq, rfl⟩

private theorem boundary_step_is_line_step
    {Rm Rp g : ℕ → ℤ × ℤ}
    (h0 : Rm 0 = Rp 0) (hne : Rm ≠ Rp) (hside : g = Rm ∨ g = Rp) {k : ℕ}
    (hk : ¬ AgreeUpTo Rm Rp (k + 1)) :
    ∃ n : ℤ, (g k = lineOfRays Rm Rp n ∧ g (k + 1) = lineOfRays Rm Rp (n + 1)) ∨
      (g k = lineOfRays Rm Rp (n + 1) ∧ g (k + 1) = lineOfRays Rm Rp n) := by
  have hsplit := splitIndex_spec h0 hne
  have hdk : splitIndex Rm Rp ≤ k := by
    by_contra h
    have hklt : k < splitIndex Rm Rp := Nat.lt_of_not_ge h
    exact hk (fun i hi => hsplit.1 i (by omega))
  let j := k - splitIndex Rm Rp
  have hj : splitIndex Rm Rp + j = k := by dsimp [j]; omega
  rcases hside with hside | hside
  · have e0 : lineOfRays Rm Rp (-(j : ℤ)) = Rm k := by
      rw [lineOfRays_neg' h0 hne j]
      exact congrArg Rm hj
    have e1 : lineOfRays Rm Rp (-((j + 1 : ℕ) : ℤ)) = Rm (k + 1) := by
      rw [lineOfRays_neg' h0 hne (j + 1)]
      congr 1
      omega
    refine ⟨-((j + 1 : ℕ) : ℤ), Or.inr ⟨?_, ?_⟩⟩
    · simpa [hside] using e0.symm
    · simpa [hside] using e1.symm
  · have e0 : lineOfRays Rm Rp (j : ℤ) = Rp k := by
      rw [lineOfRays_natCast]
      exact congrArg Rp hj
    have e1 : lineOfRays Rm Rp ((j + 1 : ℕ) : ℤ) = Rp (k + 1) := by
      rw [lineOfRays_natCast]
      congr 1
      omega
    exact ⟨j, Or.inl ⟨by simpa [hside] using e0.symm,
      by simpa [hside] using e1.symm⟩⟩

private theorem edgeMidpoint_notMem_wedgeCurve {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) (hline : IsLine squareLattice (lineOfRays Rm Rp))
    {n : ℤ} (i : Fin 4)
    (hback : i ≠ dirIndex (lineOfRays Rm Rp (n - 1) - lineOfRays Rm Rp n))
    (hout : i ≠ dirIndex (lineOfRays Rm Rp (n + 1) - lineOfRays Rm Rp n)) :
    edgeMidpoint (lineOfRays Rm Rp n) (lineOfRays Rm Rp n + unitVec i) ∉
      wedgeCurve Rm Rp hω hRm hRp hne := by
  let ℓ := lineOfRays Rm Rp
  let b := ℓ n
  let y := b + unitVec i
  have hspokeSq : squareLattice.Adj b y := by
    dsimp [b, y]
    exact (adj_iff_exists_unitVec).2 ⟨i, rfl⟩
  have hspoke : grid.Adj b y := Glue.grid_eq_squareLattice.symm ▸ hspokeSq
  intro hcurve
  simp only [wedgeCurve, Set.mem_iUnion, Set.mem_union, exists_prop] at hcurve
  obtain ⟨k, hk, hseg | hseg⟩ := hcurve
  · have hadj := adjacent_of_mem_rays hRm k
    have hedge := edgeMidpoint_mem_adjacent_segment hspoke hadj hseg
    have hstep := boundary_step_is_line_step (hRm.1.trans hRp.1.symm) hne
      (Or.inl rfl) hk
    rcases hedge with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hstep with ⟨m, hstep | hstep⟩
    · have hnm : n = m := hline.injective (ha.trans hstep.1)
      have hy : y = ℓ (n + 1) := by simpa [y, b, hnm] using hb.trans hstep.2
      have hdir : i = dirIndex (ℓ (n + 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n + 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n + 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hout hdir
    · have hnm : n = m + 1 := hline.injective (ha.trans hstep.1)
      have hy : y = ℓ (n - 1) := by
        have hindex : m = n - 1 := by omega
        simpa [y, b, hindex] using hb.trans hstep.2
      have hdir : i = dirIndex (ℓ (n - 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n - 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n - 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hback hdir
    · have hnm : n = m + 1 := hline.injective (ha.trans hstep.2)
      have hy : y = ℓ (n - 1) := by
        have hindex : m = n - 1 := by omega
        simpa [y, b, hindex] using hb.trans hstep.1
      have hdir : i = dirIndex (ℓ (n - 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n - 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n - 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hback hdir
    · have hnm : n = m := hline.injective (ha.trans hstep.2)
      have hy : y = ℓ (n + 1) := by
        simpa [y, b, hnm] using hb.trans hstep.1
      have hdir : i = dirIndex (ℓ (n + 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n + 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n + 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hout hdir
  · have hadj := adjacent_of_mem_rays hRp k
    have hedge := edgeMidpoint_mem_adjacent_segment hspoke hadj hseg
    have hstep := boundary_step_is_line_step (hRm.1.trans hRp.1.symm) hne
      (Or.inr rfl) hk
    rcases hedge with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hstep with ⟨m, hstep | hstep⟩
    · have hnm : n = m := hline.injective (ha.trans hstep.1)
      have hy : y = ℓ (n + 1) := by simpa [y, b, hnm] using hb.trans hstep.2
      have hdir : i = dirIndex (ℓ (n + 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n + 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n + 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hout hdir
    · have hnm : n = m + 1 := hline.injective (ha.trans hstep.1)
      have hy : y = ℓ (n - 1) := by
        have hindex : m = n - 1 := by omega
        simpa [y, b, hindex] using hb.trans hstep.2
      have hdir : i = dirIndex (ℓ (n - 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n - 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n - 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hback hdir
    · have hnm : n = m + 1 := hline.injective (ha.trans hstep.2)
      have hy : y = ℓ (n - 1) := by
        have hindex : m = n - 1 := by omega
        simpa [y, b, hindex] using hb.trans hstep.1
      have hdir : i = dirIndex (ℓ (n - 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n - 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n - 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hback hdir
    · have hnm : n = m := hline.injective (ha.trans hstep.2)
      have hy : y = ℓ (n + 1) := by simpa [y, b, hnm] using hb.trans hstep.1
      have hdir : i = dirIndex (ℓ (n + 1) - ℓ n) := by
        have hv : unitVec i = ℓ (n + 1) - ℓ n := by
          calc
            unitVec i = (ℓ n + unitVec i) - ℓ n := by abel
            _ = ℓ (n + 1) - ℓ n := congrArg (fun z => z - ℓ n) hy
        simpa [dirIndex_unitVec] using congrArg dirIndex hv
      exact hout hdir

private theorem spoke_endpoints_mem_closure_faces (b : ℤ × ℤ) (i : Fin 4) :
    toPlane b ∈ closure (openSquare (face b i)) ∧
      toPlane (b + unitVec i) ∈ closure (openSquare (face b i)) ∧
      toPlane b ∈ closure (openSquare (face b (i - 1))) ∧
      toPlane (b + unitVec i) ∈ closure (openSquare (face b (i - 1))) := by
  fin_cases i
  · have hminus : (0 : Fin 4) - 1 = 3 := by decide
    change toPlane b ∈ closure (openSquare (face b 0)) ∧
      toPlane (b + unitVec 0) ∈ closure (openSquare (face b 0)) ∧
      toPlane b ∈ closure (openSquare (face b ((0 : Fin 4) - 1))) ∧
      toPlane (b + unitVec 0) ∈ closure (openSquare (face b ((0 : Fin 4) - 1)))
    rw [hminus]
    refine ⟨toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_⟩ <;>
      simp [face, unitVec]
  · have hminus : (1 : Fin 4) - 1 = 0 := by decide
    change toPlane b ∈ closure (openSquare (face b 1)) ∧
      toPlane (b + unitVec 1) ∈ closure (openSquare (face b 1)) ∧
      toPlane b ∈ closure (openSquare (face b ((1 : Fin 4) - 1))) ∧
      toPlane (b + unitVec 1) ∈ closure (openSquare (face b ((1 : Fin 4) - 1)))
    rw [hminus]
    refine ⟨toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_⟩ <;>
      simp [face, unitVec]
  · have hminus : (2 : Fin 4) - 1 = 1 := by decide
    change toPlane b ∈ closure (openSquare (face b 2)) ∧
      toPlane (b + unitVec 2) ∈ closure (openSquare (face b 2)) ∧
      toPlane b ∈ closure (openSquare (face b ((2 : Fin 4) - 1))) ∧
      toPlane (b + unitVec 2) ∈ closure (openSquare (face b ((2 : Fin 4) - 1)))
    rw [hminus]
    refine ⟨toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_⟩ <;>
      simp [face, unitVec] <;> omega
  · have hminus : (3 : Fin 4) - 1 = 2 := by decide
    change toPlane b ∈ closure (openSquare (face b 3)) ∧
      toPlane (b + unitVec 3) ∈ closure (openSquare (face b 3)) ∧
      toPlane b ∈ closure (openSquare (face b ((3 : Fin 4) - 1))) ∧
      toPlane (b + unitVec 3) ∈ closure (openSquare (face b ((3 : Fin 4) - 1)))
    rw [hminus]
    refine ⟨toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_,
      toPlane_mem_closure_openSquare_of_corner ?_ ?_⟩ <;>
      simp [face, unitVec] <;> omega

private theorem spoke_midpoint_mem_closure_faces (b : ℤ × ℤ) (i : Fin 4) :
    edgeMidpoint b (b + unitVec i) ∈ closure (openSquare (face b i)) ∧
      edgeMidpoint b (b + unitVec i) ∈ closure (openSquare (face b (i - 1))) := by
  have hc := spoke_endpoints_mem_closure_faces b i
  have hm := edgeMidpoint_mem_segment b (b + unitVec i)
  constructor
  · exact (convex_openSquare (face b i)).closure.segment_subset hc.1 hc.2.1 hm
  · exact (convex_openSquare (face b (i - 1))).closure.segment_subset hc.2.2.1 hc.2.2.2 hm

private theorem connectedComponentIn_eq_of_touching {Y : Set Plane} (z₁ z₂ : ℤ × ℤ)
    {m : Plane} (hm₁ : m ∈ closure (openSquare z₁))
    (hm₂ : m ∈ closure (openSquare z₂)) (hmY : m ∈ Y)
    (hY₁ : openSquare z₁ ⊆ Y) (hY₂ : openSquare z₂ ⊆ Y) :
    connectedComponentIn Y (squareCenter z₁) = connectedComponentIn Y (squareCenter z₂) := by
  let T₁ := openSquare z₁ ∪ {m}
  let T₂ := openSquare z₂ ∪ {m}
  have hT₁ : IsPreconnected T₁ := by
    apply (convex_openSquare z₁).isPreconnected.subset_closure
    · intro p hp
      exact Or.inl hp
    · rintro p (hp | hp)
      · exact subset_closure hp
      · have hpm : p = m := by simpa using hp
        simpa [hpm] using hm₁
  have hT₂ : IsPreconnected T₂ := by
    apply (convex_openSquare z₂).isPreconnected.subset_closure
    · intro p hp
      exact Or.inl hp
    · rintro p (hp | hp)
      · exact subset_closure hp
      · have hpm : p = m := by simpa using hp
        simpa [hpm] using hm₂
  have hT : IsPreconnected (T₁ ∪ T₂) := by
    apply hT₁.union m (Or.inr rfl) (Or.inr rfl) hT₂
  have hsub : T₁ ∪ T₂ ⊆ Y := by
    rintro p (hp | hp)
    · rcases hp with hp | hp
      · exact hY₁ hp
      · have hpm : p = m := by simpa using hp
        simpa [hpm] using hmY
    · rcases hp with hp | hp
      · exact hY₂ hp
      · have hpm : p = m := by simpa using hp
        simpa [hpm] using hmY
  have hc₁ : squareCenter z₁ ∈ T₁ := by simp [T₁, squareCenter_mem_openSquare]
  have hc₂ : squareCenter z₂ ∈ T₁ ∪ T₂ := by
    simp [T₁, T₂, squareCenter_mem_openSquare]
  have hC : T₁ ∪ T₂ ⊆ connectedComponentIn Y (squareCenter z₁) :=
    hT.subset_connectedComponentIn (Or.inl hc₁) hsub
  have hcenter : squareCenter z₂ ∈ connectedComponentIn Y (squareCenter z₁) :=
    hC hc₂
  exact connectedComponentIn_eq hcenter

private theorem fin4_other_cases {a c : Fin 4} (hne : a ≠ c) :
    c = a - 1 ∨ c = a + 1 ∨ c = a + 2 := by
  revert a c
  decide

private theorem fin4_left_face_link {α : Type*} {F : Fin 4 → α} {a c : Fin 4}
    (hne : a ≠ c) (hstep : ∀ q, q ≠ a → q ≠ c → F q = F (q - 1)) :
    F (a - 1) = F c := by
  rcases fin4_other_cases hne with h | h | h
  · rw [h]
  · have hqa : a - 1 ≠ a := by fin_cases a <;> decide
    have hqc : a - 1 ≠ c := by rw [h]; fin_cases a <;> decide
    have hq₂a : (a - 1) - 1 ≠ a := by fin_cases a <;> decide
    have hq₂c : (a - 1) - 1 ≠ c := by rw [h]; fin_cases a <;> decide
    have h₁ := hstep (a - 1) hqa hqc
    have h₂ := hstep ((a - 1) - 1) hq₂a hq₂c
    have hid : ((a - 1) - 1) - 1 = a + 1 := by fin_cases a <;> decide
    calc
      F (a - 1) = F ((a - 1) - 1) := h₁
      _ = F (((a - 1) - 1) - 1) := h₂
      _ = F (a + 1) := congrArg F hid
      _ = F c := by rw [h]
  · have hqa : a - 1 ≠ a := by fin_cases a <;> decide
    have hqc : a - 1 ≠ c := by rw [h]; fin_cases a <;> decide
    have h₁ := hstep (a - 1) hqa hqc
    have hid : (a - 1) - 1 = a + 2 := by fin_cases a <;> decide
    calc
      F (a - 1) = F ((a - 1) - 1) := h₁
      _ = F c := by rw [hid, h]

private theorem fin4_right_face_link {α : Type*} {F : Fin 4 → α} {a c : Fin 4}
    (hne : a ≠ c) (hstep : ∀ q, q ≠ a → q ≠ c → F q = F (q - 1)) :
    F a = F (c - 1) := by
  rcases fin4_other_cases hne with h | h | h
  · have hqa₁ : a + 1 ≠ a := by fin_cases a <;> decide
    have hqc₁ : a + 1 ≠ c := by rw [h]; fin_cases a <;> decide
    have hqa₂ : a + 2 ≠ a := by fin_cases a <;> decide
    have hqc₂ : a + 2 ≠ c := by rw [h]; fin_cases a <;> decide
    have h₁ := hstep (a + 1) hqa₁ hqc₁
    have h₂ := hstep (a + 2) hqa₂ hqc₂
    have hid₁ : (a + 1) - 1 = a := by fin_cases a <;> decide
    have hid₂ : (a + 2) - 1 = a + 1 := by fin_cases a <;> decide
    have hid : c - 1 = a + 2 := by rw [h]; fin_cases a <;> decide
    calc
      F a = F (a + 1) := by simpa [hid₁] using h₁.symm
      _ = F (a + 2) := by simpa [hid₂] using h₂.symm
      _ = F (c - 1) := congrArg F hid.symm
  · have hid : c - 1 = a := by rw [h]; fin_cases a <;> decide
    rw [hid]
  · have hqa : a + 1 ≠ a := by fin_cases a <;> decide
    have hqc : a + 1 ≠ c := by rw [h]; fin_cases a <;> decide
    have h₁ := hstep (a + 1) hqa hqc
    have hid₁ : (a + 1) - 1 = a := by fin_cases a <;> decide
    have hid : c - 1 = a + 1 := by rw [h]; fin_cases a <;> decide
    calc
      F a = F (a + 1) := by simpa [hid₁] using h₁.symm
      _ = F (c - 1) := congrArg F hid.symm

private theorem squareComponent_eq_across_safe_spoke {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) (n : ℤ) (q : Fin 4)
    (hqback : q ≠ dirIndex (lineOfRays Rm Rp (n - 1) - lineOfRays Rm Rp n))
    (hqout : q ≠ dirIndex (lineOfRays Rm Rp (n + 1) - lineOfRays Rm Rp n)) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (face (lineOfRays Rm Rp n) q)) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (face (lineOfRays Rm Rp n) (q - 1))) := by
  let b := lineOfRays Rm Rp n
  let m := edgeMidpoint b (b + unitVec q)
  have hfaces := spoke_midpoint_mem_closure_faces b q
  have hm : m ∉ wedgeCurve Rm Rp hω hRm hRp hne := by
    exact edgeMidpoint_notMem_wedgeCurve hω hRm hRp hne hline q hqback hqout
  have hY₁ : openSquare (face b q) ⊆ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ :=
    openSquare_subset_compl_wedgeCurve hω hRm hRp hne (face b q)
  have hY₂ : openSquare (face b (q - 1)) ⊆
      (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ :=
    openSquare_subset_compl_wedgeCurve hω hRm hRp hne (face b (q - 1))
  exact connectedComponentIn_eq_of_touching (face b q) (face b (q - 1))
    (by simpa [m] using hfaces.1) (by simpa [m] using hfaces.2) (by simpa [m] using hm)
    hY₁ hY₂

private theorem line_backward_forward_dirs_ne {Rm Rp : ℕ → ℤ × ℤ}
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) (n : ℤ) :
    dirIndex (lineOfRays Rm Rp (n - 1) - lineOfRays Rm Rp n) ≠
      dirIndex (lineOfRays Rm Rp (n + 1) - lineOfRays Rm Rp n) := by
  let ℓ := lineOfRays Rm Rp
  have hprev : squareLattice.Adj (ℓ n) (ℓ (n - 1)) := by
    simpa [ℓ, sub_add_cancel] using (hline.adj (n - 1)).symm
  have hnext : squareLattice.Adj (ℓ n) (ℓ (n + 1)) := by
    simpa [ℓ] using hline.adj n
  intro hdir
  have heq := eq_of_dirIndex_sub_eq hprev hnext hdir
  have hinj := hline.injective heq
  omega

private theorem leftFace_components_eq_at_line_vertex {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) (n : ℤ) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (n - 1)) (lineOfRays Rm Rp n))) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp n) (lineOfRays Rm Rp (n + 1)))) := by
  let ℓ := lineOfRays Rm Rp
  let b := ℓ n
  let a := dirIndex (ℓ (n - 1) - ℓ n)
  let c := dirIndex (ℓ (n + 1) - ℓ n)
  let C : Fin 4 → Set Plane := fun q =>
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (squareCenter (face b q))
  have hac : a ≠ c := line_backward_forward_dirs_ne hline n
  have hstep : ∀ q, q ≠ a → q ≠ c → C q = C (q - 1) := by
    intro q hqa hqc
    exact squareComponent_eq_across_safe_spoke hω hRm hRp hne hline n q
      (by simpa [a] using hqa) (by simpa [c] using hqc)
  have hlink := fin4_left_face_link hac hstep
  have hprev : squareLattice.Adj (ℓ (n - 1)) (ℓ n) := by
    simpa [ℓ, sub_add_cancel] using hline.adj (n - 1)
  have hin : leftFace (ℓ (n - 1)) (ℓ n) = face b (a - 1) := by
    have h := face_dirIndex_sub_sub_one hprev
    simpa [leftFace, b, a] using h
  have hout : leftFace (ℓ n) (ℓ (n + 1)) = face b c := by
    simp [leftFace, b, c]
  rw [hin, hout]
  change C (a - 1) = C c
  exact hlink

private theorem rightFace_components_eq_at_line_vertex {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) (n : ℤ) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp (n - 1)) (lineOfRays Rm Rp n))) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp n) (lineOfRays Rm Rp (n + 1)))) := by
  let ℓ := lineOfRays Rm Rp
  let b := ℓ n
  let a := dirIndex (ℓ (n - 1) - ℓ n)
  let c := dirIndex (ℓ (n + 1) - ℓ n)
  let C : Fin 4 → Set Plane := fun q =>
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (squareCenter (face b q))
  have hac : a ≠ c := line_backward_forward_dirs_ne hline n
  have hstep : ∀ q, q ≠ a → q ≠ c → C q = C (q - 1) := by
    intro q hqa hqc
    exact squareComponent_eq_across_safe_spoke hω hRm hRp hne hline n q
      (by simpa [a] using hqa) (by simpa [c] using hqc)
  have hlink := fin4_right_face_link hac hstep
  have hprev : squareLattice.Adj b (ℓ (n - 1)) := by
    simpa [ℓ] using (hline.adj (n - 1)).symm
  have hin : rightFace (ℓ (n - 1)) b = face b a := by
    have h := face_dirIndex_sub_sub_one hprev
    simpa [rightFace, b, a] using h.symm
  have hout : rightFace b (ℓ (n + 1)) = face b (c - 1) := by
    simp [rightFace, b, c]
  rw [hin, hout]
  change C a = C (c - 1)
  exact hlink

private theorem fin4_sbtw_eq_add_one_or_add_two {base last q : Fin 4}
    (hne : base ≠ last) (hturn : sbtw base q last) : q = base + 1 ∨ q = base + 2 := by
  revert base last q
  decide

private theorem fin4_sector_link {α : Type*} {F : Fin 4 → α} {base last q : Fin 4}
    (hne : base ≠ last) (hturn : sbtw base q last)
    (hstep : ∀ i, i ≠ last → i ≠ base → F i = F (i - 1)) : F q = F base := by
  rcases fin4_sbtw_eq_add_one_or_add_two hne hturn with hq | hq
  · rw [hq]
    have hneEnd : base + 1 ≠ last := by
      intro he
      subst last
      have hfalse : ¬ sbtw base (base + 1) (base + 1) := by
        fin_cases base <;> decide
      exact hfalse (by simpa [hq] using hturn)
    have hneBase : base + 1 ≠ base := by fin_cases base <;> decide
    have hsub : base + 1 - 1 = base := by fin_cases base <;> decide
    simpa only [hsub] using hstep (base + 1) hneEnd hneBase
  · rw [hq]
    have hneEnd₂ : base + 2 ≠ last := by
      intro he
      subst last
      have hfalse : ¬ sbtw base (base + 2) (base + 2) := by
        fin_cases base <;> decide
      exact hfalse (by simpa [hq] using hturn)
    have hneBase₂ : base + 2 ≠ base := by fin_cases base <;> decide
    have hneEnd₁ : base + 1 ≠ last := by
      intro he
      subst last
      have hfalse : ¬ sbtw base (base + 2) (base + 1) := by
        fin_cases base <;> decide
      exact hfalse (by simpa [hq] using hturn)
    have hneBase₁ : base + 1 ≠ base := by fin_cases base <;> decide
    have hsub₂ : base + 2 - 1 = base + 1 := by fin_cases base <;> decide
    have hsub₁ : base + 1 - 1 = base := by fin_cases base <;> decide
    calc
      F (base + 2) = F (base + 2 - 1) := hstep (base + 2) hneEnd₂ hneBase₂
      _ = F (base + 1) := congrArg F hsub₂
      _ = F (base + 1 - 1) := hstep (base + 1) hneEnd₁ hneBase₁
      _ = F base := congrArg F hsub₁

private theorem fin4_sector_link_left {α : Type*} {F : Fin 4 → α} {a c q : Fin 4}
    (hne : a ≠ c) (hturn : sbtw c q a) (hstep : ∀ i, i ≠ a → i ≠ c → F i = F (i - 1)) :
    F q = F c := fin4_sector_link hne.symm hturn hstep

private theorem fin4_sector_link_right {α : Type*} {F : Fin 4 → α} {a c q : Fin 4}
    (hne : a ≠ c) (hturn : sbtw a q c) (hstep : ∀ i, i ≠ a → i ≠ c → F i = F (i - 1)) :
    F q = F a := fin4_sector_link hne hturn (fun i hiA hiC => hstep i hiC hiA)

private theorem leftNeighbor_component_eq_leftFace {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) {n : ℤ} {y : ℤ × ℤ}
    (hy : IsLeftNeighbor (lineOfRays Rm Rp) n y) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane y) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (n - 1)) (lineOfRays Rm Rp n))) := by
  let ℓ := lineOfRays Rm Rp
  let b := ℓ n
  let a := dirIndex (ℓ (n - 1) - b)
  let c := dirIndex (ℓ (n + 1) - b)
  let q := dirIndex (y - b)
  let Y := (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
  let F : Fin 4 → Set Plane := fun i =>
    connectedComponentIn Y (squareCenter (face b i))
  have hac : a ≠ c := by
    simpa [a, c, b, ℓ] using line_backward_forward_dirs_ne hline n
  have hprev : squareLattice.Adj b (ℓ (n - 1)) := by
    simpa [ℓ, b] using (hline.adj (n - 1)).symm
  have hnext : squareLattice.Adj b (ℓ (n + 1)) := by
    simpa [ℓ, b] using hline.adj n
  have hspoke : squareLattice.Adj b y := by simpa [ℓ, b] using hy.1
  have hprevVec : unitVec a = ℓ (n - 1) - b := unitVec_dirIndex_sub hprev
  have hnextVec : unitVec c = ℓ (n + 1) - b := unitVec_dirIndex_sub hnext
  have hspokeVec : unitVec q = y - b := unitVec_dirIndex_sub hspoke
  have hstep : ∀ i, i ≠ a → i ≠ c → F i = F (i - 1) := by
    intro i hia hic
    exact squareComponent_eq_across_safe_spoke hω hRm hRp hne hline n i
      (by simpa [a] using hia) (by simpa [c] using hic)
  have hturn : sbtw c q a := by
    have ht := hy.2.2
    change CcwSBtw (ℓ (n + 1) - b) (y - b) (ℓ (n - 1) - b) at ht
    rw [← hnextVec, ← hspokeVec, ← hprevVec] at ht
    simpa only [CcwSBtw, dirIndex_unitVec] using ht
  have hsector := fin4_sector_link_left hac hturn hstep
  have hcurve : toPlane y ∈ Y := by
    change toPlane y ∉ wedgeCurve Rm Rp hω hRm hRp hne
    intro hycurve
    have hlineY := (toPlane_mem_wedgeCurve_iff hω hRm hRp hne).mp hycurve
    rcases hlineY with ⟨k, hk, rfl | rfl⟩
    · have hs : splitIndex Rm Rp ≤ k := by
        by_contra hs
        have hag := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).1
        exact hk (fun i hi => hag i (by omega))
      have heq : lineOfRays Rm Rp (-(k - splitIndex Rm Rp : ℕ)) = Rm k := by
        rw [lineOfRays_neg' (hRm.1.trans hRp.1.symm) hne]
        congr 1
        omega
      exact hy.2.1 ⟨-(k - splitIndex Rm Rp : ℕ), heq⟩
    · have hs : splitIndex Rm Rp ≤ k := by
        by_contra hs
        have hag := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).1
        exact hk (fun i hi => hag i (by omega))
      have heq : lineOfRays Rm Rp ((k - splitIndex Rm Rp : ℕ) : ℤ) = Rp k := by
        rw [lineOfRays_natCast]
        congr 1
        omega
      exact hy.2.1 ⟨(k - splitIndex Rm Rp : ℕ), heq⟩
  have hcorner : toPlane y ∈ closure (openSquare (face b q)) := by
    have hc := spoke_endpoints_mem_closure_faces b q
    have hyEq : y = b + unitVec q := by
      calc
        y = b + (y - b) := by abel
        _ = b + unitVec q := congrArg (fun v => b + v) hspokeVec.symm
    rw [hyEq]
    exact hc.2.1
  have hcornerComp := corner_component_eq_square_center hω hRm hRp hne hcorner hcurve
  have hface : leftFace b y = face b q := by simp [leftFace, q]
  have hprevFace : leftFace (ℓ (n - 1)) b = face b (a - 1) := by
    have hadj : squareLattice.Adj (ℓ (n - 1)) b := by
      simpa [ℓ, b, sub_add_cancel] using hline.adj (n - 1)
    simpa [leftFace, b, a] using face_dirIndex_sub_sub_one hadj
  have hnextFace : leftFace b (ℓ (n + 1)) = face b c := by
    simp [leftFace, b, c]
  have hfaces := leftFace_components_eq_at_line_vertex hω hRm hRp hne hline n
  have hcenter : connectedComponentIn Y (squareCenter (face b q)) =
      connectedComponentIn Y (squareCenter (leftFace (ℓ (n - 1)) b)) := by
    calc
      connectedComponentIn Y (squareCenter (face b q)) =
          connectedComponentIn Y (squareCenter (face b c)) := hsector
      _ = connectedComponentIn Y (squareCenter (leftFace b (ℓ (n + 1)))) := by rw [hnextFace]
      _ = connectedComponentIn Y (squareCenter (leftFace (ℓ (n - 1)) b)) := by
          simpa [Y, ℓ] using hfaces.symm
  simpa [Y, ℓ] using hcornerComp.trans hcenter

private theorem rightNeighbor_component_eq_rightFace {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) {n : ℤ} {y : ℤ × ℤ}
    (hy : IsRightNeighbor (lineOfRays Rm Rp) n y) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane y) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp (n - 1)) (lineOfRays Rm Rp n))) := by
  let ℓ := lineOfRays Rm Rp
  let b := ℓ n
  let a := dirIndex (ℓ (n - 1) - b)
  let c := dirIndex (ℓ (n + 1) - b)
  let q := dirIndex (y - b)
  let Y := (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
  let F : Fin 4 → Set Plane := fun i =>
    connectedComponentIn Y (squareCenter (face b i))
  have hac : a ≠ c := by
    simpa [a, c, b, ℓ] using line_backward_forward_dirs_ne hline n
  have hprev : squareLattice.Adj b (ℓ (n - 1)) := by
    simpa [ℓ, b] using (hline.adj (n - 1)).symm
  have hnext : squareLattice.Adj b (ℓ (n + 1)) := by
    simpa [ℓ, b] using hline.adj n
  have hspoke : squareLattice.Adj b y := by simpa [ℓ, b] using hy.1
  have hprevVec : unitVec a = ℓ (n - 1) - b := unitVec_dirIndex_sub hprev
  have hnextVec : unitVec c = ℓ (n + 1) - b := unitVec_dirIndex_sub hnext
  have hspokeVec : unitVec q = y - b := unitVec_dirIndex_sub hspoke
  have hstep : ∀ i, i ≠ a → i ≠ c → F i = F (i - 1) := by
    intro i hia hic
    exact squareComponent_eq_across_safe_spoke hω hRm hRp hne hline n i
      (by simpa [a] using hia) (by simpa [c] using hic)
  have hturn : sbtw a q c := by
    have ht := hy.2.2
    change CcwSBtw (ℓ (n - 1) - b) (y - b) (ℓ (n + 1) - b) at ht
    rw [← hprevVec, ← hspokeVec, ← hnextVec] at ht
    simpa only [CcwSBtw, dirIndex_unitVec] using ht
  have hsector := fin4_sector_link_right hac hturn hstep
  have hcurve : toPlane y ∈ Y := by
    change toPlane y ∉ wedgeCurve Rm Rp hω hRm hRp hne
    intro hycurve
    have hlineY := (toPlane_mem_wedgeCurve_iff hω hRm hRp hne).mp hycurve
    rcases hlineY with ⟨k, hk, rfl | rfl⟩
    · have hs : splitIndex Rm Rp ≤ k := by
        by_contra hs
        have hag := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).1
        exact hk (fun i hi => hag i (by omega))
      have heq : lineOfRays Rm Rp (-(k - splitIndex Rm Rp : ℕ)) = Rm k := by
        rw [lineOfRays_neg' (hRm.1.trans hRp.1.symm) hne]
        congr 1
        omega
      exact hy.2.1 ⟨-(k - splitIndex Rm Rp : ℕ), heq⟩
    · have hs : splitIndex Rm Rp ≤ k := by
        by_contra hs
        have hag := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).1
        exact hk (fun i hi => hag i (by omega))
      have heq : lineOfRays Rm Rp ((k - splitIndex Rm Rp : ℕ) : ℤ) = Rp k := by
        rw [lineOfRays_natCast]
        congr 1
        omega
      exact hy.2.1 ⟨(k - splitIndex Rm Rp : ℕ), heq⟩
  have hcorner : toPlane y ∈ closure (openSquare (face b (q - 1))) := by
    have hc := spoke_endpoints_mem_closure_faces b q
    have hyEq : y = b + unitVec q := by
      calc
        y = b + (y - b) := by abel
        _ = b + unitVec q := congrArg (fun v => b + v) hspokeVec.symm
    rw [hyEq]
    exact hc.2.2.2
  have hcornerComp := corner_component_eq_square_center hω hRm hRp hne hcorner hcurve
  have hface : rightFace b y = face b (q - 1) := by simp [rightFace, q]
  have hprevFace : rightFace (ℓ (n - 1)) b = face b a := by
    have hadj : squareLattice.Adj b (ℓ (n - 1)) := hprev
    have h := face_dirIndex_sub_sub_one hadj
    simpa [rightFace, b, a] using h.symm
  have hfaces := rightFace_components_eq_at_line_vertex hω hRm hRp hne hline n
  have hqneA : q ≠ a := by
    intro he
    have hyEq : y = ℓ (n - 1) := eq_of_dirIndex_sub_eq hspoke hprev he
    exact hy.2.1 ⟨n - 1, by simpa [ℓ] using hyEq.symm⟩
  have hqneC : q ≠ c := by
    intro he
    have hyEq : y = ℓ (n + 1) := eq_of_dirIndex_sub_eq hspoke hnext he
    exact hy.2.1 ⟨n + 1, by simpa [ℓ] using hyEq.symm⟩
  have hqstep : F q = F (q - 1) := hstep q hqneA hqneC
  have hcenter : connectedComponentIn Y (squareCenter (face b (q - 1))) =
      connectedComponentIn Y (squareCenter (rightFace (ℓ (n - 1)) b)) := by
    calc
      connectedComponentIn Y (squareCenter (face b (q - 1))) =
          connectedComponentIn Y (squareCenter (face b q)) := by
            dsimp [F] at hqstep
            exact hqstep.symm
      _ = connectedComponentIn Y (squareCenter (face b a)) := hsector
      _ = connectedComponentIn Y (squareCenter (rightFace (ℓ (n - 1)) b)) := by rw [hprevFace]
  simpa [Y, ℓ] using hcornerComp.trans hcenter

private theorem mem_range_lineOfRays_of_mem_wedgeCurve {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) {z : ℤ × ℤ}
    (hz : toPlane z ∈ wedgeCurve Rm Rp hω hRm hRp hne) :
    z ∈ Set.range (lineOfRays Rm Rp) := by
  rcases (toPlane_mem_wedgeCurve_iff hω hRm hRp hne).mp hz with ⟨k, hk, rfl | rfl⟩
  · have hs : splitIndex Rm Rp ≤ k := by
      by_contra hs
      have hag := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).1
      exact hk (fun i hi => hag i (by omega))
    refine ⟨-(k - splitIndex Rm Rp : ℕ), ?_⟩
    rw [lineOfRays_neg' (hRm.1.trans hRp.1.symm) hne]
    congr 1
    omega
  · have hs : splitIndex Rm Rp ≤ k := by
      by_contra hs
      have hag := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).1
      exact hk (fun i hi => hag i (by omega))
    refine ⟨(k - splitIndex Rm Rp : ℕ), ?_⟩
    rw [lineOfRays_natCast]
    congr 1
    omega

private theorem plane_component_eq_of_walk_avoiding_line {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
    (hp : ∀ z ∈ p.support, z ∉ Set.range (lineOfRays Rm Rp)) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane u) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane v) := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have ha : a ∉ Set.range (lineOfRays Rm Rp) :=
      hp a (SimpleGraph.Walk.cons hab p).start_mem_support
    have hb : b ∉ Set.range (lineOfRays Rm Rp) := hp b (by simp [SimpleGraph.Walk.support_cons])
    have hpTail : ∀ z ∈ p.support, z ∉ Set.range (lineOfRays Rm Rp) := by
      intro z hz
      exact hp z (by simp [SimpleGraph.Walk.support_cons, hz])
    have haY : toPlane a ∈ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ := by
      change toPlane a ∉ wedgeCurve Rm Rp hω hRm hRp hne
      intro hcurve
      exact ha (mem_range_lineOfRays_of_mem_wedgeCurve hω hRm hRp hne hcurve)
    have hbY : toPlane b ∈ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ := by
      change toPlane b ∉ wedgeCurve Rm Rp hω hRm hRp hne
      intro hcurve
      exact hb (mem_range_lineOfRays_of_mem_wedgeCurve hω hRm hRp hne hcurve)
    have hgrid : grid.Adj a b := Glue.grid_eq_squareLattice.symm ▸ hab
    have hseg := segment_subset_compl_wedgeCurve hω hRm hRp hne hgrid haY hbY
    have hmem : toPlane b ∈
        connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane a) :=
      (convex_segment (toPlane a) (toPlane b)).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
    have heq := connectedComponentIn_eq hmem
    exact heq.trans (ih hpTail)

private theorem leftFace_component_eq_base {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) (n : ℤ) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (n - 1)) (lineOfRays Rm Rp n))) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
  let F := fun m : ℤ => connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
    (squareCenter (leftFace (lineOfRays Rm Rp (m - 1)) (lineOfRays Rm Rp m)))
  change F n = F 0
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have h := leftFace_components_eq_at_line_vertex hω hRm hRp hne hline n
    have h' : F (n + 1) = F n := by simpa [F] using h.symm
    exact h'.trans ih
  | pred n ih =>
    have h := leftFace_components_eq_at_line_vertex hω hRm hRp hne hline (-(n : ℤ) - 1)
    have h' : F (-(n : ℤ) - 1) = F (-(n : ℤ)) := by simpa [F] using h
    exact h'.trans ih

private theorem rightFace_component_eq_base {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) (n : ℤ) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp (n - 1)) (lineOfRays Rm Rp n))) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
  let F := fun m : ℤ => connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
    (squareCenter (rightFace (lineOfRays Rm Rp (m - 1)) (lineOfRays Rm Rp m)))
  change F n = F 0
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have h := rightFace_components_eq_at_line_vertex hω hRm hRp hne hline n
    have h' : F (n + 1) = F n := by simpa [F] using h.symm
    exact h'.trans ih
  | pred n ih =>
    have h := rightFace_components_eq_at_line_vertex hω hRm hRp hne hline (-(n : ℤ) - 1)
    have h' : F (-(n : ℤ) - 1) = F (-(n : ℤ)) := by simpa [F] using h
    exact h'.trans ih

private theorem leftOf_component_eq_base {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) {z : ℤ × ℤ}
    (hz : IsLeftOf (lineOfRays Rm Rp) z) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane z) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
  obtain ⟨n, y, hy, p, hp⟩ := hz
  have hwalk := plane_component_eq_of_walk_avoiding_line hω hRm hRp hne p hp
  have hlocal := leftNeighbor_component_eq_leftFace hω hRm hRp hne hline hy
  have hbase := leftFace_component_eq_base hω hRm hRp hne hline n
  exact hwalk.trans (hlocal.trans hbase)

private theorem rightOf_component_eq_base {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp)
    (hline : IsLine squareLattice (lineOfRays Rm Rp)) {z : ℤ × ℤ}
    (hz : IsRightOf (lineOfRays Rm Rp) z) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane z) =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
  obtain ⟨n, y, hy, p, hp⟩ := hz
  have hwalk := plane_component_eq_of_walk_avoiding_line hω hRm hRp hne p hp
  have hlocal := rightNeighbor_component_eq_rightFace hω hRm hRp hne hline hy
  have hbase := rightFace_component_eq_base hω hRm hRp hne hline n
  exact hwalk.trans (hlocal.trans hbase)

private theorem exists_path_norm_bound {a b : Plane} (γ : Path a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, ‖γ t‖ < ρ := by
  have hc : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ρ, hρ0, hρball⟩ := hc.isBounded.subset_ball_lt 0 (0 : Plane)
  refine ⟨ρ, hρ0, fun t => ?_⟩
  have hmem : γ t ∈ range γ := ⟨t, rfl⟩
  have hb := hρball hmem
  simpa only [Metric.mem_ball, dist_zero_right] using hb

private theorem leftFace_component_eq_wedgeExterior {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    wedgeExterior Rm Rp E hω hRm hRp hE hext =
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
  let hne : Rm ≠ Rp := hext.left_ne_right.symm
  have hline : IsLine squareLattice (lineOfRays Rm Rp) := by
    have hRmRay := Glue.isRay_planar hω.1 hRm.2
    have hRpRay := Glue.isRay_planar hω.1 hRp.2
    have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
    have htree := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
    exact isLine_lineOfRays hRmRay hRpRay h0 htree hne
  have hnotRm : Rm ≠ E := fun he => (hext.distinct).2.1 he.symm
  have hnotRp : E ≠ Rp := (hext.distinct).1.symm
  have hRmE := Glue.treeLike_of_mem_rays hω.2.2 hRm hE
  have hERp := Glue.treeLike_of_mem_rays hω.2.2 hE hRp
  let K := max (splitIndex Rm E + 1) (splitIndex E Rp + 1)
  have hnotRmRange : ∀ k, K ≤ k → E k ∉ Set.range Rm := by
    intro k hk ⟨i, hi⟩
    obtain ⟨rfl, hpre⟩ := hRmE i k hi
    have hsplit := (splitIndex_spec (hRm.1.trans hE.1.symm) hnotRm).2
    exact hsplit (hpre (splitIndex Rm E + 1) (by dsimp [K] at hk; omega))
  have hnotRpRange : ∀ k, K ≤ k → E k ∉ Set.range Rp := by
    intro k hk ⟨i, hi⟩
    obtain ⟨rfl, hpre⟩ := hERp k i hi.symm
    have hsplit := (splitIndex_spec (hE.1.trans hRp.1.symm) hnotRp).2
    exact hsplit (hpre (splitIndex E Rp + 1) (by dsimp [K] at hk; omega))
  have hnotLine : ∀ k, K ≤ k → E k ∉ Set.range (lineOfRays Rm Rp) := by
    intro k hk hz
    rcases (range_lineOfRays_subset Rm Rp) hz with hz | hz
    · exact hnotRmRange k hk hz
    · exact hnotRpRange k hk hz
  have hnotRightOrder : ¬ TreeSBtw Rm E Rp := by
    intro htree
    have hccw : EndsCCW Rm E Rp := by
      apply (endsCCW_iff_treeSBtw hω hRm hE hRp hnotRm hnotRp hne).2
      exact htree
    exact hext.rotate.rotate.not_swap hccw
  have htail : ∀ᶠ k in atTop,
      toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hne ∧
        toPlane (E k) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext ∧
        wedgeExterior Rm Rp E hω hRm hRp hE hext =
          connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane (E k)) := by
    exact eventually_wedgeExterior_eq hω hRm hRp hE hext
  have hgood : ∀ᶠ k : ℕ in atTop,
      toPlane (E k) ∉ wedgeCurve Rm Rp hω hRm hRp hne ∧
        toPlane (E k) ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext ∧
        wedgeExterior Rm Rp E hω hRm hRp hE hext =
          connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
            (toPlane (E k)) ∧ K ≤ k := by
    filter_upwards [htail, eventually_ge_atTop K] with k hk hK
    exact ⟨hk.1, hk.2.1, hk.2.2, hK⟩
  obtain ⟨k, hk⟩ := hgood.exists
  rcases hk with ⟨hnotCurve, hEext, hcomponent, hK⟩
  have hnotArms : E k ∉ Set.range Rm ∪ Set.range Rp := by
    intro hz
    rcases hz with hz | hz
    · exact hnotRmRange k hK hz
    · exact hnotRpRange k hK hz
  have hnotRight : ¬ IsRightOf (lineOfRays Rm Rp) (E k) := by
    intro hr
    exact hnotRightOrder
      ((treeSBtw_iff_isRightOf_lineOfRays hω hRm hRp hE hne hnotArms).2 hr)
  have hside := isLeftOf_or_isRightOf hline (hnotLine k hK)
  have hleft : IsLeftOf (lineOfRays Rm Rp) (E k) := hside.resolve_right hnotRight
  have hcomp := leftOf_component_eq_base hω hRm hRp hne hline hleft
  exact hcomponent.trans hcomp

private theorem left_right_face_components_ne {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hext : EndsCCW Rp E Rm) :
    connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ
        (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) ≠
      connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm)ᶜ
        (squareCenter (rightFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
  let hne : Rm ≠ Rp := hext.left_ne_right.symm
  have hline : IsLine squareLattice (lineOfRays Rm Rp) := by
    have hRmRay := Glue.isRay_planar hω.1 hRm.2
    have hRpRay := Glue.isRay_planar hω.1 hRp.2
    have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
    have htree := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
    exact isLine_lineOfRays hRmRay hRpRay h0 htree hne
  intro hbaseEq
  let m : ℤ := -2
  let a := lineOfRays Rm Rp m
  let b := lineOfRays Rm Rp (m + 1)
  let zL := leftFace a b
  let zR := rightFace a b
  let pL := squareCenter zL
  let pR := squareCenter zR
  let Y := (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
  have hleftBase := leftFace_component_eq_base hω hRm hRp hne hline (-1)
  have hrightBase := rightFace_component_eq_base hω hRm hRp hne hline (-1)
  have hcompEq : connectedComponentIn Y pL = connectedComponentIn Y pR := by
    have hL : connectedComponentIn Y pL =
        connectedComponentIn Y
          (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
      simpa [Y, zL, pL, a, b, m] using hleftBase
    have hR : connectedComponentIn Y pR =
        connectedComponentIn Y
          (squareCenter (rightFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
      simpa [Y, zR, pR, a, b, m] using hrightBase
    exact hL.trans (hbaseEq.trans hR.symm)
  have hpLY : pL ∈ Y := by
    change pL ∈ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
    exact openSquare_subset_compl_wedgeCurve hω hRm hRp hne zL
      (squareCenter_mem_openSquare zL)
  have hpRY : pR ∈ Y := by
    change pR ∈ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
    exact openSquare_subset_compl_wedgeCurve hω hRm hRp hne zR
      (squareCenter_mem_openSquare zR)
  let C := connectedComponentIn Y pL
  have hCopen : IsOpen C := (isClosed_wedgeCurve hω hRm hRp hne).isOpen_compl.connectedComponentIn
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hpLY
  have hCpath : IsPathConnected C := hCopen.isConnected_iff_isPathConnected.mp hCconn
  have hpRC : pR ∈ C := by
    change pR ∈ connectedComponentIn Y pL
    rw [hcompEq]
    exact mem_connectedComponentIn hpRY
  have hjoined : JoinedIn C pL pR :=
    hCpath.joinedIn (x := pL) (mem_connectedComponentIn hpLY) (y := pR) hpRC
  let γ := hjoined.somePath
  obtain ⟨ρ, hρ0, hρbound⟩ := exists_path_norm_bound γ
  let k := splitIndex Rm Rp + 1
  have hk : ¬ AgreeUpTo Rm Rp (k + 1) := by
    intro hag
    have hdiv := (splitIndex_spec (hRm.1.trans hRp.1.symm) hne).2
    exact hdiv (hag (splitIndex Rm Rp + 1) (by dsimp [k]; omega))
  obtain ⟨u, c, hcycle, hRmStep, hRpStep, hcurveAgree⟩ :=
    exists_isCycle_wedgeCurve hω hRm hRp hne ρ hk
  have hSc : Disjoint (range γ) (walkCurve c) := by
    rw [Set.disjoint_left]
    intro p hp hpcurve
    rcases hp with ⟨t, rfl⟩
    have hpC : γ t ∈ C := hjoined.somePath_mem t
    have hpY : γ t ∈ Y := connectedComponentIn_subset Y pL hpC
    exact hpY (hcurveAgree (γ t) hpcurve (hρbound t))
  have hwind : winding c zL = winding c zR :=
    winding_eq_of_isPreconnected c (isPreconnected_range γ.continuous) hSc
      ⟨pL, ⟨⟨0, by simp [γ]⟩, squareCenter_mem_openSquare zL⟩⟩
      ⟨pR, ⟨⟨1, by simp [γ]⟩, squareCenter_mem_openSquare zR⟩⟩
  have hstep : (a, b) ∈ c.darts.map (·.toProd) ∨ (b, a) ∈ c.darts.map (·.toProd) := by
    have hs : splitIndex Rm Rp ≤ k := by dsimp [k]; omega
    have h0 : lineOfRays Rm Rp (-2) = Rm (k + 1) := by
      simpa [k] using lineOfRays_neg' (hRm.1.trans hRp.1.symm) hne 2
    have h1 : lineOfRays Rm Rp (-1) = Rm k := by
      simpa [k] using lineOfRays_neg' (hRm.1.trans hRp.1.symm) hne 1
    rcases hRmStep with h | h
    · exact Or.inr (by simpa [a, b, m, h0, h1] using h)
    · exact Or.inl (by simpa [a, b, m, h0, h1] using h)
  have hadj : squareLattice.Adj a b := by
    simpa [a, b, m] using hline.adj (-2)
  rcases hstep with hforward | hbackward
  · exact (winding_leftFace_ne_rightFace hcycle hforward) hwind
  · have hneq := winding_leftFace_ne_rightFace hcycle hbackward
    have hleftRev : leftFace b a = rightFace a b := by
      have h := face_dirIndex_sub_sub_one (a := b) (b := a) hadj.symm
      simpa only [leftFace, rightFace] using h
    have hrightRev : rightFace b a = leftFace a b := by
      have h := face_dirIndex_sub_sub_one hadj
      simpa only [leftFace, rightFace] using h.symm
    rw [hleftRev, hrightRev] at hneq
    exact hneq hwind.symm

/-- Membership in the wedge is determined by its two rays and the right side of their boundary line. -/
theorem mem_wedge_iff_of_endsCCW {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) (z : ℤ × ℤ) :
    z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) ↔
      z ∈ Set.range Rm ∨ z ∈ Set.range Rp ∨ IsRightOf (lineOfRays Rm Rp) z := by
  let hne : Rm ≠ Rp := hext.left_ne_right.symm
  have hline : IsLine squareLattice (lineOfRays Rm Rp) := by
    have hRmRay := Glue.isRay_planar hω.1 hRm.2
    have hRpRay := Glue.isRay_planar hω.1 hRp.2
    have h0 : Rm 0 = Rp 0 := hRm.1.trans hRp.1.symm
    have htree := Glue.treeLike_of_mem_rays hω.2.2 hRm hRp
    exact isLine_lineOfRays hRmRay hRpRay h0 htree hne
  have hcurves : z ∈ Set.range Rm ∨ z ∈ Set.range Rp →
      z ∈ wedge Rm Rp E hω hRm hRp hE (Or.inr hext) := by
    intro hz
    have hv := ray_vertices_mem_wedge hω hRm hRp hE (Or.inr hext) hne
    rcases hz with hz | hz
    · obtain ⟨n, rfl⟩ := hz
      exact (hv n).1
    · obtain ⟨n, rfl⟩ := hz
      exact (hv n).2
  constructor
  · intro hmem
    by_cases hRmz : z ∈ Set.range Rm
    · exact Or.inl hRmz
    by_cases hRpz : z ∈ Set.range Rp
    · exact Or.inr (Or.inl hRpz)
    have hnotArms : z ∉ Set.range Rm ∪ Set.range Rp := by
      simpa only [Set.mem_union, not_or] using And.intro hRmz hRpz
    have hnotCurve : toPlane z ∉ wedgeCurve Rm Rp hω hRm hRp hne := by
      intro hz
      rcases (toPlane_mem_wedgeCurve_iff hω hRm hRp hne).1 hz with ⟨k, -, h | h⟩
      · exact hRmz ⟨k, h⟩
      · exact hRpz ⟨k, h⟩
    have hcore := (mem_wedge_iff_of_notMem_wedgeCurve hω hRm hRp hE (Or.inr hext)
      hne hnotCurve).1 hmem
    rcases hcore with hstem | hnotExt
    · exact Or.inl (by
        obtain ⟨k, -, rfl⟩ := hstem
        exact ⟨k, rfl⟩)
    have hzline : z ∉ Set.range (lineOfRays Rm Rp) := by
      intro hz
      exact hnotArms (range_lineOfRays_subset Rm Rp hz)
    rcases isLeftOf_or_isRightOf hline hzline with hleft | hright
    · have hleftComp := leftOf_component_eq_base hω hRm hRp hne hline hleft
      have hExt : toPlane z ∈ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
        rw [leftFace_component_eq_wedgeExterior hω hRm hRp hE hext]
        rw [← hleftComp]
        exact mem_connectedComponentIn (show toPlane z ∈
          (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ from hnotCurve)
      exact False.elim (hnotExt hExt)
    · exact Or.inr (Or.inr hright)
  · rintro (hzRm | hzRp | hright)
    · exact hcurves (Or.inl hzRm)
    · exact hcurves (Or.inr hzRp)
    · by_cases hArms : z ∈ Set.range Rm ∪ Set.range Rp
      · exact hcurves hArms
      · have hnotArms : z ∉ Set.range Rm ∪ Set.range Rp := hArms
        have hnotCurve : toPlane z ∉ wedgeCurve Rm Rp hω hRm hRp hne := by
          intro hz
          rcases (toPlane_mem_wedgeCurve_iff hω hRm hRp hne).1 hz with ⟨k, -, h | h⟩
          · exact hnotArms (Or.inl ⟨k, h⟩)
          · exact hnotArms (Or.inr ⟨k, h⟩)
        have hrightComp := rightOf_component_eq_base hω hRm hRp hne hline hright
        have hnotExt : toPlane z ∉ wedgeExterior Rm Rp E hω hRm hRp hE hext := by
          intro hExt
          have hbaseL : toPlane z ∈ connectedComponentIn
              (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
              (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
            rw [← leftFace_component_eq_wedgeExterior hω hRm hRp hE hext]
            exact hExt
          have hbaseEq : connectedComponentIn
                (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
                (squareCenter (leftFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) =
              connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ
                (squareCenter (rightFace (lineOfRays Rm Rp (-1)) (lineOfRays Rm Rp 0))) := by
            calc
              _ = connectedComponentIn (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ (toPlane z) :=
                connectedComponentIn_eq hbaseL
              _ = _ := hrightComp
          exact (left_right_face_components_ne hω hRm hRp hext) hbaseEq
        exact (mem_wedge_iff_of_notMem_wedgeCurve hω hRm hRp hE (Or.inr hext)
          hne hnotCurve).2 (Or.inr hnotExt)

end AhlbergHoffman.A2.PartC
