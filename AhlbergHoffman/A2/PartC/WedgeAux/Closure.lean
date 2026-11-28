/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.Bridge
public import AhlbergHoffman.A2.PartC.WedgeAux.Polygon

/-!
# Closure and geodesic convexity of rooted wedges

The boundary of the planar wedge is approached from its interior by the two open unit squares
adjacent to every boundary edge. A winding-number argument rules out both squares lying in the
exterior component. The resulting boundary inclusion gives geodesic convexity by a first re-entry
argument for finite geodesics.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartC

open AhlbergHoffman.Planar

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

/-- Every lattice corner of a unit square lies in the closure of its open interior. -/
private theorem toPlane_mem_closure_openSquare_of_corner {z a : ℤ × ℤ}
    (h0 : a.1 = z.1 ∨ a.1 = z.1 + 1) (h1 : a.2 = z.2 ∨ a.2 = z.2 + 1) :
    toPlane a ∈ closure (openSquare z) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min ε 1 / 4
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; have := min_le_right ε 1; linarith
  have hδε : 2 * δ < ε := by
    dsimp [δ]
    nlinarith [min_le_left ε 1, hε]
  let p : Plane := !₂[nearCoordinate z.1 a.1 δ, nearCoordinate z.2 a.2 δ]
  have hp : p ∈ openSquare z := by
    simp only [openSquare, mem_ofPred_eq, p]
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
    rw [ha0, ha1, hp0, hp1]
    rw [hcoord0', hcoord1']
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  refine ⟨p, hp, ?_⟩
  exact hdist.trans_lt hδε

private theorem convex_openSquare (z : ℤ × ℤ) : Convex ℝ (openSquare z) := by
  rw [convex_iff_segment_subset]
  intro p hp q hq t ht
  rw [segment_eq_image'] at ht
  rcases ht with ⟨s, hs, rfl⟩
  simp only [openSquare, mem_ofPred_eq] at hp hq ⊢
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  simp only [WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hx := affineCombination_mem_Ioo hp0 hp1 hq0 hq1 hs.1 hs.2
  have hy := affineCombination_mem_Ioo hp2 hp3 hq2 hq3 hs.1 hs.2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

private theorem nonempty_openSquare (z : ℤ × ℤ) : (openSquare z).Nonempty := by
  refine ⟨!₂[(z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2], ?_⟩
  norm_num [openSquare]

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

private theorem endpoint_mem_closure_leftFace {a b : ℤ × ℤ} (hab : grid.Adj a b) :
    toPlane a ∈ closure (openSquare (leftFace a b)) ∧
      toPlane b ∈ closure (openSquare (leftFace a b)) := by
  have hsquare : squareLattice.Adj a b := AhlbergHoffman.Glue.grid_eq_squareLattice ▸ hab
  obtain ⟨i, hbi⟩ := (adj_iff_exists_unitVec).mp hsquare
  have hdiff : b - a = unitVec i := by rw [hbi]; abel
  have hdir : dirIndex (b - a) = i := by rw [hdiff, dirIndex_unitVec]
  fin_cases i
  · have hz : leftFace a b = a := by simp [leftFace, face, hdir]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner (Or.inl rfl) (Or.inl rfl)
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inr (by simp [hbi, unitVec])) (Or.inl (by simp [hbi, unitVec]))
  · have hz : leftFace a b = a - (1, 0) := by simp [leftFace, face, hdir]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inr (by simp)) (Or.inl (by simp))
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inr (by simp [hbi, unitVec])) (Or.inr (by simp [hbi, unitVec]))
  · have hz : leftFace a b = a - (1, 1) := by simp [leftFace, face, hdir]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner (Or.inr (by simp)) (Or.inr (by simp))
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inl (by simp [hbi, unitVec]; omega))
        (Or.inr (by simp [hbi, unitVec]))
  · have hz : leftFace a b = a - (0, 1) := by simp [leftFace, face, hdir]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner (Or.inl (by simp)) (Or.inr (by simp))
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inl (by simp [hbi, unitVec]))
        (Or.inl (by simp [hbi, unitVec]; omega))

private theorem endpoint_mem_closure_rightFace {a b : ℤ × ℤ} (hab : grid.Adj a b) :
    toPlane a ∈ closure (openSquare (rightFace a b)) ∧
      toPlane b ∈ closure (openSquare (rightFace a b)) := by
  have hsquare : squareLattice.Adj a b := AhlbergHoffman.Glue.grid_eq_squareLattice ▸ hab
  obtain ⟨i, hbi⟩ := (adj_iff_exists_unitVec).mp hsquare
  have hdiff : b - a = unitVec i := by rw [hbi]; abel
  have hdir : dirIndex (b - a) = i := by rw [hdiff, dirIndex_unitVec]
  fin_cases i
  · have hminus : (0 : Fin 4) - 1 = 3 := by decide
    have hz : rightFace a b = a - (0, 1) := by simp [rightFace, face, hdir, hminus]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inl (by simp)) (Or.inr (by simp))
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inr (by simp [hbi, unitVec])) (Or.inr (by simp [hbi, unitVec]))
  · have hminus : (1 : Fin 4) - 1 = 0 := by decide
    have hz : rightFace a b = a := by simp [rightFace, face, hdir]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner (Or.inl rfl) (Or.inl rfl)
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inl (by simp [hbi, unitVec])) (Or.inr (by simp [hbi, unitVec]))
  · have hz : rightFace a b = a - (1, 0) := by simp [rightFace, face, hdir]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner (Or.inr (by simp)) (Or.inl (by simp))
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inl (by simp [hbi, unitVec]; omega))
        (Or.inl (by simp [hbi, unitVec]))
  · have hminus : (3 : Fin 4) - 1 = 2 := by decide
    have hz : rightFace a b = a - (1, 1) := by simp [rightFace, face, hdir, hminus]
    rw [hz]
    constructor
    · exact toPlane_mem_closure_openSquare_of_corner (Or.inr (by simp)) (Or.inr (by simp))
    · exact toPlane_mem_closure_openSquare_of_corner
        (Or.inr (by simp [hbi, unitVec]))
        (Or.inl (by simp [hbi, unitVec]; omega))

private theorem openSquare_subset_compl_wedgeCurve {ω : Config} {x : ℤ × ℤ}
    {Rm Rp : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hne : Rm ≠ Rp) (z : ℤ × ℤ) :
    openSquare z ⊆ (wedgeCurve Rm Rp hω hRm hRp hne)ᶜ := by
  intro p hp hpcurve
  simp only [wedgeCurve, mem_iUnion, mem_union, exists_prop] at hpcurve
  obtain ⟨k, hk, hseg | hseg⟩ := hpcurve
  · have hadj := adjacent_of_mem_rays hRm k
    rcases mem_segment_has_integer_coordinate hadj hseg with h | h
    · simp only [openSquare, mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.1 hp.2.1 h
    · simp only [openSquare, mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.2.2.1 hp.2.2.2 h
  · have hadj := adjacent_of_mem_rays hRp k
    rcases mem_segment_has_integer_coordinate hadj hseg with h | h
    · simp only [openSquare, mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.1 hp.2.1 h
    · simp only [openSquare, mem_ofPred_eq] at hp
      exact not_mem_Ioo_int hp.2.2.1 hp.2.2.2 h

private theorem openSquare_subset_wedgeExterior_or_wedgeInterior {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm)
    (z : ℤ × ℤ) :
    openSquare z ⊆ wedgeExterior Rm Rp E hω hRm hRp hE hext ∨
      openSquare z ⊆ wedgeInterior Rm Rp E hω hRm hRp hE hext := by
  let Y := wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm
  have hs : openSquare z ⊆ Yᶜ :=
    openSquare_subset_compl_wedgeCurve hω hRm hRp hext.left_ne_right.symm z
  obtain ⟨p, hp⟩ := nonempty_openSquare z
  have hcomp : openSquare z ⊆ connectedComponentIn Yᶜ p :=
    (convex_openSquare z).isPreconnected.subset_connectedComponentIn hp hs
  rcases connectedComponentIn_subset_wedgeExterior_or_wedgeInterior hω hRm hRp hE hext p with h | h
  · exact Or.inl (hcomp.trans h)
  · exact Or.inr (hcomp.trans h)

private theorem leftFace_reverse {a b : ℤ × ℤ} (hab : squareLattice.Adj a b) :
    leftFace b a = rightFace a b := by
  have h := face_dirIndex_sub_sub_one (a := b) (b := a) hab.symm
  simpa only [leftFace, rightFace] using h

private theorem rightFace_reverse {a b : ℤ × ℤ} (hab : squareLattice.Adj a b) :
    rightFace b a = leftFace a b := by
  have h := face_dirIndex_sub_sub_one hab
  simpa only [leftFace, rightFace] using h.symm

private theorem exists_path_norm_bound {a b : Plane} (γ : Path a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, ‖γ t‖ < ρ := by
  have hc : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ρ, hρ0, hρball⟩ := hc.isBounded.subset_ball_lt 0 (0 : Plane)
  refine ⟨ρ, hρ0, fun t => ?_⟩
  have hmem : γ t ∈ range γ := ⟨t, rfl⟩
  have hb := hρball hmem
  simpa only [Metric.mem_ball, dist_zero_right] using hb

private theorem not_both_adjacent_squares_exterior {ω : Config} {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x)
    (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x) (hext : EndsCCW Rp E Rm)
    {g : ℕ → ℤ × ℤ} (hside : g = Rm ∨ g = Rp) {k : ℕ}
    (hk : ¬ AgreeUpTo Rm Rp (k + 1)) :
    ¬ (openSquare (leftFace (g k) (g (k + 1))) ⊆
        wedgeExterior Rm Rp E hω hRm hRp hE hext ∧
      openSquare (rightFace (g k) (g (k + 1))) ⊆
        wedgeExterior Rm Rp E hω hRm hRp hE hext) := by
  intro hboth
  let U := wedgeExterior Rm Rp E hω hRm hRp hE hext
  let z₁ := leftFace (g k) (g (k + 1))
  let z₂ := rightFace (g k) (g (k + 1))
  obtain ⟨p₁, hp₁⟩ := nonempty_openSquare z₁
  obtain ⟨p₂, hp₂⟩ := nonempty_openSquare z₂
  have hpathConnected : IsPathConnected U :=
    (isOpen_wedgeExterior hω hRm hRp hE hext).isConnected_iff_isPathConnected.mp
      (isConnected_wedgeExterior hω hRm hRp hE hext)
  have hjoined : JoinedIn U p₁ p₂ := hpathConnected.joinedIn p₁ (hboth.1 hp₁) p₂ (hboth.2 hp₂)
  let γ := hjoined.somePath
  obtain ⟨ρ, hρ0, hρbound⟩ := exists_path_norm_bound γ
  obtain ⟨u, c, hcycle, hRmStep, hRpStep, hcurveAgree⟩ :=
    exists_isCycle_wedgeCurve hω hRm hRp hext.left_ne_right.symm ρ hk
  have hSpre : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hSc : Disjoint (range γ) (walkCurve c) := by
    rw [Set.disjoint_left]
    intro p hp hpcurve
    rcases hp with ⟨t, rfl⟩
    have hpU : γ t ∈ U := hjoined.somePath_mem t
    have hnorm : ‖γ t‖ < ρ := hρbound t
    have hpcurve' : γ t ∈ wedgeCurve Rm Rp hω hRm hRp hext.left_ne_right.symm :=
      hcurveAgree (γ t) hpcurve hnorm
    exact notMem_wedgeCurve_of_mem_wedgeExterior hω hRm hRp hE hext hpU hpcurve'
  have hwind : winding c z₁ = winding c z₂ :=
    winding_eq_of_isPreconnected c hSpre hSc
      ⟨p₁, ⟨⟨0, by simp [γ]⟩, hp₁⟩⟩
      ⟨p₂, ⟨⟨1, by simp [γ]⟩, hp₂⟩⟩
  have hedged : (g k, g (k + 1)) ∈ c.darts.map (·.toProd) ∨
      (g (k + 1), g k) ∈ c.darts.map (·.toProd) := by
    rcases hside with rfl | rfl
    · exact hRmStep
    · exact hRpStep
  have hG : g ∈ rays ω x := by
    rcases hside with rfl | rfl
    · exact hRm
    · exact hRp
  have hadj : squareLattice.Adj (g k) (g (k + 1)) :=
    AhlbergHoffman.Glue.grid_eq_squareLattice ▸ adjacent_of_mem_rays hG k
  rcases hedged with hforward | hbackward
  · exact (winding_leftFace_ne_rightFace hcycle hforward) hwind
  · have hneq := winding_leftFace_ne_rightFace hcycle hbackward
    rw [leftFace_reverse hadj, rightFace_reverse hadj] at hneq
    exact hneq hwind.symm

/-- Every vertex of the wedge curve lies in the closure of `U_int`. -/
theorem toPlane_mem_closure_wedgeInterior {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {Rm Rp E : ℕ → ℤ × ℤ} (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW Rp E Rm) {k : ℕ} (hk : ¬ AgreeUpTo Rm Rp (k + 1)) :
    toPlane (Rm k) ∈ closure (wedgeInterior Rm Rp E hω hRm hRp hE hext) ∧
      toPlane (Rp k) ∈ closure (wedgeInterior Rm Rp E hω hRm hRp hE hext) := by
  have hRmFaces := adjacent_of_mem_rays hRm k
  have hRpFaces := adjacent_of_mem_rays hRp k
  have hRmClass := openSquare_subset_wedgeExterior_or_wedgeInterior hω hRm hRp hE hext
  have hRpClass := openSquare_subset_wedgeExterior_or_wedgeInterior hω hRm hRp hE hext
  let zRmL := leftFace (Rm k) (Rm (k + 1))
  let zRmR := rightFace (Rm k) (Rm (k + 1))
  let zRpL := leftFace (Rp k) (Rp (k + 1))
  let zRpR := rightFace (Rp k) (Rp (k + 1))
  have hRmLvertex := (endpoint_mem_closure_leftFace hRmFaces).1
  have hRmRvertex := (endpoint_mem_closure_rightFace hRmFaces).1
  have hRpLvertex := (endpoint_mem_closure_leftFace hRpFaces).1
  have hRpRvertex := (endpoint_mem_closure_rightFace hRpFaces).1
  have hRmL := hRmClass zRmL
  have hRmR := hRmClass zRmR
  have hRpL := hRpClass zRpL
  have hRpR := hRpClass zRpR
  have hRmInterior :
      openSquare zRmL ⊆ wedgeInterior Rm Rp E hω hRm hRp hE hext ∨
      openSquare zRmR ⊆ wedgeInterior Rm Rp E hω hRm hRp hE hext := by
    rcases hRmL with h | h <;> rcases hRmR with h' | h'
    · exact False.elim
        (not_both_adjacent_squares_exterior hω hRm hRp hE hext (Or.inl rfl) hk ⟨h, h'⟩)
    · exact Or.inr h'
    · exact Or.inl h
    · exact Or.inl h
  have hRpInterior :
      openSquare zRpL ⊆ wedgeInterior Rm Rp E hω hRm hRp hE hext ∨
      openSquare zRpR ⊆ wedgeInterior Rm Rp E hω hRm hRp hE hext := by
    rcases hRpL with h | h <;> rcases hRpR with h' | h'
    · exact False.elim
        (not_both_adjacent_squares_exterior hω hRm hRp hE hext (Or.inr rfl) hk ⟨h, h'⟩)
    · exact Or.inr h'
    · exact Or.inl h
    · exact Or.inl h
  rcases hRmInterior with h | h
  · rcases hRpInterior with h' | h'
    · exact ⟨closure_mono h hRmLvertex, closure_mono h' hRpLvertex⟩
    · exact ⟨closure_mono h hRmLvertex, closure_mono h' hRpRvertex⟩
  · rcases hRpInterior with h' | h'
    · exact ⟨closure_mono h hRmRvertex, closure_mono h' hRpLvertex⟩
    · exact ⟨closure_mono h hRmRvertex, closure_mono h' hRpRvertex⟩

/-- Every vertex of either bounding ray belongs to the rooted wedge. -/
theorem ray_vertices_mem_wedge {ω : Config} {x : ℤ × ℤ} {Rm Rp E : ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (hRm : Rm ∈ rays ω x) (hRp : Rp ∈ rays ω x)
    (hE : E ∈ rays ω x) (hext : Rm = Rp ∨ EndsCCW Rp E Rm) (hne : Rm ≠ Rp)
    (n : ℕ) :
    Rm n ∈ wedge Rm Rp E hω hRm hRp hE hext ∧
      Rp n ∈ wedge Rm Rp E hω hRm hRp hE hext := by
  rw [wedge_of_ne hω hRm hRp hE hext hne]
  simp only [mem_union, mem_ofPred_eq]
  by_cases hagree : AgreeUpTo Rm Rp (n + 1)
  · have hprefix : AgreeUpTo Rm Rp n := fun i hi => hagree i (by omega)
    exact ⟨Or.inr ⟨n, hprefix, rfl⟩,
      Or.inr ⟨n, hprefix, hprefix n le_rfl⟩⟩
  · have hcurve := toPlane_mem_closure_wedgeInterior hω hRm hRp hE
      (hext.resolve_left hne) (k := n) hagree
    exact ⟨Or.inl hcurve.1, Or.inl hcurve.2⟩

end AhlbergHoffman.A2.PartC
