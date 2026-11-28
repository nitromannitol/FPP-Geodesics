/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.A2.PartA.FamilyBusemannAux
public import AhlbergHoffman.A2.PartA.DirAux

/-!
# Rays and Busemann functions on the metric event

All statements are pathwise (fixed `ω`). Each is proved as stated. They are used in the later parts of
the development.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- **Busemann functions of rays are recovering**: on the metric event the Busemann function of a ray is
recovering (a neighbor that is the first step of `Geo(x, g_j)` for infinitely many `j` is tight). -/
theorem isRecovering_of_isBusemann {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) :
    IsRecovering ω B := by
  classical
  refine fun a => ?_
  constructor
  · intro y hadj
    have htri (k : ℕ) :
        (passageTime ω a (g k) : ℝ) - passageTime ω y (g k) ≤
          (ω ⟨s(a, y), hadj⟩ : ℝ) := by
      have ht := AhlbergHoffman.Shape.passageTime_triangle ω a y (g k)
      have ht' : (passageTime ω a (g k) : ℝ) ≤
          passageTime ω a y + passageTime ω y (g k) := by
        exact_mod_cast ht
      have hedge : passageTime ω a y ≤ ω ⟨s(a, y), hadj⟩ := by
        simpa [walkCost] using Glue.passageTime_le ω hadj.toWalk
      have hedge' : (passageTime ω a y : ℝ) ≤ (ω ⟨s(a, y), hadj⟩ : ℝ) := by
        exact_mod_cast hedge
      linarith
    exact le_of_tendsto (hB a y) (Eventually.of_forall htri)
  · have hescape := AhlbergHoffman.R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hg
    have hnotroot : ∀ᶠ k in atTop, g k ≠ a := by
      exact hescape.eventually (Set.finite_singleton a).compl_mem_cofinite
    have hfirst (k : ℕ) (hk : g k ≠ a) :
        ∃ d : Fin 4,
          (passageTime ω a (g k) : ℝ) =
            (ω (AhlbergHoffman.R418.Exist.nbrEdge a d) : ℝ) +
              passageTime ω (a + Planar.unitVec d) (g k) := by
      obtain ⟨p, hp, -⟩ := hω.2.2 a (g k)
      obtain ⟨y, hadj, q, rfl⟩ :=
        SimpleGraph.Walk.exists_eq_cons_of_ne (Ne.symm hk) p
      have hxy : passageTime ω a y ≤ ω ⟨s(a, y), hadj⟩ := by
        simpa [walkCost] using Glue.passageTime_le ω hadj.toWalk
      have hxy' : (passageTime ω a y : ℝ) ≤ (ω ⟨s(a, y), hadj⟩ : ℝ) := by
        exact_mod_cast hxy
      have htri₀ := AhlbergHoffman.Shape.passageTime_triangle ω a y (g k)
      have htri : (passageTime ω a (g k) : ℝ) ≤
          passageTime ω a y + passageTime ω y (g k) := by
        exact_mod_cast htri₀
      have hcost : (ω ⟨s(a, y), hadj⟩ : ℝ) + (walkCost ω q : ℝ) =
          (passageTime ω a (g k) : ℝ) := by
        change walkCost ω (SimpleGraph.Walk.cons hadj q) = passageTime ω a (g k) at hp
        rw [Glue.walkCost_cons] at hp
        exact_mod_cast hp
      have htail_le : (passageTime ω y (g k) : ℝ) ≤ (walkCost ω q : ℝ) := by
        exact_mod_cast Glue.passageTime_le ω q
      have htri' : (passageTime ω a (g k) : ℝ) ≤
          (ω ⟨s(a, y), hadj⟩ : ℝ) + passageTime ω y (g k) := by
        linarith
      have htail : (passageTime ω y (g k) : ℝ) = (walkCost ω q : ℝ) := by
        apply le_antisymm htail_le
        linarith
      have hdecomp : (passageTime ω a (g k) : ℝ) =
          (ω ⟨s(a, y), hadj⟩ : ℝ) + passageTime ω y (g k) := by
        rw [← hcost, htail]
      obtain ⟨d, hd⟩ := AhlbergHoffman.R418.Exist.exists_unitVec_of_adj hadj
      subst y
      have hedge :
          (⟨s(a, a + Planar.unitVec d), hadj⟩ : Edge) =
            AhlbergHoffman.R418.Exist.nbrEdge a d := by
        apply Subtype.ext
        rfl
      refine ⟨d, ?_⟩
      rw [← hedge]
      exact hdecomp
    let firstDir : ℕ → Fin 4 := fun k =>
      if hk : g k ≠ a then Classical.choose (hfirst k hk) else 0
    have hfirst_spec (k : ℕ) (hk : g k ≠ a) :
        (passageTime ω a (g k) : ℝ) =
          (ω (AhlbergHoffman.R418.Exist.nbrEdge a (firstDir k)) : ℝ) +
            passageTime ω (a + Planar.unitVec (firstDir k)) (g k) := by
      dsimp [firstDir]
      rw [dite_eq_left hk]
      exact Classical.choose_spec (hfirst k hk)
    obtain ⟨d, hfiber⟩ := Finite.exists_infinite_fiber firstDir
    have hfiber' : {k : ℕ | firstDir k = d}.Infinite := by
      have hset : firstDir ⁻¹' ({d} : Set (Fin 4)) = {k : ℕ | firstDir k = d} := by
        ext k
        simp
      rw [← hset]
      exact Set.infinite_coe_iff.mp hfiber
    have hfrequent : ∃ᶠ k in atTop, firstDir k = d :=
      (Nat.frequently_atTop_iff_infinite).2 hfiber'
    have hfrequent' : ∃ᶠ k in atTop, firstDir k = d ∧ g k ≠ a :=
      hfrequent.and_eventually hnotroot
    have heq : ∃ᶠ k in atTop,
        (passageTime ω a (g k) : ℝ) -
            passageTime ω (a + Planar.unitVec d) (g k) =
          (ω (AhlbergHoffman.R418.Exist.nbrEdge a d) : ℝ) := by
      exact hfrequent'.mono fun k hk => by
        rw [hfirst_spec k hk.2, hk.1]
        ring
    have hlim := tendsto_nhds_unique_of_frequently_eq
      (hB a (a + Planar.unitVec d)) tendsto_const_nhds heq
    refine ⟨a + Planar.unitVec d, ?_⟩
    refine ⟨AhlbergHoffman.R418.Exist.grid_adj_add_unitVec a d, ?_⟩
    simpa [AhlbergHoffman.R418.Exist.nbrEdge] using hlim

/-- **Existence of rays**: on the metric event every root has a ray (a prefix limit of
the geodesics `Geo(x, z_j)` with `|z_j| → ∞`). -/
theorem rays_nonempty {ω : Config} (hω : IsMetricConfig ω) (x : ℤ × ℤ) : (rays ω x).Nonempty := by
  classical
  let z : ℕ → ℤ × ℤ := fun j => (j, 0)
  have hz_inj : Function.Injective z := by
    intro i j hij
    have hij' : (i : ℤ) = (j : ℤ) := by simpa [z] using congrArg Prod.fst hij
    exact Nat.cast_injective hij'
  have hz : Tendsto z atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hz_inj.tendsto_cofinite
  let p (j : ℕ) : grid.Walk x (z j) :=
    Classical.choose ((hω.2.2 x (z j)).exists)
  have hp (j : ℕ) : IsGeodesic ω (p j) :=
    Classical.choose_spec ((hω.2.2 x (z j)).exists)
  obtain ⟨g, -, hcl⟩ := (AhlbergHoffman.R418.Trap.isCompact_pathBox x).exists_mapClusterPt
    (f := atTop) (u := fun j => (p j).getVert)
    (tendsto_principal.2 (Eventually.of_forall fun j =>
      AhlbergHoffman.R418.Trap.getVert_mem_pathBox (p j)))
  have happrox : ∀ k, ∃ (y : ℤ × ℤ) (q : grid.Walk x y), IsGeodesic ω q ∧ k ≤ q.length ∧
      ∀ i ≤ k, q.getVert i = g i := by
    intro k
    have hagree := AhlbergHoffman.R418.Trap.frequently_agree_of_mapClusterPt hcl k
    have hlen := AhlbergHoffman.R418.Trap.eventually_le_length hz p k
    obtain ⟨j, hagree, hlen⟩ := (hagree.and_eventually hlen).exists
    exact ⟨z j, p j, hp j, hlen, hagree⟩
  exact ⟨g, AhlbergHoffman.R418.Trap.mem_rays_of_approx happrox⟩

/-- **Compactness of the ray space**: the rooted ray space is compact in the topology of
convergence of finite prefixes (step words form a compact product; geodesicity of finite segments is a
closed condition). -/
theorem isCompact_rays (ω : Config) (x : ℤ × ℤ) : IsCompact (rays ω x) := by
  refine (AhlbergHoffman.R418.Trap.isCompact_pathBox x).of_isClosed_subset ?_ ?_
  · refine isClosed_iff_clusterPt.2 fun h hc => ?_
    apply AhlbergHoffman.R418.Trap.mem_rays_of_approx_rays
    intro k
    obtain ⟨g, hgk, hg⟩ :=
      clusterPt_principal_iff.1 hc _
        (AhlbergHoffman.R418.Trap.agree_mem_nhds h k)
    exact ⟨g, hg, hgk⟩
  · intro g hg
    exact AhlbergHoffman.R418.Trap.mem_pathBox_of_mem_rays hg

/-- **Direction set of a ray**: on the metric event the direction
set of a ray is nonempty, compact and connected (the ray escapes, and the angular change of successive
vertices tends to zero). -/
theorem dir_nonempty_isCompact_isConnected {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    (dir g).Nonempty ∧ IsCompact (dir g) ∧ IsConnected (dir g) := by
  exact dir_nonempty_isCompact_isConnected_aux hω hg

/-- **Calibrated paths are rays**: a path all of whose steps are tight successors of a
dominated additive cocycle is a ray calibrated by the cocycle. -/
theorem mem_rays_of_isTightSuccessor {ω : Config} {b : ℤ × ℤ → ℤ × ℤ → ℝ} (hb : IsCocycle b)
    (hdom : IsDominated ω b) {g : ℕ → ℤ × ℤ}
    (hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1))) :
    g ∈ rays ω (g 0) ∧ ∀ i j, i ≤ j → b (g i) (g j) = (passageTime ω (g i) (g j) : ℝ) := by
  have hadj : ∀ k, grid.Adj (g k) (g (k + 1)) := fun k => (hstep k).choose
  have hweight : ∀ k, (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) = b (g k) (g (k + 1)) :=
    fun k => (hstep k).choose_spec.symm
  have hsum : ∀ i n, (walkCost ω (raySegment g hadj i n) : ℝ) = b (g i) (g (i + n)) := by
    intro i n
    rw [AhlbergHoffman.R418.Exist.walkCost_raySegment]
    induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have hdiag := hb (g i) (g i) (g i)
        have hzero : b (g i) (g i) = 0 := by linarith
        simp [hzero]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, hweight (i + n)]
        exact (hb (g i) (g (i + n)) (g (i + (n + 1)))).symm
  have hcost : ∀ i n, (walkCost ω (raySegment g hadj i n) : ℝ) =
      (passageTime ω (g i) (g (i + n)) : ℝ) := by
    intro i n
    apply le_antisymm
    · rw [hsum i n]
      exact (le_abs_self _).trans (hdom _ _)
    · exact_mod_cast Glue.passageTime_le ω (raySegment g hadj i n)
  have hgeo : IsRay ω g := by
    rw [AhlbergHoffman.R418.Exist.isRay_iff]
    refine ⟨hadj, fun i n => ?_⟩
    have h := hcost i n
    rw [AhlbergHoffman.R418.Exist.walkCost_raySegment] at h
    have hsumEq : (∑ k ∈ Finset.range n,
        (ω ⟨s(g (i + k), g (i + k + 1)), hadj (i + k)⟩ : ℝ)) =
        ∑ k ∈ Finset.range n, AhlbergHoffman.R418.Exist.wt ω (g (i + k)) (g (i + k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [AhlbergHoffman.R418.Exist.wt, hadj (i + k), hweight (i + k)]
    rw [hsumEq] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · change g 0 = g 0 ∧ IsRay ω g
    exact ⟨rfl, hgeo⟩
  · intro i j hij
    have h := (hsum i (j - i)).symm.trans (hcost i (j - i))
    have hindex : i + (j - i) = j := Nat.add_sub_of_le hij
    rw [hindex] at h
    exact h

/-- **Coalescing families of rays**: for a family of rays from every vertex that
pairwise coalesce, on the metric event: all have the same Busemann function, the family is compatible
(`H(y) = H(x)[y, ∞)` for `y ∈ H(x)`), and the tight successors of the common Busemann function are exactly
the first steps of the family. -/
theorem coalescing_family_busemann {ω : Config} (hω : IsMetricConfig ω) {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ x, H x ∈ rays ω x) (hcoal : ∀ x y, Coalesce (H x) (H y)) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω (H 0) B) :
    (∀ x, IsBusemann ω (H x) B) ∧ (∀ x k j, H (H x k) j = H x (k + j)) ∧
      ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1 := by
  have hBus : ∀ x, IsBusemann ω (H x) B := by
    intro x
    exact AhlbergHoffman.R418.IsBusemann.of_coalesce hB (hcoal 0 x)
  refine ⟨hBus, ?_, ?_⟩
  · intro x k j
    exact congrFun
      (AhlbergHoffman.A2.PartA.coalescingFamily_tail_eq hω hH hcoal x k) j
  · intro x y
    constructor
    · rintro ⟨hxy, hweight⟩
      obtain ⟨i, j, hij⟩ := hcoal x y
      let z : ℤ × ℤ := H y (j + 1)
      have hmeet : H x (i + 1) = z := by
        simpa [z] using hij 1
      have hBcalX : B x z = (passageTime ω x z : ℝ) := by
        simpa [z, (hH x).1, hmeet] using
          AhlbergHoffman.R418.isBusemann_calibration (hBus x) (hH x).2 (Nat.zero_le (i + 1))
      have hBcalY : B y z = (passageTime ω y z : ℝ) := by
        simpa [z, (hH y).1] using
          AhlbergHoffman.R418.isBusemann_calibration (hBus y) (hH y).2 (Nat.zero_le (j + 1))
      obtain ⟨q, hq, -, -⟩ := AhlbergHoffman.R418.Trap.exists_walk_of_ray (hH y) (j + 1)
      let p : grid.Walk x z := SimpleGraph.Walk.cons hxy q
      have hcost : (walkCost ω p : ℝ) = (passageTime ω x z : ℝ) := by
        dsimp [p, z]
        rw [Glue.walkCost_cons, NNReal.coe_add, hq]
        calc
          (ω ⟨s(x, y), hxy⟩ : ℝ) + (passageTime ω y (H y (j + 1)) : ℝ) =
              B x y + B y z := by rw [hweight, hBcalY]
          _ = B x z := (AhlbergHoffman.R418.isBusemann_add (hBus x) x y z).symm
          _ = (passageTime ω x z : ℝ) := hBcalX
      have hp : IsGeodesic ω p := by
        change walkCost ω p = passageTime ω x z
        exact_mod_cast hcost
      have hendpoint : p.getVert p.length = H x (i + 1) := by
        calc
          p.getVert p.length = z := by simp [p]
          _ = H x (i + 1) := hmeet.symm
      have hlen : 1 ≤ p.length := by
        simp [p, SimpleGraph.Walk.length_cons]
      obtain ⟨-, hpref⟩ := AhlbergHoffman.R418.Trap.walk_eq_ray_of_getVert_eq
        hω.2.2 hp (hH x) (j := p.length) le_rfl hendpoint
      have hfirst := hpref 1 (by omega)
      simpa [p] using hfirst
    · intro hy
      subst y
      obtain ⟨hadj, hgeoray⟩ := (hH x).2
      have hfirstAdj : grid.Adj x (H x 1) := by
        simpa [(hH x).1] using hadj 0
      have hgeoReal : (walkCost ω (raySegment (H x) hadj 0 1) : ℝ) =
          (passageTime ω x (H x 1) : ℝ) := by
        have h := hgeoray 0 1
        change walkCost ω (raySegment (H x) hadj 0 1) =
          passageTime ω (H x 0) (H x (0 + 1)) at h
        have h' : walkCost ω (raySegment (H x) hadj 0 1) = passageTime ω x (H x 1) := by
          simpa [(hH x).1] using h
        exact_mod_cast h'
      have hcost01 : (walkCost ω (raySegment (H x) hadj 0 1) : ℝ) =
          (ω ⟨s(x, H x 1), hfirstAdj⟩ : ℝ) := by
        rw [AhlbergHoffman.R418.Exist.walkCost_raySegment]
        simp [(hH x).1]
      have hpass : (passageTime ω x (H x 1) : ℝ) =
          (ω ⟨s(x, H x 1), hfirstAdj⟩ : ℝ) := by
        exact hgeoReal.symm.trans hcost01
      refine ⟨hfirstAdj, ?_⟩
      calc
        B x (H x 1) = (passageTime ω x (H x 1) : ℝ) := by
          simpa [(hH x).1] using
            AhlbergHoffman.R418.isBusemann_calibration (hBus x) (hH x).2 (Nat.zero_le 1)
        _ = (ω ⟨s(x, H x 1), hfirstAdj⟩ : ℝ) := hpass

end AhlbergHoffman.A2.PartA
