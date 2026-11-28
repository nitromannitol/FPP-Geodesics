/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartE.Infra.Excess.Lowering
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartB.TransferAux.Extremum
public import AhlbergHoffman.A2.PartB.TransferAux.RayForce

/-!
# Proofs for the lowered configuration

* `excess_ray_index_le_of_boxEdge_route`: the prefix `g[0, j + 1]` of a ray is a simple geodesic between
  two points of the box, so `j + 1 ≤ L · 2n`;
* `excess_lowered_ray_stable_route`: `g` is a ray of the lowered configuration, `T'(x, g_m) = T(x, g_m) - d`
  for `m ≥ j + 1`, and the Busemann function moves by at most `d ≤ 2d`;
* `excess_lowered_cyl_subset_route`: a ray of the lowered configuration which traverses the lowered edge
  has an `e`-avoiding geodesic prefix to the first visited endpoint, which is then the unique `ω`-geodesic
  `g[0, j]`, so it agrees with `g` up to `j`; hence a ray of `Cyl_x(P₁; ω')` avoids `e` (the metric property of `ω'`
  is not needed).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The ray prefix `g[0, j + 1]` is a simple geodesic between
points of the box `K_{2n}`, so it has at most `L · 2n` edges. -/
theorem excess_ray_index_le_of_boxEdge_route {ω : Config} (hω : IsMetricConfig ω) {g : Ray}
    (hg : g ∈ rays ω 0) {n : ℕ} {L : ℝ}
    (hlen : ∀ x y : Vertex, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    {e : Edge} (he : PartB.IsBoxEdge (2 * n) e) {j : ℕ} (hj : s(g j, g (j + 1)) = (e : Sym2 Vertex)) :
    (j : ℝ) + 1 ≤ L * ((2 * n : ℕ) : ℝ) := by
  obtain ⟨p, hp, hplen, -⟩ := R418.Trap.exists_walk_of_ray hg (j + 1)
  have hpath : p.IsPath := Glue.isPath_of_isGeodesic hω.1 hp
  have h0 : max |(0 : Vertex).1| |(0 : Vertex).2| ≤ ((2 * n : ℕ) : ℤ) := by
    simp
  have hq : max |(g (j + 1)).1| |(g (j + 1)).2| ≤ ((2 * n : ℕ) : ℤ) :=
    he (g (j + 1)) (by rw [← hj]; exact Sym2.mem_mk_right _ _)
  have h := hlen 0 (g (j + 1)) h0 hq p hpath hp
  rw [hplen] at h
  push_cast at h ⊢
  exact h

/-- Ray stability under lowering one edge of the ray. -/
theorem excess_lowered_ray_stable_route {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {g : Ray}
    (hg : g ∈ rays ω x) {e : Edge} {j : ℕ} (he : s(g j, g (j + 1)) = (e : Sym2 Vertex)) {s : ℝ≥0}
    (hs : s ≤ ω e) :
    ∃ hg' : g ∈ rays (lowerEdge ω e s) x,
      (∀ m : ℕ, j + 1 ≤ m →
        (passageTime (lowerEdge ω e s) x (g m) : ℝ) = passageTime ω x (g m) - ((ω e : ℝ) - s)) ∧
      ∀ z : Vertex, |rayBusemann (lowerEdge ω e s) g x z hg' - rayBusemann ω g x z hg| ≤
        2 * ((ω e : ℝ) - s) := by
  have hg' : g ∈ rays (lowerEdge ω e s) x := by
    rw [fusLow_lowerEdge_eq]
    exact PartB.Transfer.mem_rays_update_of_edge hω hs hg he
  have hT : ∀ m : ℕ, j + 1 ≤ m →
      (passageTime (lowerEdge ω e s) x (g m) : ℝ) = passageTime ω x (g m) - ((ω e : ℝ) - s) := by
    intro m hm
    rw [fusLow_lowerEdge_eq]
    exact passageTime_update_ray_of_edge hω hs hg he hm
  refine ⟨hg', hT, fun z => ?_⟩
  have hd := fusLow_sub_nonneg hs
  have hA := tendsto_rayBusemann (ω := ω) (z := z) hg
  have hA' := tendsto_rayBusemann (ω := lowerEdge ω e s) (z := z) hg'
  have hdiff := (continuous_abs.tendsto _).comp (hA'.sub hA)
  refine le_of_tendsto hdiff (eventually_atTop.2 ⟨j + 1, fun k hk => ?_⟩)
  have h1 := hT k hk
  have h2 : (passageTime (lowerEdge ω e s) z (g k) : ℝ) ≤ passageTime ω z (g k) := by
    exact_mod_cast fusLow_T_le hs z (g k)
  have h3 := fusLow_T_ge hs z (g k)
  simp only [Function.comp_apply]
  rw [abs_le]
  constructor <;> linarith

/-- If a geodesic walk of `ω` ending at a vertex of the ray `g` follows a path `ρ`, then it is the prefix
`g[0, n]`: its length is `n` and `ρ` agrees with `g` up to `n`. -/
private theorem excessLowered_agree_of_geodesic {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {g : Ray} (hg : g ∈ rays ω x) {ρ : Ray} {l n : ℕ} (p : grid.Walk x (ρ l)) (hp : IsGeodesic ω p)
    (hlen : p.length = l) (hagree : ∀ i ≤ l, p.getVert i = ρ i) (hn : ρ l = g n) :
    l = n ∧ ∀ k ≤ l, ρ k = g k := by
  obtain ⟨hg0, hadj, hgg⟩ := hg
  have hq : IsGeodesic ω (p.copy hg0.symm hn) := by
    unfold IsGeodesic
    rw [Glue.walkCost_copy]
    have := hp
    unfold IsGeodesic at this
    rw [this, hg0, hn]
  have heq := Glue.eq_rayPrefix_of_isGeodesic hω.2.2 hadj hgg n (p.copy hg0.symm hn) hq
  have hl := congrArg SimpleGraph.Walk.length heq
  rw [SimpleGraph.Walk.length_copy, Glue.length_rayPrefix, hlen] at hl
  subst hl
  refine ⟨rfl, fun k hk => ?_⟩
  have hv := congrArg (fun q => SimpleGraph.Walk.getVert q k) heq
  simp only [SimpleGraph.Walk.getVert_copy] at hv
  rw [R418.Trap.getVert_rayPrefix g hadj hk, hagree k hk] at hv
  exact hv

/-- A ray of the lowered configuration which traverses the lowered edge `e` agrees with the ray `g` of `ω` (which
traverses `e` at index `j`) up to index `j`: its `e`-avoiding prefix to the first visited endpoint of `e` is an
`ω`-geodesic, hence the unique one. -/
private theorem excessLowered_agree_of_uses {ω : Config} (hω : IsMetricConfig ω) {x : Vertex}
    {g : Ray} (hg : g ∈ rays ω x) {e : Edge} {j : ℕ} (he : s(g j, g (j + 1)) = (e : Sym2 Vertex))
    {s : ℝ≥0} (hs : s ≤ ω e) {ρ : Ray} (hρ' : ρ ∈ rays (lowerEdge ω e s) x)
    (huse : RayUsesEdge ρ e) : ∀ k ≤ j, ρ k = g k := by
  classical
  have hl₀ : s(ρ (Nat.find huse), ρ (Nat.find huse + 1)) = (e : Sym2 Vertex) := Nat.find_spec huse
  have hmin : ∀ l < Nat.find huse, s(ρ l, ρ (l + 1)) ≠ (e : Sym2 Vertex) :=
    fun l hl => Nat.find_min huse hl
  obtain ⟨p, hp, hplen, hagree⟩ := R418.Trap.exists_walk_of_ray hρ' (Nat.find huse)
  have hnot : (e : Sym2 Vertex) ∉ p.edges := by
    intro hmem
    obtain ⟨l, hl, hle⟩ := R418.Trap.exists_getVert_of_mem_edges p hmem
    rw [hagree l (by omega), hagree (l + 1) (by omega)] at hle
    exact hmin l (by omega) hle
  rw [fusLow_lowerEdge_eq] at hp
  have hp0 : IsGeodesic ω p := PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs hp hnot
  have hagree' : ∀ i ≤ Nat.find huse, p.getVert i = ρ i := fun i hi => hagree i hi
  rcases Sym2.eq_iff.1 (hl₀.trans he.symm) with ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨hlj, hag⟩ := excessLowered_agree_of_geodesic hω hg p hp0 hplen hagree' h1
    rw [← hlj]
    exact hag
  · exfalso
    obtain ⟨hlj, hag⟩ := excessLowered_agree_of_geodesic hω hg p hp0 hplen hagree' h1
    apply hmin j (by omega)
    rw [hag j (by omega), hag (j + 1) (by omega)]
    exact he

/-- The cylinder does not grow under lowering. -/
theorem excess_lowered_cyl_subset_route {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {g : Ray}
    (hg : g ∈ rays ω x) {e : Edge} {j : ℕ} (he : s(g j, g (j + 1)) = (e : Sym2 Vertex)) {s : ℝ≥0}
    (hs : s ≤ ω e) {P₁ : List Vertex} (hj : P₁.length ≤ j) (hP₁ : pathPrefix g P₁.length ≠ P₁) :
    ∀ ρ ∈ cyl (lowerEdge ω e s) x P₁, ¬ RayUsesEdge ρ e ∧ ρ ∈ cyl ω x P₁ ∧
      ∀ i k : ℕ, i ≤ k →
        passageTime (lowerEdge ω e s) (ρ i) (ρ k) = passageTime ω (ρ i) (ρ k) := by
  intro ρ hρ
  obtain ⟨hρ', hP⟩ := hρ
  have havoid : ¬ RayUsesEdge ρ e := by
    intro huse
    have hag := excessLowered_agree_of_uses hω hg he hs hρ' huse
    refine hP₁ (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
    rw [getElem_pathPrefix, ← hP i hi2]
    exact (hag (i + 1) (by omega)).symm
  have havoid' : ∀ l, s(ρ l, ρ (l + 1)) ≠ (e : Sym2 Vertex) := fun l hl => havoid ⟨l, hl⟩
  have hρ'' : ρ ∈ rays (Function.update ω e s) x := by
    rwa [fusLow_lowerEdge_eq] at hρ'
  refine ⟨havoid, ⟨PartB.Transfer.mem_rays_of_update_avoids hs hρ'' havoid', hP⟩, ?_⟩
  intro i k hik
  obtain ⟨p, hp, hplen, hagree⟩ := PartB.Transfer.exists_segment_of_ray hρ'' hik
  have hnot : (e : Sym2 Vertex) ∉ p.edges := by
    intro hmem
    obtain ⟨l, hl, hle⟩ := R418.Trap.exists_getVert_of_mem_edges p hmem
    rw [hagree l (by omega), hagree (l + 1) (by omega)] at hle
    exact havoid' (i + l) hle
  have hgeo : IsGeodesic ω p := PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs hp hnot
  have h1 : passageTime (Function.update ω e s) (ρ i) (ρ k) = walkCost (Function.update ω e s) p := hp.symm
  have h2 : passageTime ω (ρ i) (ρ k) = walkCost ω p := hgeo.symm
  rw [fusLow_lowerEdge_eq, h1, h2, PartB.Transfer.walkCost_update_eq_of_not_mem_edges p hnot]

end AhlbergHoffman.A2.PartE
