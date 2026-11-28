/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.T2GraphBase
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# The trajectories of the first-neighbour field lie in `𝓘_u^*(x)`

First step of the proof of the interior-graph proposition.

* `t2Graph_cons_mem_tightInterval` (concatenation): if `γ ∈ 𝓘_u^*(x)` has `γ_1 = y` and `γ' ∈ 𝓘_u^*(y)`, then
  `x · γ' ∈ 𝓘_u^*(x)`. Tight steps of an additive dominated cocycle form a geodesic ray
  (`mem_rays_of_isTightSuccessor`); the order constraints are conditions on ends, `end (x · γ') = end γ'`, the members
  are all-root ends, the cut rays `G_a(x)`, `G_a(y)` coalesce and applicability does not depend on the root.
* `ae_fieldRay_mem_tightInterval_route`: the first neighbour of `𝓘_u^*(y)` is attained by a ray of
  `𝓘_u^*(y)` (nonempty by `ae_tightInterval_nonempty_route`); by induction and concatenation, from every `y` some ray of `𝓘_u^*(y)` agrees with the
  trajectory `γ_u(y)` of the arrow field on its first `m + 1` vertices; these rays converge to the trajectory and
  `𝓘_u^*(x)` is closed.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- A step of a ray whose cocycle value is the passage time is a tight successor. -/
private theorem t2Traj_isTightSuccessor {ω : Config} {g : Ray} (hr : IsRay ω g) {B : Cocycle} (n : ℕ)
    (hB : B (g n) (g (n + 1)) = passageTime ω (g n) (g (n + 1))) :
    IsTightSuccessor ω B (g n) (g (n + 1)) := by
  obtain ⟨ha, hg⟩ := hr
  refine ⟨ha n, hB.trans ?_⟩
  have hh := congrArg ((↑) : NNReal → ℝ) (hg n 1)
  rw [R418.Exist.walkCost_raySegment] at hh
  simpa only [Finset.sum_range_one, add_zero] using hh.symm

/-- Adjacent vertices of the grid differ by one of the four unit steps. -/
theorem t2Graph_exists_unitStep {v w : Vertex} (h : grid.Adj v w) : ∃ d : Fin 4, w = v + unitStep d := by
  rw [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with h | h
    · exact ⟨0, by simp [unitStep, h]⟩
    · exact ⟨1, by simp [unitStep, h]⟩
  · rcases h with h | h
    · refine ⟨2, ?_⟩
      simp only [unitStep, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
      simp only [Matrix.cons_val]
      omega
    · refine ⟨3, ?_⟩
      simp only [unitStep, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
      simp only [Matrix.cons_val]
      omega

section Pointwise

variable {Ga Gb : Config → Vertex → Ray} {D : VarData} {F : Config → ℕ → Vertex → Ray} {ω : Config}

/-- Concatenation: `x · γ' ∈ 𝓘_u^*(x)` for `γ ∈ 𝓘_u^*(x)` with `γ_1 = y` and `γ' ∈ 𝓘_u^*(y)`. -/
theorem t2Graph_cons_mem_tightInterval (hω : T2GraphGood Ga Gb D F ω) {u : ℝ} (hu : u ∈ Ioo 0 (D.L ω))
    {x y : Vertex} {γ γ' : Ray} (hγ : γ ∈ tightInterval Ga D F ω u x) (hy : γ 1 = y)
    (hγ' : γ' ∈ tightInterval Ga D F ω u y) :
    (fun k => if k = 0 then x else γ' (k - 1)) ∈ tightInterval Ga D F ω u x := by
  obtain ⟨h0, ⟨hγr, hγt⟩, -, -⟩ := hγ
  obtain ⟨h0', ⟨hγ'r, hγ't⟩, hlow, hup⟩ := hγ'
  have hu' : u ∈ Icc 0 (D.L ω) := ⟨hu.1.le, hu.2.le⟩
  have hζ0 : (fun k => if k = 0 then x else γ' (k - 1) : Ray) 0 = x := by simp
  have hζs : ∀ k, (fun k => if k = 0 then x else γ' (k - 1) : Ray) (k + 1) = γ' k := by
    intro k; simp
  generalize hζ : (fun k => if k = 0 then x else γ' (k - 1) : Ray) = ζ at hζ0 hζs ⊢
  have hstep : ∀ k, IsTightSuccessor ω (D.b ω u) (ζ k) (ζ (k + 1)) := by
    intro k
    cases k with
    | zero =>
      have := t2Traj_isTightSuccessor hγr.2 (B := D.b ω u) 0 (hγt 0)
      rwa [hζ0, hζs, h0', ← hy, ← h0]
    | succ k =>
      rw [hζs k, hζs (k + 1)]
      exact t2Traj_isTightSuccessor hγ'r.2 k (hγ't k)
  obtain ⟨hray, hcal⟩ := PartA.mem_rays_of_isTightSuccessor (hω.path.additive u hu')
    (hω.path.dominated u hu') hstep
  have hcoal : Coalesce γ' ζ := ⟨0, 1, fun k => by simpa [add_comm] using (hζs k).symm⟩
  refine ⟨hζ0, ⟨hray, fun k => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
  · simpa using hcal k (k + 1) (Nat.le_succ k)
  · exact (endsLE_congr (hω.Ga_coal y x) (hω.F_coal i y x) hcoal).1
      (hlow i ((hω.lowerApplicable_iff x y i).1 hi))
  · exact (endsLE_congr (hω.Ga_coal y x) hcoal (hω.F_coal i y x)).1
      (hup i ((hω.upperApplicable_iff x y i).1 hi))

/-- The first neighbour of `𝓘_u^*(y)` is attained by a ray of `𝓘_u^*(y)`. -/
theorem t2Graph_exists_mem_istarArrow (hω : T2GraphGood Ga Gb D F ω) {u : ℝ}
    (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) (y : Vertex) :
    ∃ ρ ∈ tightInterval Ga D F ω u y, ρ 1 = y + unitStep (istarArrow Ga D F ω u y) := by
  obtain ⟨γ, hγ⟩ := t2Graph_tightInterval_nonempty hω hu y
  have h0 : γ 0 = y := hγ.1
  obtain ⟨d, hd⟩ := t2Graph_exists_unitStep (h0 ▸ hγ.2.1.1.2.1 0)
  exact exists_mem_firstNeighbour ⟨γ, hγ, d, hd⟩

/-- From every vertex `y` some ray of `𝓘_u^*(y)` agrees with the trajectory of the arrow field on its first
`m + 1` vertices. -/
private theorem t2Traj_prefix (hω : T2GraphGood Ga Gb D F ω) {u : ℝ}
    (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) (m : ℕ) :
    ∀ y : Vertex, ∃ ζ ∈ tightInterval Ga D F ω u y,
      ∀ i ≤ m, ζ i = fieldRay (istarArrow Ga D F) ω u y i := by
  induction m with
  | zero =>
    intro y
    obtain ⟨ζ, hζ⟩ := t2Graph_tightInterval_nonempty hω hu y
    refine ⟨ζ, hζ, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hζ.1
  | succ m ih =>
    intro y
    obtain ⟨ρ, hρ, hρ1⟩ := t2Graph_exists_mem_istarArrow hω hu y
    have hy1 : fieldRay (istarArrow Ga D F) ω u y 1 = y + unitStep (istarArrow Ga D F ω u y) := by
      rw [fieldRay, arrowPath_succ]
      rfl
    obtain ⟨ζ', hζ', hagree⟩ := ih (y + unitStep (istarArrow Ga D F ω u y))
    refine ⟨fun k => if k = 0 then y else ζ' (k - 1),
      t2Graph_cons_mem_tightInterval hω hu.2 hρ hρ1 hζ', fun i hi => ?_⟩
    cases i with
    | zero => simp [fieldRay_zero]
    | succ i =>
      have h1 := hagree i (by omega)
      have h2 := fieldRay_add (istarArrow Ga D F) ω u y 1 i
      rw [hy1] at h2
      simpa [h2, add_comm] using h1

/-- The trajectory of the arrow field lies in `𝓘_u^*(x)`, at one environment. -/
theorem t2Graph_fieldRay_mem_tightInterval (hω : T2GraphGood Ga Gb D F ω) {u : ℝ}
    (hu : u ∈ D.nodes ω ∩ Ioo 0 (D.L ω)) (x : Vertex) :
    fieldRay (istarArrow Ga D F) ω u x ∈ tightInterval Ga D F ω u x := by
  choose ζ hζ hagree using fun m => t2Traj_prefix hω hu m x
  refine (t2Graph_isClosed_tightInterval hω hu.2 x).mem_of_tendsto (f := ζ) (b := atTop) ?_
    (Eventually.of_forall hζ)
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with m hm
  exact (hagree m i hm).symm

end Pointwise

/-- Almost surely, for every `u ∈ K(ω) ∩ (0, 𝔏(ω))` and every `x`, the trajectory `γ_u(x)` of the arrow field
`istarArrow` lies in `𝓘_u^*(x; ω)`. -/
theorem ae_fieldRay_mem_tightInterval_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∀ᵐ ω ∂P, ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω), ∀ x : Vertex,
      fieldRay (istarArrow Ga D F) ω u x ∈ tightInterval Ga D F ω u x := by
  filter_upwards [ae_t2GraphGood P hP hab hGa hGb hD hF] with ω hω u hu x
  exact t2Graph_fieldRay_mem_tightInterval hω hu x

end AhlbergHoffman.A2.PartE
