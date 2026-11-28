/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.NearestParams
public import AhlbergHoffman.A2.PartE.Route.PhaseMonotone
public import AhlbergHoffman.A2.PartB.CornerFlux.CommonLattice

/-!
# Phase confinement of the graph rays

For `ω ∈ Ω`, a good time `t`, a level `s` and a vertex `x`: if `a_t(x) > s` every vertex of `γ_{t^+}(x; ω)` has
`a_t > s`, and if `a_t(x) < s` every vertex of `γ_{t^-}(x; ω)` has `a_t < s`.

* `sidePhase_differentiableAt_coordinate`: at a good time every coordinate `r ↦ b_r(x, y)` is differentiable (the
  positively oriented edges are, by the definition of `𝒟(ω)`; the rest is additivity along a lattice walk);
* `sidePhase_rightParam_eq_tUpper`, `sidePhase_leftParam_eq_tLower`: the nearest parameters of the closed set
  `cl {τ_n}` are `t^±` (the closure of the selected parameters contains `0` and `𝔏`);
* `sideRay_phase_route`: the phase confinement. The graph ray `γ_{t^+}(x)` is `b_{t^+}`-tight (`hΩ.graph_tight`, at the node
  `t^+ ∈ K ∩ (0, 𝔏)`), and the profile is nondecreasing along `b_{t^+}`-tight rays
  (`profile_le_along_tight_rightParam`, from the parametrization lemma on the gap `(t^-, t^+)` and its tight maximum at a node).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Coordinates

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle} {τ : ℕ → ℝ} {σ : ℕ → Ray}
  {Ba Bb : Cocycle}

/-- At a parameter where every positively oriented edge coordinate is differentiable, every coordinate
`r ↦ b_r(x, y)` is differentiable. -/
theorem sidePhase_differentiableAt_coordinate (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (ht : t ∈ Ioo 0 L) (hedge : ∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (B r) e) t)
    (x y : Vertex) : DifferentiableAt ℝ (fun r => B r x y) t := by
  have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hadj : ∀ {u v : Vertex}, grid.Adj u v → DifferentiableAt ℝ (fun r => B r u v) t := by
    intro u v huv
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_edgeIndex_of_adj huv
    · exact hedge e
    · have heq : (fun r => B r (edgeHead e) e.1) =ᶠ[𝓝 t] fun r => -edgeValue (B r) e := by
        filter_upwards [hnhds] with r hr
        exact (hp.additive r hr).reverse _ _
      exact ((hedge e).neg).congr_of_eventuallyEq heq
  have hconn : grid.Connected := by
    rw [Glue.grid_eq_squareLattice]
    exact Planar.squareLattice_connected
  have hwalk : ∀ {u v : Vertex} (q : grid.Walk u v), DifferentiableAt ℝ (fun r => B r u v) t := by
    intro u v q
    induction q with
    | @nil w =>
      have : (fun r => B r w w) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with r hr
        exact (hp.additive r hr).self w
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq this
    | @cons a c d hac q ih =>
      have heq : (fun r => B r a d) =ᶠ[𝓝 t] fun r => B r a c + B r c d := by
        filter_upwards [hnhds] with r hr
        exact (hp.additive r hr) a c d
      exact ((hadj hac).add ih).congr_of_eventuallyEq heq
  obtain ⟨q⟩ := hconn.preconnected x y
  exact hwalk q

end Coordinates

section Nearest

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {D : VarData}

/-- The closed parameter set `K(ω)` is the closure of the selected parameters. -/
theorem sidePhase_nodes_eq_closure_range
    (hV : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))) :
    D.nodes ω = closure (range (D.τ ω)) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro y (rfl | rfl | hy)
    · exact hV.lower_param_mem
    · exact hV.upper_param_mem
    · exact subset_closure hy
  · exact fun y hy => mem_insert_of_mem _ (mem_insert_of_mem _ hy)

theorem sidePhase_rightParam_eq_tUpper
    (hV : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)))
    {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) :
    rightParam (closure (range (D.τ ω))) t = D.tUpper ω t ht := by
  have hK := sidePhase_nodes_eq_closure_range hV
  unfold rightParam VarData.tUpper
  congr 1
  ext r
  simp only [mem_ofPred_eq, mem_inter_iff, hK, mem_Icc]
  exact ⟨fun h => ⟨h.1, h.2, (hV.params_bounded h.1).2⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem sidePhase_leftParam_eq_tLower
    (hV : VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω)))
    {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) :
    leftParam (closure (range (D.τ ω))) t = D.tLower ω t ht := by
  have hK := sidePhase_nodes_eq_closure_range hV
  unfold leftParam VarData.tLower
  congr 1
  ext r
  simp only [mem_ofPred_eq, mem_inter_iff, hK, mem_Icc]
  exact ⟨fun h => ⟨h.1, (hV.params_bounded h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end Nearest

/-- **Phase confinement of the graph rays.** For `ω ∈ Ω_**`, a good time `t ∈ 𝒟(ω)`, a level `s` and a vertex `x`: if `a_t(x) > s`, every vertex of
`γ_{t^+}(x; ω)` has `a_t > s`; if `a_t(x) < s`, every vertex of `γ_{t^-}(x; ω)` has `a_t < s`. -/
theorem sideRay_phase_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
    {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ω : Config} (hω : ω ∈ Ω)
    {t : ℝ} (ht : t ∈ D.goodTimes ω) (s : ℝ) (x : Vertex) :
    (s < Profile D.b ω t x → ∀ k : ℕ,
        s < Profile D.b ω t (fieldRay G ω (D.tUpper ω t (Ioo_subset_Icc_self ht.1)) x k)) ∧
      (Profile D.b ω t x < s → ∀ k : ℕ,
        Profile D.b ω t (fieldRay G ω (D.tLower ω t (Ioo_subset_Icc_self ht.1)) x k) < s) := by
  have hV := hΩ.path ω hω
  have hti : t ∈ Icc 0 (D.L ω) := Ioo_subset_Icc_self ht.1
  have hdiff : ∀ y, DifferentiableAt ℝ (fun r => D.b ω r 0 y) t := fun y =>
    sidePhase_differentiableAt_coordinate hV ht.1 ht.2.1 0 y
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  constructor
  · intro hs k
    have hg : TightFor ω (D.b ω (rightParam (closure (range (D.τ ω))) t))
        (fieldRay G ω (D.tUpper ω t hti) x) := by
      rw [sidePhase_rightParam_eq_tUpper hV hti]
      exact (hΩ.graph_tight ω hω _ hup x).1
    exact lt_profile_along_tight_rightParam hV ht.1 hdiff hg hs k
  · intro hs k
    have hg : TightFor ω (D.b ω (leftParam (closure (range (D.τ ω))) t))
        (fieldRay G ω (D.tLower ω t hti) x) := by
      rw [sidePhase_leftParam_eq_tLower hV hti]
      exact (hΩ.graph_tight ω hω _ hlow x).1
    exact profile_lt_along_tight_leftParam hV ht.1 hdiff hg hs k

end AhlbergHoffman.A2.PartE
