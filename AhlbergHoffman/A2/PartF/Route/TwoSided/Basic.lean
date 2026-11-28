/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux

/-!
# The horizontal reflection is exact

Proof of `reflect_isBigeodesic_busemannLinearTo_iff`. The configuration
`Hc ω = reflectConfig (rotateConfig (rotateConfig ω))` is `ω` transported by the grid automorphism
`H : (x₁, x₂) ↦ (-x₁, x₂)` (`PartA.configMap`), an involution; the transport lemmas of
`PartA.SlopeSymmetryAux` (passage times, rays, Busemann functions) give the five clauses, and the
last one uses `Hs ρ (toPlane y) = ρ (toPlane (H y))` and `‖toPlane (H y)‖ = ‖toPlane y‖`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace TwoSidedAux

/-- The horizontal reflection `(x₁, x₂) ↦ (-x₁, x₂)` of `ℤ²`, as an automorphism of the grid. -/
def gridHRefl : grid ≃g grid where
  toFun x := (-x.1, x.2)
  invFun x := (-x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.coe_fn_mk, Prod.mk_add_mk, Prod.mk.injEq,
      ne_eq]
    omega

theorem gridHRefl_apply (x : Vertex) : gridHRefl x = (-x.1, x.2) := rfl

theorem gridHRefl_gridHRefl (x : Vertex) : gridHRefl (gridHRefl x) = x := by
  simp [gridHRefl_apply]

/-- `Hc ω` is the configuration transported by the horizontal reflection. -/
theorem reflectConfig_rotateConfig_rotateConfig (ω : Config) :
    AhlbergHoffman.A2.reflectConfig
      (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)) =
      PartA.configMap gridHRefl ω := by
  funext e
  change ω (gridRot.mapEdgeSet (gridRot.mapEdgeSet (gridRefl.mapEdgeSet e))) =
    ω (gridHRefl.mapEdgeSet e)
  congr 1
  apply Subtype.ext
  change Sym2.map gridRot (Sym2.map gridRot (Sym2.map gridRefl e.1)) = Sym2.map gridHRefl e.1
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext x
  simp [gridRot, gridRefl, gridHRefl]

theorem configMap_gridHRefl_gridHRefl (ω : Config) :
    PartA.configMap gridHRefl (PartA.configMap gridHRefl ω) = ω := by
  funext e
  change ω (gridHRefl.mapEdgeSet (gridHRefl.mapEdgeSet e)) = ω e
  congr 1
  apply Subtype.ext
  change Sym2.map gridHRefl (Sym2.map gridHRefl e.1) = e.1
  rw [Sym2.map_map]
  have h : (⇑gridHRefl ∘ ⇑gridHRefl) = id := funext gridHRefl_gridHRefl
  rw [h, Sym2.map_id]
  rfl

theorem passageTime_configMap_gridHRefl (ω : Config) (x y : Vertex) :
    passageTime (PartA.configMap gridHRefl ω) (gridHRefl x) (gridHRefl y) = passageTime ω x y := by
  rw [PartA.passageTime_configMap, gridHRefl_gridHRefl, gridHRefl_gridHRefl]

theorem passageTime_configMap_gridHRefl_right (ω : Config) (x y : Vertex) :
    passageTime (PartA.configMap gridHRefl ω) x (gridHRefl y) = passageTime ω (gridHRefl x) y := by
  rw [PartA.passageTime_configMap, gridHRefl_gridHRefl]

theorem mem_rays_configMap_gridHRefl_iff (ω : Config) (x : Vertex) (g : Ray) :
    (fun n => gridHRefl (g n)) ∈ rays (PartA.configMap gridHRefl ω) (gridHRefl x) ↔
      g ∈ rays ω x := by
  constructor
  · intro h
    have h' := PartA.mem_rays_map_configMap gridHRefl ω h
    simpa only [gridHRefl_gridHRefl] using h'
  · intro h
    refine PartA.mem_rays_map_configMap gridHRefl (PartA.configMap gridHRefl ω) ?_
    rw [configMap_gridHRefl_gridHRefl]
    exact h

theorem isRay_configMap_gridHRefl_iff (ω : Config) (g : Ray) :
    IsRay (PartA.configMap gridHRefl ω) (fun n => gridHRefl (g n)) ↔ IsRay ω g := by
  have h := mem_rays_configMap_gridHRefl_iff ω (g 0) g
  exact ⟨fun hg => (h.1 ⟨rfl, hg⟩).2, fun hg => (h.2 ⟨rfl, hg⟩).2⟩

theorem isBigeodesic_configMap_gridHRefl_iff (ω : Config) (q : ℤ → Vertex) :
    IsBigeodesic (PartA.configMap gridHRefl ω) (fun n => gridHRefl (q n)) ↔ IsBigeodesic ω q := by
  unfold IsBigeodesic
  refine forall_congr' fun i => ?_
  exact isRay_configMap_gridHRefl_iff ω (fun k : ℕ => q (i + k))

theorem isBusemann_configMap_gridHRefl_iff (ω : Config) (g : Ray) (B : Vertex → Vertex → ℝ) :
    IsBusemann (PartA.configMap gridHRefl ω) (fun n => gridHRefl (g n))
        (fun x y => B (gridHRefl x) (gridHRefl y)) ↔ IsBusemann ω g B := by
  unfold IsBusemann
  constructor
  · intro h x y
    have := h (gridHRefl x) (gridHRefl y)
    simpa only [passageTime_configMap_gridHRefl, gridHRefl_gridHRefl] using this
  · intro h x y
    have := h (gridHRefl x) (gridHRefl y)
    simpa only [passageTime_configMap_gridHRefl_right] using this

theorem gridHRefl_zero : gridHRefl 0 = 0 := rfl

theorem planeRefl_planeRot_planeRot_toPlane (y : Vertex) :
    planeRefl (planeRot (planeRot (toPlane y))) = toPlane (gridHRefl y) := by
  ext i
  fin_cases i <;> simp [planeRefl, planeRot, toPlane, gridHRefl_apply]

theorem norm_toPlane_gridHRefl (y : Vertex) : ‖toPlane (gridHRefl y)‖ = ‖toPlane y‖ := by
  rw [← planeRefl_planeRot_planeRot_toPlane, ← reflL_eq_planeRefl, norm_reflL,
    PartA.norm_planeRot, PartA.norm_planeRot]

theorem busemannLinearTo_configMap_gridHRefl_iff (ω : Config) (g : Ray) (ρ ρ' : Slope)
    (hρ : ∀ u, ρ' u = ρ (planeRefl (planeRot (planeRot u)))) :
    BusemannLinearTo (PartA.configMap gridHRefl ω) (fun n => gridHRefl (g n)) ρ' ↔
      BusemannLinearTo ω g ρ := by
  have hρ' : ∀ y : Vertex, ρ' (toPlane y) = ρ (toPlane (gridHRefl y)) := fun y => by
    rw [hρ, planeRefl_planeRot_planeRot_toPlane]
  constructor
  · rintro ⟨B, hB, hT⟩
    refine ⟨fun x y => B (gridHRefl x) (gridHRefl y), ?_, ?_⟩
    · refine (isBusemann_configMap_gridHRefl_iff ω g _).1 ?_
      simpa only [gridHRefl_gridHRefl] using hB
    · refine (hT.comp gridHRefl.injective.tendsto_cofinite).congr fun y => ?_
      simp only [Function.comp_apply, hρ', gridHRefl_gridHRefl, norm_toPlane_gridHRefl,
        gridHRefl_zero]
  · rintro ⟨B, hB, hT⟩
    refine ⟨fun x y => B (gridHRefl x) (gridHRefl y),
      (isBusemann_configMap_gridHRefl_iff ω g B).2 hB, ?_⟩
    refine (hT.comp gridHRefl.injective.tendsto_cofinite).congr fun y => ?_
    simp only [Function.comp_apply, hρ', norm_toPlane_gridHRefl, gridHRefl_zero]

end TwoSidedAux

open TwoSidedAux in
/-- **The horizontal reflection is exact**: the horizontal reflection `Hc` of the
configuration carries passage times, rays, bigeodesics, Busemann functions and Busemann linearity
to the reflected objects, exactly and for every `ω`. -/
theorem Route.F458 : Stmt.F458 := by
  intro Hv hHv Hr hHr Hc hHc Hs hHs ω
  have hv : Hv = ⇑gridHRefl := funext fun x => hHv x
  have hr : ∀ g, Hr g = fun n => gridHRefl (g n) := fun g => funext fun n => by rw [hHr, hv]
  have hc : ∀ ω, Hc ω = PartA.configMap gridHRefl ω := fun ω => by
    rw [hHc]
    exact reflectConfig_rotateConfig_rotateConfig ω
  subst hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hc]
    exact passageTime_configMap_gridHRefl ω x y
  · intro g x
    rw [hr g, hc]
    exact mem_rays_configMap_gridHRefl_iff ω x g
  · intro q
    rw [hc]
    exact isBigeodesic_configMap_gridHRefl_iff ω q
  · intro g B
    rw [hr g, hc]
    exact isBusemann_configMap_gridHRefl_iff ω g B
  · intro g ρ
    rw [hr g, hc]
    exact busemannLinearTo_configMap_gridHRefl_iff ω g ρ (Hs ρ) (hHs ρ)

end AhlbergHoffman.A2.PartF
