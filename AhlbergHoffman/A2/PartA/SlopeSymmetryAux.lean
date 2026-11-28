/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.SymmetryAux
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily

/-!
# Transport of canonical families by lattice symmetries
-/

@[expose] public section

open MeasureTheory Filter

namespace AhlbergHoffman.A2.PartA

/-- The configuration map induced by a graph automorphism. -/
def configMap (f : grid ≃g grid) (ω : Config) : Config := fun e => ω (f.mapEdgeSet e)

theorem measurable_configMap (f : grid ≃g grid) : Measurable (configMap f) := by
  apply measurable_pi_iff.2
  intro e
  exact measurable_pi_apply (f.mapEdgeSet e)

theorem passageTime_configMap (f : grid ≃g grid) (ω : Config) (u v : ℤ × ℤ) :
    passageTime (configMap f ω) u v = passageTime ω (f u) (f v) :=
  passageTime_mapEdgeSet f ω u v

theorem walkCost_map_configMap (f : grid ≃g grid) (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) :
    walkCost ω (p.map f.toHom) = walkCost (configMap f ω) p := by
  simp only [walkCost, SimpleGraph.Walk.darts_map, List.map_map]
  congr 1

/-- A finite minimizing segment remains minimizing under the corresponding graph symmetry. -/
theorem isGeodesic_map_configMap (f : grid ≃g grid) (ω : Config) {u v : ℤ × ℤ}
    (p : grid.Walk u v) (hp : IsGeodesic (configMap f ω) p) :
    IsGeodesic ω (p.map f.toHom) := by
  change walkCost ω (p.map f.toHom) = passageTime ω (f u) (f v)
  rw [walkCost_map_configMap, ← passageTime_configMap]
  exact hp

/-- The image of a ray under a graph symmetry is a ray in the correspondingly transported
configuration. -/
theorem mem_rays_map_configMap (f : grid ≃g grid) (ω : Config) {u : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays (configMap f ω) u) :
    (fun k => f (g k)) ∈ rays ω (f u) := by
  rcases hg with ⟨hg0, hg⟩
  rcases hg with ⟨hadj, hgeo⟩
  let hadj' : ∀ k, grid.Adj (f (g k)) (f (g (k + 1))) :=
    fun k => f.toHom.map_adj (hadj k)
  refine ⟨?_, ⟨hadj', ?_⟩⟩
  · simpa using congrArg f hg0
  · intro i n
    have hseg : (raySegment g hadj i n).map f.toHom =
        raySegment (fun k => f (g k)) hadj' i n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change ((raySegment g hadj i n).concat (hadj (i + n))).map f.toHom =
          (raySegment (fun k => f (g k)) hadj' i n).concat (hadj' (i + n))
        rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.map_append, ih]
        simp only [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.map_cons,
          SimpleGraph.Walk.map_nil]
    rw [← hseg]
    exact isGeodesic_map_configMap f ω _ (hgeo i n)

/-- Busemann functions transport by applying the inverse lattice symmetry to their two
arguments. -/
theorem isBusemann_map_configMap (f : grid ≃g grid) (ω : Config) {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann (configMap f ω) g B) :
    IsBusemann ω (fun k => f (g k)) (fun u v => B (f.symm u) (f.symm v)) := by
  intro u v
  simpa only [passageTime_configMap, RelIso.apply_symm_apply] using hB (f.symm u) (f.symm v)

/-- An additive graph automorphism fixing the origin conjugates lattice shifts by its inverse. -/
theorem configMap_latticeShift (f : grid ≃g grid)
    (hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y)
    (z : ℤ × ℤ) (ω : Config) :
    configMap f (latticeShift z ω) = latticeShift (f.symm z) (configMap f ω) := by
  funext e
  apply congrArg ω
  apply Subtype.ext
  change Sym2.map (fun x => x + z) (Sym2.map f e.1) =
    Sym2.map f (Sym2.map (fun x => x + f.symm z) e.1)
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext x
  change f x + z = f (x + f.symm z)
  rw [hadd, RelIso.apply_symm_apply]

theorem gridRot_mapEdgeSet_three (e : Edge) :
    gridRot.mapEdgeSet (gridRot.mapEdgeSet (gridRot.mapEdgeSet e)) = gridRot.symm.mapEdgeSet e := by
  apply Subtype.ext
  change Sym2.map gridRot (Sym2.map gridRot (Sym2.map gridRot e.1)) = Sym2.map gridRot.symm e.1
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext x
  simp [gridRot]

theorem rotateConfig_three (ω : Config) :
    rotateConfig (rotateConfig (rotateConfig ω)) = configMap gridRot.symm ω := by
  funext e
  change ω (gridRot.mapEdgeSet (gridRot.mapEdgeSet (gridRot.mapEdgeSet e))) =
    ω (gridRot.symm.mapEdgeSet e)
  rw [gridRot_mapEdgeSet_three]

theorem measurePreserving_configMap_gridRot_symm {P : Measure Config}
    (hrot : MeasurePreserving rotateConfig P P) :
    MeasurePreserving (configMap gridRot.symm) P P := by
  have hthree : MeasurePreserving
      (fun ω : Config => rotateConfig (rotateConfig (rotateConfig ω))) P P :=
    hrot.comp (hrot.comp hrot)
  apply hthree.congr (measurable_configMap gridRot.symm)
  filter_upwards [] with ω
  exact rotateConfig_three ω

noncomputable def planeRotL : Plane →L[ℝ] Plane :=
  (-rotInvL).mkContinuous 1 (by
    intro x
    simp [norm_rotInvL])

theorem planeRotL_apply (x : Plane) : planeRotL x = planeRot x := by
  rw [Convex.eq_iff]
  simp [planeRotL, rotInvL_apply, planeRot]

theorem gridRot_symm_add (x y : ℤ × ℤ) :
    gridRot.symm (x + y) = gridRot.symm x + gridRot.symm y := by
  simp [gridRot]
  ring

theorem toPlane_gridRot (z : ℤ × ℤ) : toPlane (gridRot z) = planeRot (toPlane z) := by
  simp [gridRot, toPlane, planeRot]

theorem norm_planeRot (x : Plane) : ‖planeRot x‖ = ‖x‖ := by
  have h := norm_rotInvL (planeRot x)
  rw [rotInvL_planeRot] at h
  exact h.symm

private theorem symm_add (f : grid ≃g grid)
    (hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y) (x y : ℤ × ℤ) :
    f.symm (x + y) = f.symm x + f.symm y := by
  apply f.injective
  rw [RelIso.apply_symm_apply, hadd, RelIso.apply_symm_apply, RelIso.apply_symm_apply]

private theorem map_sub (f : grid ≃g grid) (hf0 : f 0 = 0)
    (hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y) (x y : ℤ × ℤ) :
    f (x - y) = f x - f y := by
  have hneg : f (-y) = -f y := by
    have h := hadd y (-y)
    rw [add_neg_cancel] at h
    have h' : f y + f (-y) = 0 := by simpa [hf0] using h.symm
    calc
      f (-y) = (f y + f (-y)) - f y := by abel
      _ = 0 - f y := by rw [h']
      _ = -f y := by simp
  rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]

theorem isCanonicalFamily_map_configMap {P : Measure Config} [IsProbabilityMeasure P]
    (f : grid ≃g grid) (hf0 : f 0 = 0)
    (hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y)
    (L : Plane →L[ℝ] Plane)
    (hplane : ∀ z : ℤ × ℤ, toPlane (f.symm z) = L (toPlane z))
    (hnorm : ∀ z : ℤ × ℤ, ‖toPlane (f.symm z)‖ = ‖toPlane z‖)
    (hmp : MeasurePreserving (configMap f) P P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) :
    IsCanonicalFamily P (fun ω x k => f (G (configMap f ω) (f.symm x) k)) (r.comp L) := by
  let G' : Config → ℤ × ℤ → ℕ → ℤ × ℤ :=
    fun ω x k => f (G (configMap f ω) (f.symm x) k)
  have hsymm0 : f.symm 0 = 0 := by
    apply f.injective
    simp [hf0]
  have hGmeas : Measurable G' := by
    apply measurable_pi_iff.2
    intro x
    apply measurable_pi_iff.2
    intro k
    have hcoord : Measurable (fun η => G η (f.symm x) k) :=
      (measurable_pi_iff.mp ((measurable_pi_iff.mp hG.1.1) (f.symm x))) k
    exact (measurable_of_countable f).comp (hcoord.comp (measurable_configMap f))
  have hGrays : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G' ω x ∈ rays ω x := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hG.1.2.1] with ω hω x
    simpa only [G', RelIso.apply_symm_apply] using
      mem_rays_map_configMap f ω (hω (f.symm x))
  have hGcov : ∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ,
      G' (latticeShift z ω) x = fun k => G' ω (x + z) k - z := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hG.1.2.2.1] with ω hω x z
    have hc := hω (f.symm x) (f.symm z)
    funext k
    change f (G (configMap f (latticeShift z ω)) (f.symm x) k) =
      f (G (configMap f ω) (f.symm (x + z)) k) - z
    rw [configMap_latticeShift f hadd z ω]
    rw [hc, symm_add f hadd x z]
    have hsub := map_sub f hf0 hadd (G (configMap f ω) (f.symm x + f.symm z) k) (f.symm z)
    rw [RelIso.apply_symm_apply] at hsub
    simpa only [Function.comp_apply] using hsub
  have hGcoal : ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, Coalesce (G' ω x) (G' ω y) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hG.1.2.2.2] with ω hω x y
    rcases hω (f.symm x) (f.symm y) with ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    intro k
    exact congrArg f (hij k)
  have hG'coalescing : IsCoalescingFamily P G' := ⟨hGmeas, hGrays, hGcov, hGcoal⟩
  have hGlinear : ∀ᵐ ω ∂P, BusemannLinearTo (configMap f ω) (G (configMap f ω) 0) r :=
    hmp.quasiMeasurePreserving.ae hG.2
  have hG'linear : ∀ᵐ ω ∂P, BusemannLinearTo ω (G' ω 0) (r.comp L) := by
    filter_upwards [hGlinear] with ω hω
    rcases hω with ⟨B, hB, hT⟩
    have hB' : IsBusemann ω (G' ω 0) (fun u v => B (f.symm u) (f.symm v)) := by
      have hpath : G' ω 0 = fun k => f (G (configMap f ω) 0 k) := by
        funext k
        simp [G', hsymm0]
      rw [hpath]
      exact isBusemann_map_configMap f ω hB
    refine ⟨fun u v => B (f.symm u) (f.symm v), hB', ?_⟩
    have hT' := hT.comp f.symm.injective.tendsto_cofinite
    have hLnorm (y : ℤ × ℤ) : ‖L (toPlane y)‖ = ‖toPlane y‖ := by
      rw [← hplane y, hnorm y]
    refine hT'.congr fun y => ?_
    simp only [Function.comp_apply, hsymm0, hplane, ContinuousLinearMap.comp_apply]
    rw [hLnorm]
  exact ⟨hG'coalescing, hG'linear⟩

end AhlbergHoffman.A2.PartA
