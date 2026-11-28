/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.Infra.Ergodic.IIDPermutationEquiv
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Helpers: the vertical reflection

Deterministic and probabilistic parts of the reduction of (8.0) in the lower half-plane to (8.0) in the upper
half-plane (Part I, Sections 11 and 12). The vertical reflection `(a, b) ↦ (a, -b)` is an automorphism of the grid and acts on
the plane as the linear isometry `x ↦ (x₀, -x₁)`. Relabelling the edges by it preserves an i.i.d. law; it carries the
terminals `z → U` to the terminals `z → R U`, geodesic paths of the original configuration to geodesic paths of the
relabelled one, and a compact set `U` with the derivative-contact closure property to the compact set `R U` with the same
property, as soon as `μ ∘ R = μ`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.ConfinementLowerAux

/-! ### The reflection of the grid and of the plane -/

/-- The vertical reflection `(a, b) ↦ (a, -b)` as an automorphism of the grid. -/
def reflIso : grid ≃g grid where
  toEquiv := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.neg_apply, ne_eq, Prod.mk.injEq, Prod.mk_add_mk]
    omega

theorem reflIso_apply (z : ℤ × ℤ) : reflIso z = (z.1, -z.2) := rfl

@[simp] theorem reflIso_reflIso (z : ℤ × ℤ) : reflIso (reflIso z) = z := by
  simp [reflIso_apply]

/-- The vertical reflection `x ↦ (x₀, -x₁)` of the plane as a linear isometry. -/
noncomputable def reflLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

@[simp] theorem reflLIE_apply (x : Plane) : reflLIE x = !₂[x 0, -x 1] := rfl

theorem reflLIE_apply_one (x : Plane) : reflLIE x 1 = -x 1 := by simp

@[simp] theorem reflLIE_reflLIE (x : Plane) : reflLIE (reflLIE x) = x := by
  ext i; fin_cases i <;> simp

theorem toPlane_reflIso (z : ℤ × ℤ) : toPlane (reflIso z) = reflLIE (toPlane z) := by
  ext i; fin_cases i <;> simp [reflIso_apply, toPlane]

theorem norm_toPlane_reflIso (z : ℤ × ℤ) : ‖toPlane (reflIso z)‖ = ‖toPlane z‖ := by
  rw [toPlane_reflIso, LinearIsometryEquiv.norm_map]

theorem reflIso_sub (w a : ℤ × ℤ) : reflIso w - reflIso a = reflIso (w - a) := by
  simp [reflIso_apply, Prod.ext_iff]
  ring

theorem norm_toPlane_reflIso_sub (w a : ℤ × ℤ) : ‖toPlane (reflIso w - reflIso a)‖ = ‖toPlane (w - a)‖ := by
  rw [reflIso_sub, norm_toPlane_reflIso]

theorem unitDir_reflIso (z : ℤ × ℤ) : unitDir (reflIso z) = reflLIE (unitDir z) := by
  rw [unitDir, unitDir, toPlane_reflIso, LinearIsometryEquiv.norm_map, map_smul]

/-! ### Invariance of the norm -/

/-- The vertical reflection preserves a norm invariant under the swap and the reflection of the first coordinate. -/
theorem norm_reflLIE (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 !₂[x 1, x 0] = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 !₂[-x 0, x 1] = μ.1 x) (x : Plane) : μ.1 (reflLIE x) = μ.1 x := by
  have h := hrefl !₂[x 1, x 0]
  have h' := hswap !₂[-x 1, x 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h h'
  rw [reflLIE_apply, h', ← hswap x, ← h]

/-! ### Transport of terminals and of the derivative-contact closure property -/

/-- The reflection carries the terminals `z → U` to the terminals `z → R U`. -/
theorem tendsto_reflIso_toContact (U : Set Plane) :
    Tendsto reflIso (toContact U) (toContact (reflLIE '' U)) := by
  unfold toContact
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · exact (reflIso.injective.tendsto_cofinite).comp inf_le_left
  · rw [tendsto_comap_iff]
    have h1 : Tendsto unitDir (cofinite ⊓ comap unitDir (𝓝ˢ U)) (𝓝ˢ U) :=
      tendsto_comap.mono_left inf_le_right
    have h2 := (reflLIE.continuous.tendsto_nhdsSet (mapsTo_image reflLIE U)).comp h1
    refine h2.congr fun z => ?_
    simp only [Function.comp_apply, unitDir_reflIso]

/-- A compact set of unit vectors in the open lower half-plane with the derivative-contact closure property is carried
by the reflection to a compact set of unit vectors in the open upper half-plane with the same property. -/
theorem reflect_contact_closure {μ : PlaneNorm} (hμ : ∀ x, μ.1 (reflLIE x) = μ.1 x) {U : Set Plane}
    (hU : ∀ u ∈ U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ U) :
    ∀ u ∈ reflLIE '' U, ∀ f : Plane →L[ℝ] ℝ, HasFDerivAt (⇑μ.1) f u → contactArc μ f ⊆ reflLIE '' U := by
  rintro _ ⟨u, hu, rfl⟩ f hf
  have hL : HasFDerivAt (⇑reflLIE) (reflLIE.toContinuousLinearEquiv : Plane →L[ℝ] Plane) u :=
    reflLIE.toContinuousLinearEquiv.hasFDerivAt
  have hcomp := HasFDerivAt.comp u hf hL
  have heq : (⇑μ.1 ∘ ⇑reflLIE) = ⇑μ.1 := funext hμ
  rw [heq] at hcomp
  have hsub := hU u hu _ hcomp
  rintro x ⟨hx1, hx2⟩
  refine ⟨reflLIE x, hsub ⟨by rw [LinearIsometryEquiv.norm_map, hx1], ?_⟩, reflLIE_reflLIE x⟩
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, reflLIE_reflLIE]
  rw [hμ, hx2]

/-! ### Transport of the law and of geodesic paths -/

/-- Relabelling the edges by an automorphism of the grid preserves an i.i.d. law. -/
theorem measurePreserving_comp_mapEdgeSet {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (σ : grid ≃g grid) :
    MeasurePreserving (fun ω : Config => ω ∘ σ.mapEdgeSet) P P := by
  simpa using measurePreserving_compEquiv hPF.1 hPF.2 σ.mapEdgeSet

/-- Passage times of the relabelled configuration `ω ∘ σ.mapEdgeSet` are passage times between the `σ`-images. -/
theorem passageTime_comp_mapEdgeSet (σ : grid ≃g grid) (ω : Config) (x y : ℤ × ℤ) :
    passageTime (ω ∘ σ.mapEdgeSet) x y = passageTime ω (σ x) (σ y) :=
  Bridge.iInf_dartWeightSum_map σ (ωG := ω ∘ σ.mapEdgeSet) (ωH := ω) (fun _ => rfl) x y

/-- The cost of a walk for the relabelled configuration is the cost of its image walk. -/
theorem walkCost_comp_mapEdgeSet (σ : grid ≃g grid) (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost (ω ∘ σ.mapEdgeSet) p = walkCost ω (p.map σ.toHom) :=
  Bridge.dartWeightSum_map σ (ωG := ω ∘ σ.mapEdgeSet) (ωH := ω) (fun _ => rfl) p |>.symm

/-- Relabelling the edges by the reflection twice is the identity. -/
theorem mapEdgeSet_reflIso_reflIso (e : Edge) : reflIso.mapEdgeSet (reflIso.mapEdgeSet e) = e := by
  apply Subtype.ext
  show Sym2.map reflIso (Sym2.map reflIso e.1) = e.1
  rw [Sym2.map_map]
  have h : (⇑reflIso : ℤ × ℤ → ℤ × ℤ) ∘ ⇑reflIso = id := funext reflIso_reflIso
  rw [h, Sym2.map_id]
  rfl

/-- The image of a geodesic of `ω` under the reflection is a geodesic of `ω ∘ reflIso.mapEdgeSet`. -/
theorem isGeodesic_map_reflIso (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) (hp : IsGeodesic ω p) :
    IsGeodesic (ω ∘ reflIso.mapEdgeSet) (p.map reflIso.toHom) := by
  have h : walkCost (ω ∘ reflIso.mapEdgeSet) (p.map reflIso.toHom) = walkCost ω p :=
    Bridge.dartWeightSum_map reflIso (ωG := ω) (ωH := ω ∘ reflIso.mapEdgeSet)
      (fun e => congrArg ω (mapEdgeSet_reflIso_reflIso e)) p
  unfold IsGeodesic at hp ⊢
  have hu : reflIso (reflIso.toHom u) = u := reflIso_reflIso u
  have hv : reflIso (reflIso.toHom v) = v := reflIso_reflIso v
  rw [h, passageTime_comp_mapEdgeSet, hu, hv]
  exact hp

end AhlbergHoffman.Ordinary.ConfinementLowerAux
