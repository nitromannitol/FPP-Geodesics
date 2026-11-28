/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Chart.DomainRotation

/-!
# Rotation of the realized bigeodesic slope event

Graph symmetries transport the bigeodesic and its Busemann limit. The
configuration symmetry is a measurable equivalence, so it preserves the
outer measures used in the choice of the quarter turn without a measurability assumption on the event.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.ChartAux

open PartB.CornerFlux PartA

theorem configMap_symm_configMap (f : grid ≃g grid) (ω : Config) :
    configMap f.symm (configMap f ω) = ω := by
  funext e
  apply congrArg ω
  apply Subtype.ext
  change Sym2.map f (Sym2.map f.symm e.1) = e.1
  rw [Sym2.map_map]
  have he : (⇑f ∘ ⇑f.symm) = id := funext fun x => f.apply_symm_apply x
  rw [he, Sym2.map_id]; rfl

noncomputable def configMapEquiv (f : grid ≃g grid) : Config ≃ᵐ Config where
  toFun := configMap f
  invFun := configMap f.symm
  left_inv := configMap_symm_configMap f
  right_inv := configMap_symm_configMap f.symm
  measurable_toFun := measurable_configMap f
  measurable_invFun := measurable_configMap f.symm

theorem linear_map_configMap (f : grid ≃g grid) (hf0 : f 0 = 0)
    (L : Plane →L[ℝ] Plane)
    (hplane : ∀ z : Vertex, toPlane (f.symm z) = L (toPlane z))
    (hnorm : ∀ z : Vertex, ‖toPlane (f.symm z)‖ = ‖toPlane z‖)
    {ω : Config} {g : Ray} {ρ : Slope} (hlin : BusemannLinearTo (configMap f ω) g ρ) :
    BusemannLinearTo ω (fun n => f (g n)) (ρ.comp L) := by
  obtain ⟨B, hB, hlim⟩ := hlin
  refine ⟨fun x y => B (f.symm x) (f.symm y), isBusemann_map_configMap f ω hB, ?_⟩
  have hf0' : f.symm 0 = 0 := by
    apply f.injective
    simp only [RelIso.apply_symm_apply, hf0]
  have ht := hlim.comp f.symm.injective.tendsto_cofinite
  exact ht.congr fun y => by
    simp only [Function.comp_apply, hf0', hplane, ContinuousLinearMap.comp_apply]
    rw [← hplane, hnorm]

theorem bigeoSlopes_map_configMap (f : grid ≃g grid) (hf0 : f 0 = 0)
    (L : Plane →L[ℝ] Plane)
    (hplane : ∀ z : Vertex, toPlane (f.symm z) = L (toPlane z))
    (hnorm : ∀ z : Vertex, ‖toPlane (f.symm z)‖ = ‖toPlane z‖)
    {ω : Config} {x : Vertex} {ρ : Slope} (hρ : ρ ∈ bigeoSlopes (configMap f ω) x) :
    ρ.comp L ∈ bigeoSlopes ω (f x) := by
  obtain ⟨q, hqi, hq, hqx, hlin⟩ := hρ
  refine ⟨fun n => f (q n), f.injective.comp hqi, ?_, congrArg f hqx,
    linear_map_configMap f hf0 L hplane hnorm hlin⟩
  intro i
  exact (mem_rays_map_configMap f ω (show
    (fun k : ℕ => q (i + k)) ∈ rays (configMap f ω) (q i) from
      ⟨by simp, hq i⟩)).2

theorem rotate_event_imp {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (J : Chart) (ω : Config)
    (h : ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ) :
    ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes (rotateConfig ω) x,
      ρ ∈ (rotateChart J).int μ := by
  obtain ⟨x, ρ, hρ, hρJ⟩ := h
  have hconfig : configMap gridRot.symm (rotateConfig ω) = ω :=
    configMap_symm_configMap gridRot ω
  have hρ' : ρ ∈ bigeoSlopes (configMap gridRot.symm (rotateConfig ω)) x :=
    hconfig.symm ▸ hρ
  have hplane (z : Vertex) : toPlane (gridRot.symm.symm z) = rotCLM (toPlane z) :=
    toPlane_gridRot z
  have hnorm (z : Vertex) : ‖toPlane (gridRot.symm.symm z)‖ = ‖toPlane z‖ := by
    rw [hplane, rotCLM_apply, norm_planeRot]
  refine ⟨gridRot.symm x, rotateSlope ρ,
    bigeoSlopes_map_configMap gridRot.symm rfl rotCLM hplane hnorm hρ', ?_⟩
  exact (mem_rotateChart_int_iff hrot J ρ).mpr hρJ

theorem rotateChart_four (J : Chart) :
    rotateChart (rotateChart (rotateChart (rotateChart J))) = J := by
  cases J
  simp only [rotateChart, rotateSlope_four]

theorem rotateConfig_four (ω : Config) :
    rotateConfig (rotateConfig (rotateConfig (rotateConfig ω))) = ω := by
  rw [rotateConfig_three]
  exact configMap_symm_configMap gridRot ω

theorem rotate_event_iff {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (J : Chart) (ω : Config) :
    (∃ x : Vertex, ∃ ρ ∈ bigeoSlopes (rotateConfig ω) x,
      ρ ∈ (rotateChart J).int μ) ↔
        ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ := by
  refine ⟨fun h => ?_, rotate_event_imp hrot J ω⟩
  have h2 := rotate_event_imp hrot _ _ h
  have h3 := rotate_event_imp hrot _ _ h2
  have h4 := rotate_event_imp hrot _ _ h3
  simpa only [rotateConfig_four, rotateChart_four] using h4

theorem measure_rotate_event {P : Measure Config}
    (hmp : MeasurePreserving rotateConfig P P) {μ : PlaneNorm}
    (hrot : ∀ x, μ.1 (planeRot x) = μ.1 x) (J : Chart) :
    P {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ (rotateChart J).int μ} =
      P {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} := by
  have he : rotateConfig ⁻¹'
      {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ (rotateChart J).int μ} =
        {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} := by
    ext ω
    exact rotate_event_iff hrot J ω
  rw [← he]
  exact (hmp.measure_preimage_emb (configMapEquiv gridRot).measurableEmbedding _).symm

end AhlbergHoffman.A2.PartF.ChartAux
