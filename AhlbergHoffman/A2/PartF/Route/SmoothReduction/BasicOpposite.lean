/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.SmoothReduction.Basic
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Opposite slopes of smooth bigeodesic arms

The deterministic bigeodesic
Busemann identity gives opposite slopes. On the shape event, each arm's
nonempty direction set lies in its singleton contact arc.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux OneCorner

namespace SmoothReductionAux

theorem dir_eq_singleton_of_contact {ω : Config} {μ : PlaneNorm}
    (hshape : Tendsto (fun z : Vertex =>
      |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    {g : ℕ → Vertex} (hg : IsRay ω g) (hinj : Function.Injective g)
    {ρ : Slope} (hlin : BusemannLinearTo ω g ρ) {u : Plane}
    (hu : IsSmoothDir μ ρ u) : dir g = {u} := by
  have hsub := (R418.rayb_supporting_direction ω μ hshape hg hinj hlin).2
  rw [hu] at hsub
  have hesc : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinj.tendsto_cofinite
  obtain ⟨v, hv⟩ := R418.Sector.dir_nonempty hesc
  have hvu := mem_singleton_iff.mp (hsub hv)
  subst v
  exact subset_antisymm hsub (singleton_subset_iff.mpr hv)

theorem smoothDir_neg {μ : PlaneNorm} {ρ : Slope} {u : Plane}
    (hu : IsSmoothDir μ ρ u) : IsSmoothDir μ (-ρ) (-u) := by
  apply Set.ext
  intro v
  have hv : v ∈ contactArc μ (-ρ) ↔ -v ∈ contactArc μ ρ := by
    simp only [contactArc, mem_ofPred_eq, norm_neg, neg_apply,
      map_neg, map_neg_eq_map]
  rw [hv, hu]
  simp only [mem_singleton_iff, neg_eq_iff_eq_neg]

end SmoothReductionAux

theorem Route.F137 (hF135 : Stmt.F135) : Stmt.F137 := by
  intro P _ hP μ hμ Q
  filter_upwards [hμ] with ω hshape
  intro q hqi hq ρp ρm hp hm hps _
  have hneg := (Bigeo.Part1.label_neg_and_basepoint ω q hq).1 ρp ρm hp hm
  obtain ⟨u, hu, -, -⟩ := hF135 P hP hμ hps
  have hqp : IsRay ω (fun n : ℕ => q n) := by simpa using hq 0
  have hqm : IsRay ω (fun n : ℕ => q (-(n : ℤ))) := by
    simpa using R418.Sector.isBigeodesic_neg hq 0
  have hip : Function.Injective (fun n : ℕ => q n) :=
    hqi.comp Int.ofNat_injective
  have him : Function.Injective (fun n : ℕ => q (-(n : ℤ))) :=
    hqi.comp (neg_injective.comp Int.ofNat_injective)
  refine ⟨hneg, u, hu,
    SmoothReductionAux.dir_eq_singleton_of_contact hshape hqp hip hp hu, ?_⟩
  have hum := SmoothReductionAux.smoothDir_neg hu
  rw [← hneg] at hum
  exact SmoothReductionAux.dir_eq_singleton_of_contact hshape hqm him hm hum

end AhlbergHoffman.A2.PartF
