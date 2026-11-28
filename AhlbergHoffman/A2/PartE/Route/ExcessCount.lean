/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.Bridge
public import AhlbergHoffman.A2.PartE.Route.ExcessTop
public import AhlbergHoffman.A2.PartE.Infra.Excess.Null

/-!
# Proofs of the count application for the divergent excess

* `ae_excessPhi_eq_top_of_ne_prefix_route`: `ae_iSup_rayExcess_eq_top` at the root `0`;
* `excessPhi_latticeShift_route`: the translate of the cylinder and of the passage times;
* `ae_excessPhi_eq_top_route`: `ae_excessPhi_eq_top_of_mem_excessEvent`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### The excess as an explicit supremum -/

private theorem excessCount_phi_eq (G : Config → Vertex → Ray) (ω : Config) (x : Vertex)
    (P₁ : List Vertex) :
    excessPhi G ω x P₁ = excessNull_phi G x P₁ ω := by
  unfold excessPhi excessNull_phi
  exact iSup_congr fun m => excessPsi_eq_iSup_rayExcess ω x P₁ (G ω x m)

/-! ### The count at the root `0` -/

theorem ae_excessPhi_eq_top_of_ne_prefix_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} {G : Config → Vertex → Ray}
    (hG : IsCanonicalFamily P G r) (P₁ : List Vertex) :
    ∀ᵐ ω ∂P, pathPrefix (G ω 0) P₁.length ≠ P₁ → (cyl ω 0 P₁).Nonempty →
      excessPhi G ω 0 P₁ = ⊤ := by
  filter_upwards [ae_iSup_rayExcess_eq_top P hP hG 0 P₁] with ω h hne hcyl
  rw [excessCount_phi_eq]
  exact h hne hcyl

/-! ### Lattice shifts -/

private theorem excessCount_cyl_iff (x : Vertex) (ω : Config) (P₁ : List Vertex) (g : Ray) :
    g ∈ cyl (latticeShift x ω) 0 (P₁.map fun v => v - x) ↔
      (fun k => g k + x) ∈ cyl ω x P₁ := by
  unfold cyl
  simp only [mem_ofPred_eq, AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff, zero_add,
    List.length_map, List.getElem_map]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => ?_
  exact eq_sub_iff_add_eq

private theorem excessCount_rayExcess_shift (x : Vertex) (ω : Config) (z : Vertex) (ρ : Ray) :
    rayExcess (latticeShift x ω) 0 (z - x) (fun k => ρ k - x) = rayExcess ω x z ρ := by
  unfold rayExcess limBusemann
  simp only [passageTime_latticeShift, zero_add, sub_add_cancel]

theorem excessPhi_latticeShift_route {Ga : Config → Vertex → Ray} {ω : Config} {x : Vertex}
    (hcov : Ga (latticeShift x ω) 0 = fun k => Ga ω x k - x) (P₁ : List Vertex) :
    excessPhi Ga (latticeShift x ω) 0 (P₁.map fun v => v - x) = excessPhi Ga ω x P₁ := by
  rw [excessCount_phi_eq, excessCount_phi_eq]
  unfold excessNull_phi
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m => iSup_le fun ρ => iSup_le fun hρ => ?_
    have hρ' : (fun k => ρ k + x) ∈ cyl ω x P₁ := (excessCount_cyl_iff x ω P₁ ρ).1 hρ
    refine le_iSup_of_le m (le_iSup_of_le (fun k => ρ k + x) (le_iSup_of_le hρ' ?_))
    rw [hcov]
    have := excessCount_rayExcess_shift x ω (Ga ω x m) (fun k => ρ k + x)
    simp only [add_sub_cancel_right] at this
    exact le_of_eq (by rw [this])
  · refine iSup_le fun m => iSup_le fun ρ => iSup_le fun hρ => ?_
    have hρ' : (fun k => ρ k - x) ∈ cyl (latticeShift x ω) 0 (P₁.map fun v => v - x) := by
      rw [excessCount_cyl_iff]
      simpa using hρ
    refine le_iSup_of_le m (le_iSup_of_le (fun k => ρ k - x) (le_iSup_of_le hρ' ?_))
    rw [hcov]
    exact le_of_eq (by rw [excessCount_rayExcess_shift])

/-! ### Almost sure divergence of the excess -/

theorem ae_excessPhi_eq_top_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a : Plane →L[ℝ] ℝ} {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) {Ωs : Set Config} (x : Vertex) (P₁ : List Vertex) :
    ∀ᵐ ω ∂P, ω ∈ excessEvent Ωs Gm Ga Gb x P₁ → excessPhi Ga ω x P₁ = ⊤ := by
  filter_upwards [ae_excessPhi_eq_top_of_mem_excessEvent P hP hGa Ωs Gm Gb] with ω h hω
  exact h x P₁ hω

end AhlbergHoffman.A2.PartE
