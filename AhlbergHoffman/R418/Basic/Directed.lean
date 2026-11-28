/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Paths and target sequences directed in a set of directions

A path or target sequence is *directed in* `S_ρ` if it escapes all finite sets and the
distance of its normalized vertices to `S_ρ` tends to zero, where `S_ρ = contactArc μ ρ`. We state
the second condition with the neighbourhood filter `𝓝ˢ S` (no junk value for an empty `S`) and
prove that it is the distance condition when `S` is compact and nonempty, as `contactArc μ ρ` is
for a supporting `ρ` (`isDirectedIn_contactArc_iff`).

* `AhlbergHoffman.R418.IsDirectedIn`: the predicate, for paths and target sequences alike;
* `AhlbergHoffman.R418.directedRays`: `𝒯_x(S)`, the geodesic rays from `x` directed in `S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

/-- A path or target sequence `z` is **directed in** `S ⊆ S¹`: it escapes every finite set, and the
normalized points `z n / |z n|` eventually lie in every neighbourhood of `S`. "Directed in
`S_ρ`" is `IsDirectedIn (contactArc μ ρ)`. -/
def IsDirectedIn (S : Set Plane) (z : ℕ → ℤ × ℤ) : Prop :=
  Tendsto z atTop cofinite ∧ Tendsto (fun n => unitDir (z n)) atTop (𝓝ˢ S)

/-- `𝒯_x(S)`: the geodesic rays of `ω` from `x` that are directed in `S`. -/
def directedRays (ω : Config) (S : Set Plane) (x : ℤ × ℤ) : Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω x ∧ IsDirectedIn S g}

/-- Convergence to the neighbourhoods of a set gives distance tending to zero. -/
theorem tendsto_infDist_of_tendsto_nhdsSet {ι : Type*} {l : Filter ι} {f : ι → Plane}
    {S : Set Plane} (h : Tendsto f l (𝓝ˢ S)) :
    Tendsto (fun i => infDist (f i) S) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le infDist_nonneg,
    fun a ha => ?_⟩
  have hU : {x : Plane | infDist x S < a} ∈ 𝓝ˢ S :=
    (isOpen_lt (continuous_infDist_pt S) continuous_const).mem_nhdsSet.2
      fun x hx => by simpa [infDist_zero_of_mem hx] using ha
  exact h hU

/-- For a compact nonempty set, distance tending to zero gives convergence to its
neighbourhoods. -/
theorem tendsto_nhdsSet_iff_infDist {ι : Type*} {l : Filter ι} {f : ι → Plane} {S : Set Plane}
    (hS : IsCompact S) (hne : S.Nonempty) :
    Tendsto f l (𝓝ˢ S) ↔ Tendsto (fun i => infDist (f i) S) l (𝓝 0) := by
  refine ⟨tendsto_infDist_of_tendsto_nhdsSet, fun h => ?_⟩
  refine (hasBasis_nhdsSet S).tendsto_right_iff.2 fun U ⟨hUo, hSU⟩ => ?_
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_thickening_subset_open hUo hSU
  filter_upwards [(tendsto_order.1 h).2 δ hδ] with i hi
  exact hsub ((mem_thickening_iff_infDist_lt hne).2 hi)

/-- For a supporting `ρ`, "directed in `S_ρ`" is the distance formulation. -/
theorem isDirectedIn_contactArc_iff {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ)
    {z : ℕ → ℤ × ℤ} :
    IsDirectedIn (contactArc μ ρ) z ↔ Tendsto z atTop cofinite ∧
      Tendsto (fun n => infDist (unitDir (z n)) (contactArc μ ρ)) atTop (𝓝 0) := by
  have hS : IsCompact (contactArc μ ρ) := Convex.isCompact_contactArc (μ := μ.1) ρ
  have hne : (contactArc μ ρ).Nonempty := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hρ
  unfold IsDirectedIn
  rw [tendsto_nhdsSet_iff_infDist hS hne]

end AhlbergHoffman.R418
