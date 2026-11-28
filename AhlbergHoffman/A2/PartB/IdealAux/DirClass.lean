/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Measurability
public import AhlbergHoffman.A2.PartB.GapSetAux.B07Main

/-!
# Angular hitting properties of the rooted family, as properties for the late-witness lemma

For an open `O ⊆ Plane`, `hitRays O ω` is the set of rays of `ω` (from their own first vertex) whose
direction set meets `O`. It is Borel, covariant and invariant under coalescence, which are the
hypotheses of the late-witness lemma on a property.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open AhlbergHoffman.A2.PartB.B07

/-- The rays of the rooted family `G`. -/
def familyClass (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) : Set (ℕ → ℤ × ℤ) :=
  {g | ∃ x, g = G ω x}

/-- The rays whose direction set meets `O`. -/
def hitRays (O : Set Plane) (ω : Config) : Set (ℕ → ℤ × ℤ) :=
  {g | g ∈ rays ω (g 0) ∧ g ∈ hitSet O}

theorem measurableSet_hitRays {O : Set Plane} (hO : IsOpen O) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ hitRays O p.1} :=
  (GapSetAux.measurableSet_mem_rays_at_start measurable_fst measurable_snd).inter
    ((measurableSet_hitSet hO).preimage measurable_snd)

theorem ae_hitRays_cov (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (O : Set Plane) :
    ∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ hitRays O (latticeShift z ω) ↔
      (fun k => g k + z) ∈ hitRays O ω := by
  have hmetric : ∀ᵐ ω ∂P, ∀ z, IsMetricConfig (latticeShift z ω) := by
    simp only [ae_all_iff]
    intro z
    exact (hP.ergodic.1 z).quasiMeasurePreserving.ae (ae_isMetricConfig P hP)
  filter_upwards [hmetric] with ω hm z g
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (mem_rays_latticeShift_iff z ω (g 0) g).1 h1
    exact ⟨h1', (hitSet_add (hm z) h1 z O).2 h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := (mem_rays_latticeShift_iff z ω (g 0) g).2 h1
    exact ⟨h1', (hitSet_add (hm z) h1' z O).1 h2⟩

theorem hitRays_tail (O : Set Plane) (ω : Config) (g g' : ℕ → ℤ × ℤ)
    (hg : g ∈ rays ω (g 0)) (hg' : g' ∈ rays ω (g' 0)) (hc : Coalesce g g') :
    g ∈ hitRays O ω ↔ g' ∈ hitRays O ω :=
  ⟨fun h => ⟨hg', (hitSet_congr hc).1 h.2⟩, fun h => ⟨hg, (hitSet_congr hc).2 h.2⟩⟩

end AhlbergHoffman.A2.PartB.Ideal
