/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import CurvatureVariance.Infra.Percolation.LatticeSharpness
public import CurvatureVariance.Infra.Kesten.Walks

/-! # From sphere decay to radius decay on the planar lattice -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Percolation

open CurvatureVariance.Infra.Percolation

/-- The integer sup norm is the norm on FPPVariance's planar vertex type. -/
theorem latticeSupNorm_eq_norm (x : CurvatureVariance.Vertex 1) :
    (latticeSupNorm x : ℝ) = ‖x‖ := by
  simp [latticeSupNorm, Prod.norm_def, Pi.norm_def, Int.norm_eq_abs]

/-- Every open edge is a lattice edge, since configurations use the lattice edge subtype. -/
theorem openGraph_le_latticeGraph (S : Set (CurvatureVariance.Edge 1)) :
    CurvatureVariance.openGraph 1 S ≤ CurvatureVariance.latticeGraph 1 := by
  intro x y h
  obtain ⟨⟨e, he, heq⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
  have hmem := e.property
  rw [heq] at hmem
  exact hmem

/-- A path from the origin to distance at least `K` first hits the sphere of radius `K`. -/
theorem exists_reachable_sphere_of_radius {S : Set (CurvatureVariance.Edge 1)}
    {K : ℕ} (hK : 1 ≤ K) {x : CurvatureVariance.Vertex 1}
    (hr : (CurvatureVariance.openGraph 1 S).Reachable 0 x)
    (hx : (K : ℝ) ≤ ‖x‖) :
    ∃ y : CurvatureVariance.Vertex 1, latticeSupNorm y = K ∧
      (CurvatureVariance.openGraph 1 S).Reachable 0 y := by
  obtain ⟨p⟩ := hr
  have hx' : K ≤ latticeSupNorm x := by
    rw [← latticeSupNorm_eq_norm] at hx
    exact_mod_cast hx
  obtain ⟨y, r, hy, _, _, z, hz, hzy⟩ :=
    CurvatureVariance.Infra.Kesten.exists_prefix_exit (far := fun z => K ≤ latticeSupNorm z)
      p (by simp only [latticeSupNorm_zero]; omega)
      ⟨x, p.end_mem_support, hx'⟩
  have hstep := latticeSupNorm_le_of_adj (openGraph_le_latticeGraph S hzy)
  exact ⟨y, by omega, ⟨r⟩⟩

/-- Subcritical exponential decay for radius at least `K`, with prefactor one. -/
theorem measure_clusterRadius_ge_le (q : unitInterval)
    (hq : (q : ℝ) < CurvatureVariance.bondCriticalProb 1) :
    ∃ ψ : ℝ, 0 < ψ ∧ ∀ K : ℕ, 1 ≤ K →
      setBernoulli (Set.univ : Set (CurvatureVariance.Edge 1)) q
        {S | ∃ x : CurvatureVariance.Vertex 1,
          (CurvatureVariance.openGraph 1 S).Reachable 0 x ∧
          (K : ℝ) ≤ ‖x‖} ≤ ENNReal.ofReal (Real.exp (-ψ * K)) := by
  obtain ⟨ψ, hψ, hdecay⟩ := measure_reachable_sphere_le (m := 1) le_rfl q hq
  refine ⟨ψ, hψ, fun K hK => (measure_mono ?_).trans (by simpa only [neg_mul] using hdecay K hK)⟩
  · rintro S ⟨x, hr, hx⟩
    exact exists_reachable_sphere_of_radius hK hr hx

end AhlbergHoffman.Strict.Percolation
