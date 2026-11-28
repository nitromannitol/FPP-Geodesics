/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# The midpoint problem: geometry, filters and bounded convergence

Source: Part I, Section 9 (subsequence argument for 2.1).

* `measurableSet_midEvent`: the event that some geodesic walk from `a` to `b` visits `0` is measurable (a countable
  union over the walks from `a` to `b`);
* `exists_subseq_tendsto_unitDir`: a sequence of nonzero lattice points has a subsequence whose normalized points
  converge to a unit vector;
* `tendsto_toContact_of_tendsto_unitDir`: a sequence tending to infinity (cofinitely) whose normalized points
  converge to a point of `K` tends to `K` in the sense of `toContact`;
* `tendsto_measure_zero_of_ae_eventually_notMem`: bounded convergence for events: if almost every sample eventually
  leaves the measurable events `A k`, then `P (A k) → 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.MidpointAux

/-- The midpoint event: some geodesic walk from `a` to `b` visits the origin. -/
def MidEvent (a b : ℤ × ℤ) : Set Config :=
  {ω | ∃ p : grid.Walk a b, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}

/-- The midpoint event is measurable: a countable union, over the walks through `0`, of the events that the walk
cost equals the passage time. -/
theorem measurableSet_midEvent (a b : ℤ × ℤ) : MeasurableSet (MidEvent a b) := by
  have : Countable (grid.Walk a b) := SimpleGraph.Walk.support_injective.countable
  have e : MidEvent a b = ⋃ p : grid.Walk a b, ⋃ (_ : (0 : ℤ × ℤ) ∈ p.support),
      {ω | (walkCost ω p : ℝ) = passageTime ω a b} := by
    ext ω
    simp only [MidEvent, IsGeodesic, Set.mem_ofPred_eq, Set.mem_iUnion, NNReal.coe_inj, exists_prop]
    exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h2, h1⟩, fun ⟨p, h2, h1⟩ => ⟨p, h1, h2⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (Shape.measurable_walkCost p).coe_nnreal_real
      (Shape.measurable_passageTime_real a b)

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- A sequence of nonzero lattice points has a subsequence whose normalized points converge to a unit vector. -/
theorem exists_subseq_tendsto_unitDir {z : ℕ → ℤ × ℤ} (hz : ∀ k, z k ≠ 0) :
    ∃ (u : Plane) (φ : ℕ → ℕ), ‖u‖ = 1 ∧ StrictMono φ ∧
      Tendsto (fun k => unitDir (z (φ k))) atTop (𝓝 u) := by
  have hmem : ∀ k, unitDir (z k) ∈ Metric.sphere (0 : Plane) 1 := fun k => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_unitDir_eq_one (hz k)
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Plane) 1).tendsto_subseq hmem
  exact ⟨u, φ, mem_sphere_zero_iff_norm.1 hu, hφ, hlim⟩

/-- A sequence tending to infinity whose normalized points converge to a point `u` of `K` tends to `K`. -/
theorem tendsto_toContact_of_tendsto_unitDir {K : Set Plane} {u : Plane} (hu : u ∈ K) {z : ℕ → ℤ × ℤ}
    (hcof : Tendsto z atTop cofinite) (hdir : Tendsto (fun k => unitDir (z k)) atTop (𝓝 u)) :
    Tendsto z atTop (toContact K) :=
  tendsto_inf.2 ⟨hcof, tendsto_comap_iff.2 (hdir.mono_right (nhds_le_nhdsSet hu))⟩

/-- Bounded convergence for events: if almost every sample eventually leaves the measurable events `A k`, then
their probabilities tend to zero. -/
theorem tendsto_measure_zero_of_ae_eventually_notMem {P : Measure Config} [IsProbabilityMeasure P]
    {A : ℕ → Set Config} (hA : ∀ k, MeasurableSet (A k)) (h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k) :
    Tendsto (fun k => P (A k)) atTop (𝓝 0) := by
  have h0 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (A := ∅) atTop
    MeasurableSet.empty hA (by
      filter_upwards [h] with ω hω
      filter_upwards [hω] with k hk
      simp only [mem_empty_iff_false, iff_false]
      exact hk)
  simpa using h0

end AhlbergHoffman.Ordinary.MidpointAux
