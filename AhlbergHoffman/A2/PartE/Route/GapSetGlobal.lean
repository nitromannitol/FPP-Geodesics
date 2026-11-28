/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.GapSet

/-!
# A global interior ray for the gap

Almost surely, for every vertex `x` and every ray `g'`
lying (from its own root) strictly between the canonical rays of the two endpoints of a gap, there is a ray from
`x`, lying strictly between the canonical rays of the endpoints at `x`, that also lies strictly between the
canonical ray of the left endpoint at `x` and `g'`. It follows by approximating the canonical rays at `x` by
rays from other vertices (prefix approach) and then by the cofinality of the interior ends.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

/-- **S8.** Almost surely, for every vertex `x` and every ray `g'` strictly between the canonical rays of the two
ends of a gap, there is a ray `w` from `x`, strictly between the canonical rays at `x` and strictly before `g'`. -/
theorem ae_gap_exists_interior_global (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g' : ℕ → ℤ × ℤ, g' ∈ rays ω (g' 0) →
      EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
      ∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧ EndsCCW (Ga ω x) w g' := by
  filter_upwards [PartB.ae_gap_approach P hP hab hGa hGb, PartB.ae_gap_cofinal P hP hab hGa hGb]
    with ω happroach hcofinal
  intro x g' hg' hend
  have hnonempty : ∃ y : ℤ × ℤ, ∃ g ∈ rays ω y, EndsCCW (Ga ω y) g (Gb ω y) := ⟨g' 0, g', hg', hend⟩
  choose gA hgA hendA hagA using fun m => (happroach hnonempty x m).1
  have hlimA : Tendsto gA atTop (𝓝 (Ga ω x)) := route_tendsto_of_agreeUpTo hagA
  obtain ⟨nA, hnA⟩ := ((hcofinal x gA (fun n => ⟨hgA n, hendA n⟩) g' hg' hend).1 hlimA).exists
  exact ⟨gA nA, hgA nA, hendA nA, hnA⟩

end AhlbergHoffman.A2.PartE
