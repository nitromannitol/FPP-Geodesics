/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.MonotonicityAuxOrder

/-!
# Almost sure line bounds and monotonicity of the line values

On the almost sure event where the two canonical families are rays, coalesce and are
linear to `a` and `b`, and the segment estimate holds for all interior rays, the four line
values of an interior ray lie in `[a(w), b(w)]`, and they are monotone along the
counterclockwise order of ends.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem theoremC_endsCCW_third_congr {ω : Config} (hω : IsMetricConfig ω) {g h k k' : ℕ → Z2}
    (hk : k ∈ rays ω (k 0)) (hk' : k' ∈ rays ω (k' 0)) (hc : Coalesce k k') :
    EndsCCW g h k ↔ EndsCCW g h k' := by
  have rot : ∀ {g h k : ℕ → Z2}, EndsCCW g h k ↔ EndsCCW k g h :=
    fun {g h k} => ⟨fun x => x.rotate.rotate, fun x => x.rotate⟩
  rw [rot, rot (k := k'), endsCCW_congr_coalesce hω hk hk' hc]

theorem theoremC_ae_line_bounds_and_order
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → Z2 → ℕ → Z2}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (w : Z2) (hw : 0 < b (toPlane w) - a (toPlane w))
    (hseg : ∀ᵐ ω ∂P, ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g → theoremCSegment ω a b g) :
    ∀ᵐ ω ∂P,
      (∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g → ∀ positive upper : Bool,
        a (toPlane w) ≤ theoremCLineValue ω g w positive upper ∧
          theoremCLineValue ω g w positive upper ≤ b (toPlane w)) ∧
      ∀ (x : Z2) (g h : ℕ → Z2), theoremCInterior Ga Gb ω g → theoremCInterior Ga Gb ω h →
        EndsCCW (Ga ω x) g h → ∀ positive upper : Bool,
          theoremCLineValue ω g w positive upper ≤ theoremCLineValue ω h w positive upper := by
  have hmet := ae_isMetricConfig P hP
  filter_upwards [hmet, hGa.1.2.1, hGb.1.2.1, hGa.1.2.2.2, hGb.1.2.2.2, hGa.2, hGb.2, hseg]
    with ω hω hAr hBr hAc hBc hlA hlB hs
  have hself : ∀ {g : ℕ → Z2} {x : Z2}, g ∈ rays ω x → g ∈ rays ω (g 0) :=
    fun hg => ⟨rfl, hg.2⟩
  have hbd : ∀ g : ℕ → Z2, theoremCInterior Ga Gb ω g → ∀ positive : Bool,
      ∀ ε : ℝ, ε > 0 → ∀ᶠ n : ℕ in atTop,
        a (toPlane w) - ε ≤ theoremCQuotient ω g w positive n ∧
          theoremCQuotient ω g w positive n ≤ b (toPlane w) + ε :=
    fun g hg positive ε hε => theoremC_quotient_seg_bounds hw hg.1.2 (hs g hg) positive ε hε
  refine ⟨?_, ?_⟩
  · intro g hg positive upper
    have key := theoremC_liminf_limsup_bounds (hbd g hg positive)
    cases upper
    · exact ⟨key.1, key.2.1⟩
    · exact ⟨key.2.2.1, key.2.2.2⟩
  · intro x g h hg hh hord positive upper
    have hA0 : Ga ω 0 ∈ rays ω (Ga ω 0 0) := hself (hAr 0)
    have hB0 : Gb ω 0 ∈ rays ω (Gb ω 0 0) := hself (hBr 0)
    have hAg : EndsCCW (Ga ω 0) g h :=
      (endsCCW_congr_coalesce hω (hself (hAr x)) hA0 (hAc x 0)).mp hord
    have hAh : EndsCCW (Ga ω 0) h (Gb ω 0) := by
      have h1 : EndsCCW (Ga ω 0) h (Gb ω (h 0)) :=
        (endsCCW_congr_coalesce hω (hself (hAr (h 0))) hA0 (hAc (h 0) 0)).mp hh.2
      exact (theoremC_endsCCW_third_congr hω (hself (hBr (h 0))) hB0 (hBc (h 0) 0)).mp h1
    have hord' : ∀ ε : ℝ, ε > 0 → ∀ᶠ n : ℕ in atTop,
        theoremCQuotient ω g w positive n ≤ theoremCQuotient ω h w positive n + ε :=
      fun ε hε => theoremC_order_eventually hω hw hA0 hg.1 hh.1 hB0 hAg hAh (hlA)
        (hlB) (hs g hg) (hs h hh) positive ε hε
    have key := theoremC_lim_mono (theoremC_bdd_of (hbd g hg positive))
      (theoremC_bdd_of (hbd h hh positive)) hord'
    cases upper
    · exact key.1
    · exact key.2

end AhlbergHoffman.A2.PartA
