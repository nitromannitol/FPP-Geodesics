/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.BasicHeight

/-! # Convex cones containing the boundary of a wedge -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace ConeConfinementAux

/-- The planar cone, with vertical sign `a`. -/
def planeCone (z : Vertex) (H a : ℝ) : Set Plane :=
  {p | sJ * |p 0 - z.1| - H ≤ a * (p 1 - z.2)}

theorem planeCone_eq (z : Vertex) (H a : ℝ) :
    planeCone z H a =
      {p | R418.linearOfPair sJ a (toPlane z) - H ≤ R418.linearOfPair sJ a p} ∩
      {p | R418.linearOfPair (-sJ) a (toPlane z) - H ≤ R418.linearOfPair (-sJ) a p} := by
  ext p
  simp only [planeCone, mem_inter_iff, mem_ofPred_eq, R418.linearOfPair_apply,
    Shape.toPlane_apply_zero, Shape.toPlane_apply_one]
  have hs : 0 ≤ sJ := by norm_num [sJ]
  constructor
  · intro h
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (p 0 - z.1)) hs
    have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (p 0 - z.1)) hs
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    rcases le_total 0 (p 0 - z.1) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith

theorem convex_planeCone (z : Vertex) (H a : ℝ) : Convex ℝ (planeCone z H a) := by
  rw [planeCone_eq]
  exact (convex_halfSpace_ge (R418.linearOfPair sJ a).isLinear _).inter
    (convex_halfSpace_ge (R418.linearOfPair (-sJ) a).isLinear _)

theorem preconnected_compl_planeCone (z : Vertex) (H a : ℝ) (ha : a * a = 1) :
    IsPreconnected (planeCone z H a)ᶜ := by
  rw [planeCone_eq, compl_inter]
  simp only [compl_ofPred, not_le]
  apply IsPreconnected.union' ?_
    (convex_halfSpace_lt (R418.linearOfPair sJ a).isLinear _).isPreconnected
    (convex_halfSpace_lt (R418.linearOfPair (-sJ) a).isLinear _).isPreconnected
  let p : Plane := WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ) - a * (H + 1)]
  have hp0 : p 0 = (z.1 : ℝ) := rfl
  have hp1 : p 1 = (z.2 : ℝ) - a * (H + 1) := rfl
  refine ⟨p, ?_, ?_⟩
  · change R418.linearOfPair sJ a p < R418.linearOfPair sJ a (toPlane z) - H
    rw [R418.linearOfPair_apply, R418.linearOfPair_toPlane, hp0, hp1]
    nlinarith [show a * a * (H + 1) = H + 1 by rw [ha, one_mul]]
  · change R418.linearOfPair (-sJ) a p < R418.linearOfPair (-sJ) a (toPlane z) - H
    rw [R418.linearOfPair_apply, R418.linearOfPair_toPlane, hp0, hp1]
    nlinarith [show a * a * (H + 1) = H + 1 by rw [ha, one_mul]]

theorem wedge_subset_of_convex_complement {ω : Config} {z : Vertex} {a b e : Ray}
    (hω : IsMetricConfig ω) (ha : a ∈ rays ω z) (hb : b ∈ rays ω z)
    (he : e ∈ rays ω z) (hext : a = b ∨ EndsCCW b e a)
    {K : Set Plane} (hK : Convex ℝ K) (hc : IsPreconnected Kᶜ)
    (hKa : ∀ k, toPlane (a k) ∈ K) (hKb : ∀ k, toPlane (b k) ∈ K)
    (hKe : ∀ᶠ k in atTop, toPlane (e k) ∉ K) :
    wedge a b e hω ha hb he hext ⊆ toPlane ⁻¹' K := by
  by_cases hab : a = b
  · rw [wedge_of_eq hω ha hb he hext hab]
    rintro v ⟨k, rfl⟩
    exact hKa k
  have hext' := hext.resolve_left hab
  have hcurve : wedgeCurve a b hω ha hb hab ⊆ K := by
    simp only [wedgeCurve, iUnion_subset_iff, union_subset_iff]
    intro k _
    exact ⟨hK.segment_subset (hKa k) (hKa (k + 1)),
      hK.segment_subset (hKb k) (hKb (k + 1))⟩
  have hcompl : Kᶜ ⊆ (wedgeCurve a b hω ha hb hab)ᶜ :=
    compl_subset_compl.mpr hcurve
  obtain ⟨k, hk, hek⟩ := (hKe.and (eventually_wedgeExterior_eq hω ha hb he hext')).exists
  have hextK : Kᶜ ⊆ wedgeExterior a b e hω ha hb he hext' := by
    intro p hp
    exact mem_wedgeExterior_of_mem_connectedComponentIn hω ha hb he hext' hek.2.1
      (hc.subset_connectedComponentIn hk hcompl hp)
  intro v hv
  rcases wedge_subset_of_ne hω ha hb he hext hab hv with hv | hv
  · obtain ⟨k, -, rfl⟩ := hv
    exact hKa k
  · exact Classical.byContradiction fun h => hv (hextK h)

end ConeConfinementAux
end AhlbergHoffman.A2.PartF
