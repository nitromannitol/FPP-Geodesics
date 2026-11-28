/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain
public import AhlbergHoffman.A2.PartE.Obligations.GapEmptiness

/-!
# Labels of all rays for the slope net

The gap emptiness theorem of `PartE` makes every ray retained. The label and
uniform asymptote theorems of `PartA` then identify its label with its
Busemann slope, simultaneously for every ray.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.OneSidedLimitsAux

open PartA PartB.CornerFlux

theorem isLabelSkeleton_of_net_rotations {D Q : Set Slope} (hQ : IsSlopeNet D Q)
    {q : Slope} (hq : q ∈ Q) : IsLabelSkeleton D Q := by
  refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, q, hq, ?_⟩
  intro k
  induction k with
  | zero => exact ⟨q, hq, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨r, hr, he⟩ := ih
    obtain ⟨s, hs, hse⟩ := (hQ.2.2.2.2 r hr).1
    refine ⟨s, hs, fun x => ?_⟩
    rw [hse x, he (planeRot x), Function.iterate_succ_apply]

theorem ae_every_ray_label (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    (hne : Q.Nonempty) {C : Canon} (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x,
      ∃ ρ : Slope, IsLabel (slopeSet P) Q C.G ω g ρ ∧ BusemannLinearTo ω g ρ := by
  obtain ⟨q, hq⟩ := hne
  have hsk := isLabelSkeleton_of_net_rotations hQ hq
  have hcan : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  have hgap : ∀ᵐ ω ∂P, ∀ a b : Slope, IsGap (slopeSet P) a b →
      ∀ x : Vertex, ∀ g ∈ rays ω x, ¬ EndsCCW (C.G a ω x) g (C.G b ω x) := by
    have he : ∀ ab ∈ {ab : Slope × Slope | IsGap (slopeSet P) ab.1 ab.2},
        ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x,
          ¬ EndsCCW (C.G ab.1 ω x) g (C.G ab.2 ω x) := by
      rintro ⟨a, b⟩ hab
      exact PartE.gap_end_interval_empty P hP hab (hC a hab.1).1 (hC b hab.2.1).1
    filter_upwards [(ae_ball_iff (countable_isGap P hP)).mpr he] with ω hω a b hab
    exact hω (a, b) hab
  filter_upwards [hgap, ae_existsUnique_isLabel P hP Q hsk C.G hcan,
    ae_retained_uniform P hP Q hsk C.G hcan] with ω hgaps hl hu
  intro x g hg
  have hret : IsRetained (slopeSet P) C.G ω g := by
    intro a b hab
    simpa only [hg.1] using hgaps a b hab x g hg
  obtain ⟨ρ, hρ, -⟩ := hl x g hg hret
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  refine ⟨ρ, hρ, B, hB, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hu 0 (ε / 2) (half_pos hε)
  obtain ⟨B', hB', hbound⟩ := hN x g hg hret
  have he : B' = B := R418.isBusemann_unique hB' hB
  filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop N),
    R418.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0)] with z hz hn
  have herr := hbound ρ hρ z hz
  rw [he, zero_add] at herr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr herr) (half_lt_self hε)

end AhlbergHoffman.A2.PartF.OneSidedLimitsAux
