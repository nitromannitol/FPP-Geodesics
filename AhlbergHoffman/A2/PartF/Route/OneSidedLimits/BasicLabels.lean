/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.Surface.Main.RetainedLinear
public import AhlbergHoffman.A2.PartE.Obligations.GapEmptiness
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain

/-!
# Labels of all rays for the chosen canonical data

`PartE` empties all complementary end intervals, on a single
full event by countability. Thus all rays are retained; the retained-ray
uniform bound identifies each circular label with its Busemann slope.
No `Extension` module is imported.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace OneSidedLimitsAux

theorem slopeNet_isLabelSkeleton {D Q : Set Slope} (hQ : IsSlopeNet D Q) {q : Slope}
    (hq : q ∈ Q) : IsLabelSkeleton D Q := by
  refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, q, hq, ?_⟩
  intro k
  induction k with
  | zero => exact ⟨q, hq, fun _ => rfl⟩
  | succ k hk =>
    obtain ⟨s, hs, he⟩ := hk
    obtain ⟨t, ht, he'⟩ := (hQ.2.2.2.2 s hs).1
    refine ⟨t, ht, fun x => ?_⟩
    rw [he' x, he (planeRot x), Function.iterate_succ_apply]

theorem ae_all_rays_label_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Q : Set Slope} (hQ : IsLabelSkeleton (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x,
      ∃ r : Slope, IsLabel (slopeSet P) Q C.G ω g r ∧ BusemannLinearTo ω g r := by
  have hgap : ∀ ab ∈ {ab : Slope × Slope | IsGap (slopeSet P) ab.1 ab.2},
      ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ g ∈ rays ω x,
        ¬ EndsCCW (C.G ab.1 ω x) g (C.G ab.2 ω x) := by
    rintro ⟨a, b⟩ hab
    exact PartE.gap_end_interval_empty P hP hab (hC a hab.1).1 (hC b hab.2.1).1
  have hG : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  filter_upwards [(ae_ball_iff (PartA.countable_isGap P hP)).2 hgap,
    retained_busemann_linear P hP Q hQ C.G hG] with ω hgapω hret x g hg
  have hR : IsRetained (slopeSet P) C.G ω g := by
    intro a b hab
    rw [hg.1]
    exact hgapω (a, b) hab x g hg
  obtain ⟨r, hr, -⟩ := hret.1 x g hg hR
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  refine ⟨r, hr, B, hB, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hret.2.1 0 (ε / 2) (half_pos hε)
  obtain ⟨b, hb, hbound⟩ := hN x g hg hR
  have he : b = B := R418.isBusemann_unique hb hB
  filter_upwards [R418.tendsto_norm_toPlane_cofinite.eventually (eventually_ge_atTop N),
    R418.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0)] with z hz hn
  have herr := hbound r hr z hz
  rw [he, zero_add] at herr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr herr) (half_lt_self hε)

end OneSidedLimitsAux
end AhlbergHoffman.A2.PartF
