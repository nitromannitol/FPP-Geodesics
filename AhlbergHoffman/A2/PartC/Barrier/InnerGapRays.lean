/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.InnerGapProbability
public import AhlbergHoffman.A2.PartC.Obligations.RootedGap

/-! # Two measurable rays in a nonempty complementary interval

Only the first pair of rays of the rooted gap approximation is needed. The nonemptiness premise
is discharged almost surely by the zero-one argument, which uses the dichotomy for gaps
as a hypothesis.
-/

@[expose] public section

open MeasureTheory Filter Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.Barrier

theorem endsCCW_trans_right_of_rays {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b c d : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x)
    (hb : b ∈ rays ω x) (hc : c ∈ rays ω x) (hd : d ∈ rays ω x)
    (hbc : EndsCCW a b c) (hcd : EndsCCW a c d) : EndsCCW a b d := by
  let := LinearOrder.toCircularOrder (Lex (ℕ → Fin 4))
  apply (endsCCW_iff_treeSBtw_of_rays hω ha hb hd).mpr
  apply (treeSBtw_iff_sbtw _ _ _).mpr
  exact sbtw_trans_right
    ((treeSBtw_iff_sbtw _ _ _).mp (treeSBtw_of_endsCCW hω ha hb hc hbc))
    ((treeSBtw_iff_sbtw _ _ _).mp (treeSBtw_of_endsCCW hω ha hc hd hcd))

theorem exists_inner_gap_rays (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {p : Plane} (hp : μ.1 p = 1)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1)
    (hB06 : ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hnot : ¬ GapEmpty P a b) :
    ∃ Km Kp : Config → ℕ → ℤ × ℤ,
      (∀ k, Measurable fun ω => Km ω k) ∧ (∀ k, Measurable fun ω => Kp ω k) ∧
      ∀ᵐ ω ∂P, Km ω ∈ rays ω 0 ∧ Kp ω ∈ rays ω 0 ∧
        dir (Km ω) = {‖p‖⁻¹ • p} ∧ dir (Kp ω) = {‖p‖⁻¹ • p} ∧
        EndsCCW (Ga ω 0) (Km ω) (Kp ω) ∧ EndsCCW (Ga ω 0) (Kp ω) (Gb ω 0) := by
  obtain ⟨hm, hp', hhm, hhp, hgap⟩ :=
    exists_rooted_gap_rays P hP μ hμ hab hGa hGb hp hJ
  refine ⟨hm 0, hp' 0, hhm 0, hhp 0, ?_⟩
  have hnonempty := ae_rooted_interval_nonempty_of_not_gapEmpty P hP hGa hGb hB06 hnot
  filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hgap, hnonempty]
    with ω hω ha hb hgap hn
  have hh := (hgap (hn 0)).1
  rcases hh 0 with ⟨hm0, hp0, hdm, hdp, -, hmp, hpp, hpb⟩
  have hp1 : hp' 1 ω ∈ rays ω 0 := (hh 1).2.1
  exact ⟨hm0, hp0, hdm, hdp, hmp,
    endsCCW_trans_right_of_rays hω (ha 0) hp0 hp1 (hb 0) hpp hpb⟩

end AhlbergHoffman.A2.PartC.Barrier
