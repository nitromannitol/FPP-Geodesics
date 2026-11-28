/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerApprox

/-! # The full interval order of the inner gap approximations

Both selected rays remain in the prescribed open interval. This retains
the order with both canonical endpoints, as well as the order of the two
selected rays. The conclusion is conditional on the rooted gap approximation and the
dichotomy for gaps.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_gap_inner_full_order (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {p : Plane} (hp : μ.1 p = 1)
    (hJ : ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1)
    (hB06 : ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hnot : ¬ GapEmpty P a b) :
    ∃ Km Kp : ℕ → Config → ℕ → ℤ × ℤ,
      (∀ n k, Measurable fun ω => Km n ω k) ∧
      (∀ n k, Measurable fun ω => Kp n ω k) ∧
      ∀ᵐ ω ∂P,
        (∀ n, Km n ω ∈ rays ω 0 ∧ Kp n ω ∈ rays ω 0 ∧
          dir (Km n ω) = {‖p‖⁻¹ • p} ∧ dir (Kp n ω) = {‖p‖⁻¹ • p} ∧
          EndsCCW (Ga ω 0) (Km n ω) (Kp n ω) ∧
          EndsCCW (Ga ω 0) (Km n ω) (Gb ω 0) ∧
          EndsCCW (Ga ω 0) (Kp n ω) (Gb ω 0) ∧
          EndsCCW (Km n ω) (Kp n ω) (Gb ω 0)) ∧
        Tendsto (fun n => Km n ω) atTop (𝓝 (Ga ω 0)) ∧
        Tendsto (fun n => Kp n ω) atTop (𝓝 (Gb ω 0)) := by
  obtain ⟨Km, Kp, hm, hq, hchoices⟩ := exists_rooted_gap_rays P hP μ hμ hab hGa hGb hp hJ
  have hnonempty := Barrier.ae_rooted_interval_nonempty_of_not_gapEmpty P hP hGa hGb hB06 hnot
  refine ⟨Km, Kp, hm, hq, ?_⟩
  filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hchoices, hnonempty]
    with ω hω hga hgb hchoice hne
  obtain ⟨hg, hlimm, hlimp⟩ := hchoice (hne 0)
  refine ⟨fun n => ?_, hlimm, hlimp⟩
  obtain ⟨hmn, hpn, hdm, hdp, -, horder, hnext, hlast⟩ := hg n
  have hpnext := (hg (n + 1)).2.1
  have hright := Barrier.endsCCW_trans_left hω (hga 0) hpn hpnext (hgb 0) hnext hlast
  have hleft := Barrier.endsCCW_trans_left hω (hga 0) hmn hpn (hgb 0) horder hright
  exact ⟨hmn, hpn, hdm, hdp, horder, hleft, hright,
    Barrier.endsCCW_middle_of_chain hω (hga 0) hmn hpn (hgb 0) horder hright⟩

end AhlbergHoffman.A2.PartC
