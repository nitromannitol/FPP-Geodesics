/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.TheoremC.GeometryAux
public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# The interior slope is supporting and strictly between
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

theorem theoremC_supporting_interior_slope
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) (hna : -a ∈ slopeSet P)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (w : ℤ × ℤ) (hw : 0 < b (toPlane w) - a (toPlane w)) (c : ℝ)
    (hc : a (toPlane w) ≤ c ∧ c ≤ b (toPlane w))
    (hpos : 0 < P {ω | ∃ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g ∧ g 0 = 0})
    (hexcl : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g →
      ¬ BusemannLinearTo ω g a ∧ ¬ BusemannLinearTo ω g b)
    (hlin : ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g →
      BusemannLinearTo ω g (theoremCSlope a b w c)) :
    IsSupporting μ (theoremCSlope a b w c) ∧ SlopeCCW a (theoremCSlope a b w c) b := by
  have ha := isSupporting_of_isCanonicalFamily P hP μ hμ hGa
  have hb := isSupporting_of_isCanonicalFamily P hP μ hμ hGb
  obtain ⟨-, hseg⟩ := theoremC_test_vector_and_segment_order hab ha hb hna
  have hE := (ae_isMetricConfig P hP).and
    ((R418.rayb_supporting_direction_ae P μ hμ).and (hexcl.and hlin))
  obtain ⟨ω, ⟨g, hg, -⟩, hmet, hsh, hex, hl⟩ :
      ∃ ω, ω ∈ {ω | ∃ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g ∧ g 0 = 0} ∧ _ := by
    by_contra hcon
    refine hpos.ne' (measure_mono_null (t := {ω | ¬ _}) ?_ (ae_iff.1 hE))
    intro ω hω hbad
    exact hcon ⟨ω, hω, hbad⟩
  have hsupp : IsSupporting μ (theoremCSlope a b w c) :=
    (hsh hmet.1 g _ hg.1.2 (hl g hg)).1
  set d := b (toPlane w) - a (toPlane w) with hd
  set t : ℝ := (c - a (toPlane w)) / d with ht
  have hrJ : theoremCSlope a b w c = a + t • (b - a) := rfl
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hc.1]) hw.le
  have ht1 : t ≤ 1 := (div_le_one hw).2 (by linarith [hc.2])
  have ht0' : t ≠ 0 := by
    intro h0
    apply (hex g hg).1
    have := hl g hg
    rwa [hrJ, h0, zero_smul, add_zero] at this
  have ht1' : t ≠ 1 := by
    intro h1
    apply (hex g hg).2
    have := hl g hg
    rwa [hrJ, h1, one_smul, add_sub_cancel] at this
  refine ⟨hsupp, ?_⟩
  rw [hrJ] at hsupp ⊢
  exact hseg t (lt_of_le_of_ne ht0 (Ne.symm ht0')) (lt_of_le_of_ne ht1 ht1') hsupp

end AhlbergHoffman.A2.PartA
