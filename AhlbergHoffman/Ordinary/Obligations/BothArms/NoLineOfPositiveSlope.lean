/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Bigeo.Part1.UsableAux
public import AhlbergHoffman.Ordinary.Main.Differentiability
public import AhlbergHoffman.Ordinary.Obligations.BothArms.CountableArcCover
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MarkedSiteNull
public import AhlbergHoffman.Ordinary.Obligations.BothArms.WitnessInduction
public import AhlbergHoffman.Ordinary.Obligations.Contact.Confinement
public import AhlbergHoffman.Ordinary.Obligations.Contact.ConfinementLower
public import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
public import AhlbergHoffman.Ordinary.Obligations.Inputs.LatticeSymmetry
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoLineOfPositiveSlopeAuxCore

/-!
# No line of positive slope under A1

Source: Part I, Sections 12 and 13 (every oriented line satisfies (12.1) for some arc and n₀; wherever (12.1) is feasible the implication with m = 1 gives (12.3) for some k; the site is marked for some spacing; count the spacings, the parameters of (12.1) and the lattice roots by translation).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **No line of positive slope under A1** (Part I, Sections 12 and 13). Under A1, the event that some injective bigeodesic has
a forward arm whose Busemann function is asymptotically linear to a supporting form with positive second coefficient has
probability zero. -/
theorem measure_exists_isBigeodesic_pos_slope_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    P {ω : Config | ∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧
      ∃ f : Plane →L[ℝ] ℝ, IsSupporting μ f ∧ 0 < f (!₂[0, 1]) ∧ BusemannLinearTo ω (fun j : ℕ => q j) f} = 0 := by
  obtain ⟨F, hF, hPF, hatom, -⟩ := id hP
  have : IsProbabilityMeasure F := hF
  have hBL : BroaderLaw P := hP.broaderLaw
  have hd := Main.differentiableAt_of_broaderLaw P hBL μ hμ
  have hsym := fun x => shapeNorm_swap_and_reflect P F hPF μ hμ x
  obtain ⟨ι, hι, lo, hi, φ, U, hlh, hφ, hφs, hU, hord, hcover⟩ :=
    exists_countable_supportingFamily_cover μ (fun x => (hsym x).1) (fun x => (hsym x).2) hd
  have := hι
  obtain ⟨a₀, b₀, hab, ha, hb⟩ := Bigeo.Part1.exists_isUsableThresholds_of_atomless F hatom
  have hb' : F (Set.Iic b₀) < 1 / 64 := by
    rw [← measure_congr (Iio_ae_eq_Iic' (hatom b₀))]
    exact hb
  set δ : ℝ := (b₀ : ℝ) - a₀ with hδdef
  have hδ : 0 < δ := sub_pos.2 (by exact_mod_cast hab)
  have hJ : ∀ i, IsClosed (φ i '' Icc (lo i) (hi i)) := fun i =>
    (isCompact_Icc.image_of_continuousOn (hφ i)).isClosed
  have hJs : ∀ i, ∀ g ∈ φ i '' Icc (lo i) (hi i),
      IsSupporting μ g ∧ ∀ u ∈ contactArc μ g, 0 < u 1 := by
    rintro i g ⟨s, hs, rfl⟩
    exact ⟨(hφs i s hs).1, fun u hu => ((hU i).2.1 u ((hφs i s hs).2.2.2 hu)).2⟩
  -- the induction step of Section 12 at level `0`, for every site and parameter
  have hstepAE : ∀ᵐ ω ∂P, ∀ (i : ι) (o : ℤ × ℤ) (n₀ : ℕ),
      ¬ (NoLineOfPositiveSlopeAux.Witness μ (φ i '' Icc (lo i) (hi i)) o n₀ ∅ δ 0 ω ∧
        ¬ NoLineOfPositiveSlopeAux.Witness μ (φ i '' Icc (lo i) (hi i)) o n₀ ∅ δ (0 + 1) ω) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro o
    rw [ae_all_iff]
    intro n₀
    exact measure_eq_zero_iff_ae_notMem.1 (measure_isWitness_succ_eq_zero P hP μ hμ F hPF a₀ b₀ ha hb'
      (φ i '' Icc (lo i) (hi i)) (hJ i) (hJs i) o n₀ ∅ δ hδ le_rfl 0)
  -- no marked origin after translation, for every site and parameter
  have hmarkAE : ∀ᵐ ω ∂P, ∀ (i : ι) (o : ℤ × ℤ) (n₀ k : ℕ), 0 < k →
      ¬ NoLineOfPositiveSlopeAux.Marked μ (lo i) (hi i) (φ i) (U i) n₀ k δ (Shape.shift o ω) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro o
    rw [ae_all_iff]
    intro n₀
    rw [ae_all_iff]
    intro k
    by_cases hk : 0 < k
    · have hM : P {ω | NoLineOfPositiveSlopeAux.Marked μ (lo i) (hi i) (φ i) (U i) n₀ k δ ω} = 0 :=
        measure_marked_eq_zero P hP μ hμ (lo i) (hi i) (hlh i) (φ i) (U i) (hφ i) (hφs i) (hU i).1
          (hU i).2.1 (hU i).2.2 (hord i) n₀ k hk δ hδ F hPF a₀ b₀ ha hb' le_rfl
      have hM' : P ((Shape.shift o) ⁻¹'
          {ω | NoLineOfPositiveSlopeAux.Marked μ (lo i) (hi i) (φ i) (U i) n₀ k δ ω}) = 0 := by
        rw [(Shape.measurePreserving_shift hPF o).measure_preimage_equiv]
        exact hM
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hM'] with ω hω _ using hω
    · exact Eventually.of_forall fun ω hk' => absurd hk' hk
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_busemannLinearTo_of_injective_ray P hBL μ hμ, ae_confinement P hBL μ hμ,
    ae_confinement_lower P hBL μ hμ, hstepAE, hmarkAE] with ω hlin hconf hconfl hstep hmark
  rintro ⟨q, hq, hbg, f, hf, hf2, hfl⟩
  exact NoLineOfPositiveSlopeAux.false_of_pos_slope_line μ (fun x => (hsym x).1) (fun x => (hsym x).2) hd
    lo hi φ U (fun i s hs => ⟨(hφs i s hs).1, (hφs i s hs).2.1, (hφs i s hs).2.2.1⟩)
    (fun i => (hU i).1) (fun i => (hU i).2.1) (fun i => (hU i).2.2) hcover δ ω hlin hconf hconfl hstep hmark
    q hq hbg f hf hf2 hfl

end AhlbergHoffman.Ordinary
