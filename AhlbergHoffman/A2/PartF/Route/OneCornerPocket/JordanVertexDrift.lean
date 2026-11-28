/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerPocket
public import AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityMeasure
public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Core

/-!
# Zero conditional drift for almost everywhere measurable maps

Use a measurable preserving version of the backward
map. Applying Birkhoff to the drift restricted to each invariant measurable
set proves the required conditional expectation for the original map as well.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem condExp_invariants_zero_of_ae_preserving {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {R : X → X}
    (hR : AEMeasurable R ν) (hmR : ν.map R = ν) {f : X → ℝ}
    (hf : Integrable f ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => birkhoffAverage ℝ R f n x) atTop (𝓝 0)) :
    ν[f | MeasurableSpace.invariants R] =ᵐ[ν] 0 := by
  classical
  let T := hR.mk R
  have he : T =ᵐ[ν] R := hR.ae_eq_mk.symm
  have hT : MeasurePreserving T ν ν :=
    ⟨hR.measurable_mk, (Measure.map_congr he).trans hmR⟩
  have hi := OneCornerCrossingAux.ae_iterates_eq hT.quasiMeasurePreserving he
  apply (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le R) hf
    (fun _ _ _ => integrable_zero _ _ _) ?_ aestronglyMeasurable_zero).symm
  intro s hs hνs
  have hsm := (MeasurableSpace.measurableSet_invariants.mp hs).1
  have hmem (n : ℕ) (x : X) : R^[n] x ∈ s ↔ x ∈ s :=
    Set.ext_iff.mp (MeasurableSpace.measurableSet_invariants.mp
      (MeasurableSpace.le_invariants_iterate R n s hs)).2 x
  have hzero : ν[s.indicator f | MeasurableSpace.invariants T] =ᵐ[ν] 0 := by
    apply PartE.condExp_invariants_ae_eq_zero_of_tendsto hT (hf.indicator hsm)
    filter_upwards [hi, hlim] with x hix hlx
    by_cases hx : x ∈ s
    · refine hlx.congr fun n => ?_
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hix j, Set.indicator_of_mem ((hmem j x).mpr hx)]
    · have hz (n : ℕ) : birkhoffAverage ℝ T (s.indicator f) n x = 0 := by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        have hsum : ∑ j ∈ Finset.range n, s.indicator f (T^[j] x) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hix j, Set.indicator_of_notMem (fun h => hx ((hmem j x).mp h))]
        rw [hsum, mul_zero]
      simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hint : ∫ x, s.indicator f x ∂ν = 0 := by
    rw [← integral_condExp (MeasurableSpace.invariants_le T)]
    exact (integral_congr_ae hzero).trans (integral_zero _ _)
  rw [integral_indicator hsm] at hint
  simpa only [Pi.zero_apply, integral_zero] using hint.symm

end OneCornerPocketAux

theorem Route.F119 (hF115 : Stmt.F115) (hF116 : Stmt.F116)
    (hF117 : Stmt.F117) (hF118 : Stmt.F118) : Stmt.F119 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  obtain ⟨hprob, hmaps, -, -⟩ := hF115 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have : IsProbabilityMeasure (plusMeasure (level C r₁ r₂) P u) := hprob
  apply OneCornerPocketAux.condExp_invariants_zero_of_ae_preserving hmaps.2.1 hmaps.2.2
    (hF116 P hP hμ hC hu ha hb hr₁ hr₂ hord).1
  filter_upwards [hF117 P hP hμ hC hu ha hb hr₁ hr₂ hord,
    hF118 P hP hμ hC hu ha hb hr₁ hr₂ hord] with ξ hs ht
  refine ht.congr fun n => ?_
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [hs n]

end AhlbergHoffman.A2.PartF
