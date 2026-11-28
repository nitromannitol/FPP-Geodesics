/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Order
public import Mathlib.Topology.Sequences

/-!
# Passing the four-end bound to the closed parameter set

The two continuous cocycle coordinates converge independently along the
dense set of variation values. Strict parameter order persists eventually.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem min_bound_on_closure {S : Set ℝ} {b : ℝ → ℝ} (hb : ContinuousOn b (closure S))
    (B R : ℝ) (hbound : ∀ s ∈ S, ∀ t ∈ S, s < t → min (B - b s) R ≤ B - b t)
    {u v : ℝ} (hu : u ∈ closure S) (hv : v ∈ closure S) (huv : u < v) :
    min (B - b u) R ≤ B - b v := by
  obtain ⟨s, hs, hsu⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨t, ht, htv⟩ := mem_closure_iff_seq_limit.mp hv
  have hbs := (hb u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hsu, Eventually.of_forall fun n => subset_closure (hs n)⟩)
  have hbt := (hb v hv).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨htv, Eventually.of_forall fun n => subset_closure (ht n)⟩)
  apply le_of_tendsto_of_tendsto ((hbs.const_sub B).min tendsto_const_nhds) (hbt.const_sub B)
  obtain ⟨m, hum, hmv⟩ := exists_between huv
  filter_upwards [hsu.eventually (eventually_lt_nhds hum),
    htv.eventually (eventually_gt_nhds hmv)] with n hsn htn
  exact hbound (s n) (hs n) (t n) (ht n) (hsn.trans htn)

/-- Strictly ordered variation values satisfy the four-end bound. -/
theorem family_cocycle_min_bound {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} (hω : IsMetricConfig ω)
    (hEr : C.G J.rStar ω 0 ∈ rays ω (C.G J.rStar ω 0 0))
    (hEc : GloballyCoalescent (C.G J.rStar ω))
    (hEb : IsBusemann ω (C.G J.rStar ω 0) (C.B J.rStar ω))
    (hpr : O.Gp ρ ω 0 ∈ rays ω 0)
    (hpc : GloballyCoalescent (O.Gp ρ ω))
    (hpb : IsBusemann ω (O.Gp ρ ω 0) (O.Bp ρ ω))
    (hpm : ∀ y, cutLE C J ω y (O.Gp ρ ω y) (O.Gm ρ ω y))
    (hpe : ¬ Coalesce (O.Gp ρ ω 0) (C.G J.rStar ω 0))
    {g h : Ray} (hg : g ∈ varFamily C J O ω ρ) (hh : h ∈ varFamily C J O ω ρ)
    (hval : varValue C J O ω ρ g < varValue C J O ω ρ h) (n : ℕ) :
    min (O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - rayCocycle ω g hg.1 0 (O.Gp ρ ω 0 n))
      (O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - C.B J.rStar ω 0 (O.Gp ρ ω 0 n)) ≤
        O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - rayCocycle ω h hh.1 0 (O.Gp ρ ω 0 n) := by
  have hcal : O.Bp ρ ω 0 (O.Gp ρ ω 0 n) = (passageTime ω 0 (O.Gp ρ ω 0 n) : ℝ) := by
    simpa only [hpr.1] using R418.isBusemann_calibration hpb hpr.2 (Nat.zero_le n)
  have hdom := (abs_le.mp (R418.isBusemann_abs_le (isBusemann_rayCocycle hh.1)
    0 (O.Gp ρ ω 0 n))).2
  have hnonneg : 0 ≤ O.Bp ρ ω 0 (O.Gp ρ ω 0 n) - rayCocycle ω h hh.1 0 (O.Gp ρ ω 0 n) := by
    rw [hcal]; exact sub_nonneg.mpr hdom
  have hpg := plus_le_family hEc hpc hpm hg
  have hgh : cutLE C J ω 0 g h := by
    rcases PartD.endsLE_or_endsLT hω hEr hg.1 hh.1 with hle | hlt
    · exact hle
    · exact (not_le_of_gt hval (varValue_mono_end hlt.endsLE)).elim
  have hncgh : ¬ Coalesce g h := fun hc => (ne_of_lt hval) (varValue_eq_of_coalesce hc)
  by_cases hncpg : Coalesce (O.Gp ρ ω 0) g
  · have heq := R418.isBusemann_eq_of_coalesce hpb (isBusemann_rayCocycle hg.1) hncpg
    rw [← heq, sub_self]
    exact (min_le_left _ _).trans hnonneg
  · have h1 := NonCoalescenceAux.endsCCW_of_endsLE hpg hncpg hpe
    have hge := NonCoalescenceAux.not_coalesce_of_endsLE hpg hpe
    have h2 := NonCoalescenceAux.endsCCW_of_endsLE hgh hncgh hge
    have hcyc := PartB.B10.inner h1 h2
    have hcyc' := (PartA.endsCCW_trans h1 h2).rotate
    exact four_end_cocycle_min hω (by rw [hpr.1]; exact hpr) hg.1 hh.1 hEr
      hpb (isBusemann_rayCocycle hg.1) (isBusemann_rayCocycle hh.1) hEb
      hcyc hcyc' 0 (O.Gp ρ ω 0 n) hnonneg

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
