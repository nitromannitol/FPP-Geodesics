/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonOffset
public import AhlbergHoffman.Strict.R415.Geometry.WalkPieces
import Mathlib.Tactic

/-! # The interpolated common gauge along the preserved road

On the same road with the same weights, two interpolated gauges differ by the piecewise linear
interpolation of the differences of their marked values (`interpolatedGauge_sub`). Its supremum
over the occurrences whose clock is within `2` of `k` is the maximum of the five differences at the
cuts `k − 2, …, k + 2` (`occurrenceSup_interp`). In a world reusing the preserved road the weights
agree almost surely (`ae_interp_sub`). Hence the supremum is integrable and its mean is at most five
times the per-cut bound (`window_bound`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

theorem interp_abs_le (d : ℤ → ℝ) (k : ℤ) {x : ℝ} (hx : |x - k| ≤ 2) :
    |Roads.interpolateSequence d x| ≤
      (Finset.Icc (k - 2) (k + 2)).sup' ⟨k, by simp⟩ (fun i => |d i|) := by
  have hmem : ∀ i, k - 2 ≤ i → i ≤ k + 2 →
      |d i| ≤ (Finset.Icc (k - 2) (k + 2)).sup' ⟨k, by simp⟩ (fun i => |d i|) :=
    fun i h1 h2 => Finset.le_sup' (fun i => |d i|) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  set M := (Finset.Icc (k - 2) (k + 2)).sup' ⟨k, by simp⟩ (fun i => |d i|)
  have hxa := abs_le.mp hx
  have hf1 := Int.floor_le x
  have hf2 := Int.lt_floor_add_one x
  have hn1 : k - 2 ≤ ⌊x⌋ := by
    have : ((k - 3 : ℤ) : ℝ) < ⌊x⌋ := by push_cast; linarith
    have := Int.cast_lt.mp this
    omega
  have hn2 : ⌊x⌋ ≤ k + 2 := by
    have : ((⌊x⌋ : ℤ) : ℝ) ≤ ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  unfold Roads.interpolateSequence
  have hθ0 : 0 ≤ x - (⌊x⌋ : ℝ) := by linarith
  have hθ1 : x - (⌊x⌋ : ℝ) < 1 := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hmem k (by omega) (by omega))
  by_cases hn : ⌊x⌋ = k + 2
  · have hθ : x - (⌊x⌋ : ℝ) = 0 := by
      have : ((⌊x⌋ : ℤ) : ℝ) = (k : ℝ) + 2 := by rw [hn]; push_cast; ring
      linarith
    rw [hθ, sub_zero, one_mul, zero_mul, add_zero]
    exact hmem _ hn1 hn2
  · have h1 := hmem ⌊x⌋ hn1 hn2
    have h2 := hmem (⌊x⌋ + 1) (by omega) (by omega)
    calc |(1 - (x - (⌊x⌋ : ℝ))) * d ⌊x⌋ + (x - (⌊x⌋ : ℝ)) * d (⌊x⌋ + 1)|
        ≤ (1 - (x - (⌊x⌋ : ℝ))) * |d ⌊x⌋| + (x - (⌊x⌋ : ℝ)) * |d (⌊x⌋ + 1)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
      _ ≤ (1 - (x - (⌊x⌋ : ℝ))) * M + (x - (⌊x⌋ : ℝ)) * M := by
          have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - (x - (⌊x⌋ : ℝ)))
          have := mul_le_mul_of_nonneg_left h2 hθ0
          linarith
      _ = M := by ring

/-- **The window supremum of an interpolated sequence is a maximum over five cuts.** -/
theorem occurrenceSup_interp (R : ParametrizedWalk) (d : ℤ → ℝ) (k : ℤ) :
    sSup ((fun u => |Roads.interpolateSequence d (R.1.2 u)|) '' {u | |R.1.2 u - k| ≤ 2}) =
      (Finset.Icc (k - 2) (k + 2)).sup' ⟨k, by simp⟩ (fun i => |d i|) := by
  have hb : BddAbove ((fun u => |Roads.interpolateSequence d (R.1.2 u)|) ''
      {u | |R.1.2 u - k| ≤ 2}) :=
    ⟨_, by rintro _ ⟨u, hu, rfl⟩; exact interp_abs_le d k hu⟩
  apply le_antisymm
  · apply csSup_le
    · refine ⟨_, cutParameter R k, ?_, rfl⟩
      show |R.1.2 (cutParameter R k) - k| ≤ 2
      rw [P1.clock_cutParameter, sub_self, abs_zero]
      norm_num
    · rintro _ ⟨u, hu, rfl⟩
      exact interp_abs_le d k hu
  · apply Finset.sup'_le
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    refine le_csSup hb ⟨cutParameter R i, ?_, ?_⟩
    · show |R.1.2 (cutParameter R i) - k| ≤ 2
      rw [P1.clock_cutParameter, abs_le]
      constructor
      · have : ((k - 2 : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'.1
        push_cast at this
        linarith
      · have : (i : ℝ) ≤ ((k + 2 : ℤ) : ℝ) := by exact_mod_cast hi'.2
        push_cast at this
        linarith
    · show |Roads.interpolateSequence d (R.1.2 (cutParameter R i))| = |d i|
      rw [P1.clock_cutParameter, Geometry.interpolateSequence_intCast]

/-- Two interpolated gauges on the same road with the same costs differ by the interpolated
differences. -/
theorem interpolatedGauge_sub (h : Plane →L[ℝ] ℝ) (env env' : Config) (R : ParametrizedWalk)
    (g g' : ℤ → ℝ) (hc : Roads.costPrimitive env R = Roads.costPrimitive env' R) (u : ℝ) :
    P2.interpolatedGauge h env R g u - P2.interpolatedGauge h env' R g' u =
      Roads.interpolateSequence (fun i => g i - g' i) (R.1.2 u) := by
  rw [P2.interpolatedGauge_eq_interpolateSequence, P2.interpolatedGauge_eq_interpolateSequence]
  have hs : P2.signedOccurrencePrimitive h env R = P2.signedOccurrencePrimitive h env' R := by
    funext v
    unfold P2.signedOccurrencePrimitive
    rw [hc]
  rw [hs]
  unfold Roads.interpolateSequence
  ring

section Gauged

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **In a world reusing the preserved road, the interpolations differ by the interpolated cut
differences, almost surely.** -/
theorem ae_interp_sub (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (o b : Fin 2) (w : WorldKey)
    (hsub : Gauges.trackingEdges I (preservedCopy I o b) ⊆
      Gauges.retained I (preservedWorld o b) ∩ Gauges.retained I w)
    (hroad : ∀ ω, Gauges.road I w (preservedCopy I o b) ω =
      Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) :
    ∀ᵐ ω ∂I.Q F, ∀ u, P2.interpolatedGauge I.f.h (Gauges.environment I w ω)
        (Gauges.road I w (preservedCopy I o b) ω)
        (fun m => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω) u -
      P2.interpolatedGauge I.f.h (Gauges.environment I (preservedWorld o b) ω)
        (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
        (fun m => commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω)
        u =
      Roads.interpolateSequence (fun m =>
          phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
          commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω)
        ((Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω).1.2 u) := by
  have hc := preservedCopy_world I o b
  rw [← hc] at hsub
  filter_upwards [Recipes.Integrator.LocalComparison.ae_preserved_weights_eq hPF I hdiv w
    (preservedCopy I o b) ⟨0, I.plan.phaseSize.pos⟩ hsub] with ω hω
  have hR0 : Gauges.roadAtPhase I (preservedCopy I o b).1.1 (preservedCopy I o b)
      ⟨0, I.plan.phaseSize.pos⟩ ω = Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω := by
    rw [hc]
    unfold Gauges.road
    rw [preservedCopy_phase]
  rw [hR0, hc] at hω
  have hcp : Roads.costPrimitive (Gauges.environment I w ω)
      (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) =
      Roads.costPrimitive (Gauges.environment I (preservedWorld o b) ω)
        (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) := by
    unfold Roads.costPrimitive
    congr 1
    funext j
    rw [hω j]
  intro u
  rw [hroad ω]
  exact interpolatedGauge_sub _ _ _ _ _ _ hcp u

/-- **The common gauge in one world**: the window supremum of the gauge difference along the
preserved road is integrable, with mean at most five times the per-cut bound. -/
theorem window_bound (I : Run P p S) (hI : Improvement.Side I) (o b : Fin 2)
    (kind kind₀ : WorldKind) (i' : ℤ) (w : WorldKey)
    (hW : w = Gauges.worldKey kind o (i' • I.periods o))
    (hw₀ : preservedWorld o b = Gauges.worldKey kind₀ o 0)
    (hsub : Gauges.trackingEdges I (preservedCopy I o b) ⊆
      Gauges.retained I (preservedWorld o b) ∩ Gauges.retained I w)
    (hroad : ∀ ω, Gauges.road I w (preservedCopy I o b) ω =
      Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) (k : ℤ)
    (hmean : ∀ m : ℤ,
      (∫ ω, Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω ∂I.Q F) =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I (comparisonWorld o b, preservedCopy I o b, m, 0) ω
        ∂I.Q F)
    {Cb : ℝ}
    (hroute : ∀ (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) (j : Fin 5), ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I w o b a m j ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧ Integrable (routeInc hPF hp hMoment hμ I w o b a m j) (I.Q F) ∧
      (∫ ω, |e ω - routeInc hPF hp hMoment hμ I w o b a m j ω| ∂I.Q F) ≤ Cb * I.β) :
    Integrable (fun ω => sSup ((fun u => |P2.interpolatedGauge I.f.h (Gauges.environment I w ω)
        (Gauges.road I w (preservedCopy I o b) ω)
        (fun m => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω) u -
      P2.interpolatedGauge I.f.h (Gauges.environment I (preservedWorld o b) ω)
        (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
        (fun m => commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω)
        u|) '' {u | |(Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω).1.2 u - k| ≤ 2}))
      (I.Q F) ∧
    (∫ ω, sSup ((fun u => |P2.interpolatedGauge I.f.h (Gauges.environment I w ω)
        (Gauges.road I w (preservedCopy I o b) ω)
        (fun m => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω) u -
      P2.interpolatedGauge I.f.h (Gauges.environment I (preservedWorld o b) ω)
        (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
        (fun m => commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω)
        u|) '' {u | |(Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω).1.2 u - k| ≤ 2})
      ∂I.Q F) ≤ 5 * ((2 * (commonLag I : ℝ) + 10 * Cb) * I.β) := by
  have hdiv := hI.local_side.divisible
  set d : ℤ → I.Ω → ℝ := fun m ω => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
    commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω with hd
  have hcut := fun m => cut_bound hPF hp hMoment hμ I hI o b kind kind₀ i' w hW hw₀ hsub hroad m
    (hmean m) (fun a j => hroute a m j)
  set s := Finset.Icc (k - 2) (k + 2) with hs
  have hne : s.Nonempty := ⟨k, by simp [hs]⟩
  -- the supremum is the maximum of the five differences, almost surely
  have hae : (fun ω => sSup ((fun u => |P2.interpolatedGauge I.f.h (Gauges.environment I w ω)
        (Gauges.road I w (preservedCopy I o b) ω)
        (fun m => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω) u -
      P2.interpolatedGauge I.f.h (Gauges.environment I (preservedWorld o b) ω)
        (Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
        (fun m => commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω)
        u|) '' {u | |(Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω).1.2 u - k| ≤ 2}))
      =ᵐ[I.Q F] fun ω => s.sup' hne (fun m => |d m ω|) := by
    filter_upwards [ae_interp_sub hPF hp hMoment hμ I hdiv o b w hsub hroad] with ω hω
    simp only [hω]
    exact occurrenceSup_interp _ (fun m => d m ω) k
  -- measurable versions of the differences
  have hdm : ∀ m, AEStronglyMeasurable (d m) (I.Q F) := fun m => (hcut m).1.aestronglyMeasurable
  set d' : ℤ → I.Ω → ℝ := fun m => (hdm m).mk (d m) with hd'
  have hd'm : ∀ m, Measurable (d' m) := fun m => (hdm m).stronglyMeasurable_mk.measurable
  have hdd' : ∀ᵐ ω ∂I.Q F, ∀ m ∈ s, d m ω = d' m ω :=
    (Filter.eventually_all_finset s).2 fun m _ => (hdm m).ae_eq_mk
  have hmax : (fun ω => s.sup' hne (fun m => |d m ω|)) =ᵐ[I.Q F]
      fun ω => s.sup' hne (fun m => |d' m ω|) := by
    filter_upwards [hdd'] with ω hω
    exact Finset.sup'_congr hne rfl fun m hm => by rw [hω m hm]
  have hmeas : Measurable (fun ω => s.sup' hne (fun m => |d' m ω|)) := by
    have h := Finset.measurable_sup' hne (f := fun m ω => |d' m ω|)
      (fun m _ => continuous_abs.measurable.comp (hd'm m))
    convert h using 1
    funext ω
    rw [Finset.sup'_apply]
  -- domination by the sum of the five differences
  have hsum : Integrable (fun ω => ∑ m ∈ s, |d m ω|) (I.Q F) :=
    integrable_finsetSum _ fun m _ => (hcut m).1.abs
  have hdom : ∀ ω, s.sup' hne (fun m => |d m ω|) ≤ ∑ m ∈ s, |d m ω| := fun ω =>
    Finset.sup'_le hne _ fun m hm =>
      Finset.single_le_sum (f := fun m => |d m ω|) (fun _ _ => abs_nonneg _) hm
  have hnn : ∀ ω, 0 ≤ s.sup' hne (fun m => |d m ω|) := fun ω =>
    (abs_nonneg _).trans (Finset.le_sup' (fun m => |d m ω|) (show k ∈ s by simp [hs]))
  have hint : Integrable (fun ω => s.sup' hne (fun m => |d m ω|)) (I.Q F) := by
    refine hsum.mono' (hmeas.aestronglyMeasurable.congr hmax.symm)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
    exact hdom ω
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  calc (∫ ω, s.sup' hne (fun m => |d m ω|) ∂I.Q F)
      ≤ ∫ ω, ∑ m ∈ s, |d m ω| ∂I.Q F :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hsum
          (Filter.Eventually.of_forall hdom)
    _ = ∑ m ∈ s, ∫ ω, |d m ω| ∂I.Q F := integral_finsetSum _ fun m _ => (hcut m).1.abs
    _ ≤ ∑ _m ∈ s, (2 * (commonLag I : ℝ) + 10 * Cb) * I.β := Finset.sum_le_sum fun m _ => (hcut m).2
    _ = 5 * ((2 * (commonLag I : ℝ) + 10 * Cb) * I.β) := by
        rw [Finset.sum_const, hs, Int.card_Icc, nsmul_eq_mul]
        congr 1
        norm_num [show k + 2 + 1 - (k - 2) = 5 by ring]

/-- The facts of a comparison or transition world used for the common gauge: its start, the band
containing the preserved tube, and the reuse of the preserved road. -/
theorem world_facts (I : Run P p S) (hI : Improvement.Side I) (o b : Fin 2) (w : WorldKey)
    (hw : w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
      ∃ side i, w = transitionKey I o side i) :
    ∃ (kind kind₀ : WorldKind) (i' : ℤ), w = Gauges.worldKey kind o (i' • I.periods o) ∧
      preservedWorld o b = Gauges.worldKey kind₀ o 0 ∧
      Gauges.trackingEdges I (preservedCopy I o b) ⊆
        Gauges.retained I (preservedWorld o b) ∩ Gauges.retained I w ∧
      ∀ ω, Gauges.road I w (preservedCopy I o b) ω =
        Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω := by
  obtain ⟨kind, i', hW⟩ := world_form I o b w hw
  refine ⟨kind, if b = 0 then WorldKind.primaryBaseline else WorldKind.spareBaseline, i', hW, ?_,
    ?_, ?_⟩
  · fin_cases b <;> rfl
  · rcases hw with rfl | ⟨side, i, rfl⟩
    · fin_cases b
      · exact Set.subset_inter (PilotPrimary.baseline_tube_own I hI o)
          (PilotPrimary.baseline_tube_primary I hI o)
      · have h := PilotPrimary.spare_tube_own I hI o
        refine Set.subset_inter h ?_
        show Gauges.trackingEdges I (spareCopy I o) ⊆ Gauges.retained I (spareComparisonKey o)
        rw [PilotPrimary.retained_spareComparison]
        exact h
    · fin_cases b
      · exact Set.subset_inter (PilotPrimary.baseline_tube_own I hI o)
          (PilotPrimary.baseline_tube_transition I hI o side i)
      · exact Set.subset_inter (PilotPrimary.spare_tube_own I hI o)
          (PilotPrimary.spare_tube_transition I hI o side i)
  · intro ω
    rcases hw with rfl | ⟨side, i, rfl⟩
    · fin_cases b
      · exact (PilotPrimary.road_reuse I hI o ω).1
      · exact PilotPrimary.spare_comparison_reuse I hI o ω
    · fin_cases b
      · exact ((PilotPrimary.road_reuse I hI o ω).2 side i).1
      · exact ((PilotPrimary.road_reuse I hI o ω).2 side i).2

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
