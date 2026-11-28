/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.CommonLocal
import Mathlib.Tactic

/-! # One offset of the common-gauge comparison

For the offset mesh `a`, the summand of the phased gauge at the preserved cut `m`, minus the
summand of the common gauge, is `offsetErr`. Write `V_x − V_ref = Q − ∑ₙ Dₙ − ∑ⱼ Dʳⱼ`
(`delta_decomp`). Then:
* the phase kernel of `V_x` is its mean, the common mean;
* the window kernel of `Q` is the common kernel, and its phase kernel is its mean;
* each route increment is its local representative `eⱼ` (which ignores the window) plus an error.
So almost surely
`offsetErr = −∑ₙ (K_{W∪Φ} − K_Φ) Dₙ − ∑ⱼ (K_{W∪Φ} − K_Φ)(Dʳⱼ − eⱼ)`. Its `L¹` norm is at most
`2 L₀ β + 10 C β` (`offsetErr_bound`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The window of the phased gauge of the preserved cut `m` in world `w`, offset `a`. -/
def gWin (I : Run P p S) (w : WorldKey) (o b : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) :
    Set I.Coord :=
  {i | Gauges.cell I w a i ∈ Fields.square (phasedRadius I)
    (Gauges.registration I a (w, preservedCopy I o b, m, 0))}

/-- The common window of the preserved cut `m`, offset `a`. -/
def cWin (I : Run P p S) (o b : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) : Set I.Coord :=
  {q | q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b) ∧
    Gauges.cell I (preservedWorld o b) a q ∈ Fields.square (phasedRadius I)
      (Gauges.registration I a (preservedWorld o b, preservedCopy I o b, m, 0))}

/-- The increment from the preserved cut `m` to its far reference. -/
def gDelta (I : Run P p S) (w : WorldKey) (o b : Fin 2) (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ)
    (ω : I.Ω) : ℝ :=
  Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
    Gauges.potential hPF hp hMoment hμ I (phasedReference I w a
      (Gauges.registration I a (w, preservedCopy I o b, m, 0) +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))) ω) ω

/-- One offset's error between the phased gauge and the common gauge. -/
def offsetErr (I : Run P p S) (w : WorldKey) (o b : Fin 2) (a : Fin (I.plan.phaseSize : ℕ))
    (m : ℤ) (ω : I.Ω) : ℝ :=
  Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
      (Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0)) ω +
    Access.signedKernel (I.Q F) (gWin I w o b a m ∪ Fields.phaseCoordinates (I := I))
      (gDelta hPF hp hMoment hμ I w o b a m) ω -
    Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I))
      (gDelta hPF hp hMoment hμ I w o b a m) ω -
    Access.signedKernel (I.Q F) (cWin I o b a m)
      (commonSpan I (preservedWorld o b) (preservedCopy I o b) m) ω -
    (∫ ω', Gauges.potential hPF hp hMoment hμ I
      (commonMeanWorld (preservedWorld o b), preservedCopy I o b, m, 0) ω' ∂I.Q F) +
    ∫ ω', commonSpan I (preservedWorld o b) (preservedCopy I o b) m ω' ∂I.Q F

/-- The route increment of trip `j`. -/
abbrev routeInc (I : Run P p S) (w : WorldKey) (o b : Fin 2) (a : Fin (I.plan.phaseSize : ℕ))
    (m : ℤ) (j : Fin 5) (ω : I.Ω) : ℝ :=
  Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a m ⟨j.val + 1, by omega⟩ ω) ω -
    Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I w o b a m ⟨j.val, by omega⟩ ω) ω

/-- **One offset of the comparison.** -/
theorem offsetErr_bound (I : Run P p S) (hI : Improvement.Side I) (o b : Fin 2)
    (kind kind₀ : WorldKind) (i' : ℤ) (w : WorldKey)
    (hW : w = Gauges.worldKey kind o (i' • I.periods o))
    (hw₀ : preservedWorld o b = Gauges.worldKey kind₀ o 0)
    (hsub : Gauges.trackingEdges I (preservedCopy I o b) ⊆
      Gauges.retained I (preservedWorld o b) ∩ Gauges.retained I w)
    (hroad : ∀ ω, Gauges.road I w (preservedCopy I o b) ω =
      Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω)
    (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ)
    (hmean : (∫ ω, Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω ∂I.Q F) =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I (comparisonWorld o b, preservedCopy I o b, m, 0) ω
        ∂I.Q F)
    {Cb : ℝ}
    (hroute : ∀ j : Fin 5, ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I w o b a m j ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧ Integrable (routeInc hPF hp hMoment hμ I w o b a m j) (I.Q F) ∧
      (∫ ω, |e ω - routeInc hPF hp hMoment hμ I w o b a m j ω| ∂I.Q F) ≤ Cb * I.β) :
    Integrable (offsetErr hPF hp hMoment hμ I w o b a m) (I.Q F) ∧
    (∫ ω, |offsetErr hPF hp hMoment hμ I w o b a m ω| ∂I.Q F) ≤
      (2 * (commonLag I : ℝ) + 10 * Cb) * I.β := by
  have hdiv := hI.local_side.divisible
  have hor : Gauges.orientation w = o := by rw [hW, Gauges.orientation_worldKey]
  choose e hem hei hDi hb using hroute
  set Φ := Fields.phaseCoordinates (I := I) with hΦ
  set W := gWin I w o b a m ∪ Φ with hWdef
  set Q := commonSpan I (preservedWorld o b) (preservedCopy I o b) m with hQdef
  set D : ℕ → I.Ω → ℝ := fun i => pdef hPF hp hMoment hμ I w (preservedCopy I o b)
    (m - commonLag I + i) with hDdef
  set R : Fin 5 → I.Ω → ℝ := routeInc hPF hp hMoment hμ I w o b a m with hRdef
  set Qw : I.Ω → ℝ := fun ω => P2.rawOccurrenceCost I.f.h (Gauges.environment I w ω)
    (Gauges.road I w (preservedCopy I o b) ω)
    (cutParameter (Gauges.road I w (preservedCopy I o b) ω) ((m - commonLag I : ℤ) : ℝ))
    (cutParameter (Gauges.road I w (preservedCopy I o b) ω) (m : ℝ)) with hQwdef
  -- integrability of the pieces
  have hDb := fun i : ℕ => PilotPrimary.actualDefect_bound hPF hp hMoment hμ I hI w
    (preservedCopy I o b) (m - commonLag I + i)
  have hDint : ∀ i, Integrable (D i) (I.Q F) := fun i => (hDb i).1
  have hDsum : Integrable (fun ω => ∑ i ∈ Finset.range (commonLag I), D i ω) (I.Q F) :=
    integrable_finsetSum _ fun i _ => hDint i
  have hQw : Qw = fun ω => ∑ i ∈ Finset.range (commonLag I), D i ω +
      (Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
        Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m - commonLag I, 0) ω) := by
    funext ω
    have h := span_rawOcc hPF hp hMoment hμ I w (preservedCopy I o b) (m - commonLag I)
      (commonLag I) ω
    rw [show m - (commonLag I : ℤ) + (commonLag I : ℤ) = m by ring] at h
    exact h
  have hQwi : Integrable Qw (I.Q F) := by
    rw [hQw]
    exact hDsum.add ((Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _).sub
      (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _))
  have hQae : Qw =ᵐ[I.Q F] Q := ae_span_eq hPF I hdiv o b w hsub hroad m
  have hQi : Integrable Q (I.Q F) := hQwi.congr hQae
  have hRe : ∀ j, Integrable (fun ω => R j ω - e j ω) (I.Q F) := fun j => (hDi j).sub (hei j)
  have hRsum : Integrable (fun ω => ∑ j : Fin 5, R j ω) (I.Q F) :=
    integrable_finsetSum _ fun j _ => hDi j
  -- the decomposition of the increment
  have hΔ : gDelta hPF hp hMoment hμ I w o b a m =
      fun ω => Qw ω - ∑ i ∈ Finset.range (commonLag I), D i ω - ∑ j : Fin 5, R j ω := by
    funext ω
    exact delta_decomp hPF hp hMoment hμ I w o b a m ω
  -- almost sure splitting of a kernel of the increment
  have hsplit : ∀ A : Set I.Coord, ∀ᵐ ω ∂I.Q F,
      Access.signedKernel (I.Q F) A (gDelta hPF hp hMoment hμ I w o b a m) ω =
        Access.signedKernel (I.Q F) A Q ω -
          ∑ i ∈ Finset.range (commonLag I), Access.signedKernel (I.Q F) A (D i) ω -
          ∑ j : Fin 5, (Access.signedKernel (I.Q F) A (fun ω' => R j ω' - e j ω') ω +
            Access.signedKernel (I.Q F) A (e j) ω) := by
    intro A
    rw [hΔ]
    have h1 : ∀ᵐ ω ∂I.Q F, Access.signedKernel (I.Q F) A (fun ω => Qw ω -
        ∑ i ∈ Finset.range (commonLag I), D i ω - ∑ j : Fin 5, R j ω) ω =
        Access.signedKernel (I.Q F) A
          (fun ω => Qw ω - ∑ i ∈ Finset.range (commonLag I), D i ω) ω -
        Access.signedKernel (I.Q F) A (fun ω => ∑ j : Fin 5, R j ω) ω :=
      ae_signedKernel_sub I A (hQwi.sub hDsum) hRsum
    have h2 : ∀ᵐ ω ∂I.Q F, Access.signedKernel (I.Q F) A
        (fun ω => Qw ω - ∑ i ∈ Finset.range (commonLag I), D i ω) ω =
        Access.signedKernel (I.Q F) A Qw ω -
        Access.signedKernel (I.Q F) A (fun ω => ∑ i ∈ Finset.range (commonLag I), D i ω) ω :=
      ae_signedKernel_sub I A hQwi hDsum
    have h3 := ae_signedKernel_sum I A (Finset.range (commonLag I)) (fun i _ => hDint i)
    have h4 := ae_signedKernel_sum I A (Finset.univ : Finset (Fin 5)) (fun j _ => hDi j)
    have h5 := PilotReplacement.ae_signedKernel_congr I A hQae
    have h6 : ∀ᵐ ω ∂I.Q F, ∀ j ∈ (Finset.univ : Finset (Fin 5)),
        Access.signedKernel (I.Q F) A (R j) ω =
          Access.signedKernel (I.Q F) A (fun ω' => R j ω' - e j ω') ω +
            Access.signedKernel (I.Q F) A (e j) ω := by
      refine (Filter.eventually_all_finset _).2 fun j _ => ?_
      have h := ae_signedKernel_add I A (hRe j) (hei j)
      simp only [sub_add_cancel] at h
      exact h
    filter_upwards [h1, h2, h3, h4, h5, h6] with ω e1 e2 e3 e4 e5 e6
    rw [e1, e2, e5, e3, e4, Finset.sum_congr rfl e6]
  -- pointwise identities
  have hV : ∀ ω, Access.signedKernel (I.Q F) Φ
      (Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0)) ω =
      ∫ ω', Gauges.potential hPF hp hMoment hμ I
        (commonMeanWorld (preservedWorld o b), preservedCopy I o b, m, 0) ω' ∂I.Q F := by
    intro ω
    rw [signedKernel_phase_of_phaseFree I
      (potential_preserved_phaseFree hPF hp hMoment hμ I w o b m), hmean,
      commonMeanWorld_preserved]
  have hQW : ∀ ω, Access.signedKernel (I.Q F) W Q ω =
      Access.signedKernel (I.Q F) (cWin I o b a m) Q ω := by
    intro ω
    subst hW
    exact signedKernel_congr_of I (window_trace I kind kind₀ o b i' hw₀ a m)
      (commonSpan_dependsOn I o b m) ω
  have hQΦ : ∀ ω, Access.signedKernel (I.Q F) Φ Q ω = ∫ ω', Q ω' ∂I.Q F := fun ω =>
    signedKernel_phase_of_phaseFree I (commonSpan_phaseFree I o b m) ω
  have heW : ∀ j ω, Access.signedKernel (I.Q F) W (e j) ω =
      Access.signedKernel (I.Q F) Φ (e j) ω := fun j ω =>
    signedKernel_congr_of I (route_trace I w o b hor a m j) (dependsOn_of_measurable I (hem j)) ω
  -- the almost sure bound
  set G : I.Ω → ℝ := fun ω =>
    ∑ i ∈ Finset.range (commonLag I),
      |Access.signedKernel (I.Q F) W (D i) ω - Access.signedKernel (I.Q F) Φ (D i) ω| +
    ∑ j : Fin 5, |Access.signedKernel (I.Q F) W (fun ω' => R j ω' - e j ω') ω -
      Access.signedKernel (I.Q F) Φ (fun ω' => R j ω' - e j ω') ω| with hGdef
  have hle : ∀ᵐ ω ∂I.Q F, |offsetErr hPF hp hMoment hμ I w o b a m ω| ≤ G ω := by
    filter_upwards [hsplit W, hsplit Φ] with ω hW' hΦ'
    have hid : offsetErr hPF hp hMoment hμ I w o b a m ω =
        -(∑ i ∈ Finset.range (commonLag I),
          (Access.signedKernel (I.Q F) W (D i) ω - Access.signedKernel (I.Q F) Φ (D i) ω)) -
        ∑ j : Fin 5, (Access.signedKernel (I.Q F) W (fun ω' => R j ω' - e j ω') ω -
          Access.signedKernel (I.Q F) Φ (fun ω' => R j ω' - e j ω') ω) := by
      unfold offsetErr
      rw [hV ω, hW', hΦ', hQW ω, hQΦ ω, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_add_distrib, heW]
      ring
    rw [hid]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    · exact Finset.abs_sum_le_sum_abs _ _
  -- the bound on the mean of the envelope
  have hkW : ∀ (A : Set I.Coord) (f : I.Ω → ℝ), Integrable f (I.Q F) →
      Integrable (fun ω => |Access.signedKernel (I.Q F) W f ω -
        Access.signedKernel (I.Q F) A f ω|) (I.Q F) := fun A f hf =>
    ((Access.integrable_signedKernel _ W hf).sub (Access.integrable_signedKernel _ A hf)).abs
  have hGi : Integrable G (I.Q F) :=
    (integrable_finsetSum _ fun i _ => hkW Φ _ (hDint i)).add
      (integrable_finsetSum _ fun j _ => hkW Φ _ (hRe j))
  have hGmean : (∫ ω, G ω ∂I.Q F) ≤ (2 * (commonLag I : ℝ) + 10 * Cb) * I.β := by
    rw [hGdef, integral_add (integrable_finsetSum _ fun i _ => hkW Φ _ (hDint i))
      (integrable_finsetSum _ fun j _ => hkW Φ _ (hRe j)),
      integral_finsetSum _ fun i _ => hkW Φ _ (hDint i),
      integral_finsetSum _ fun j _ => hkW Φ _ (hRe j)]
    have h1 : ∀ i ∈ Finset.range (commonLag I),
        (∫ ω, |Access.signedKernel (I.Q F) W (D i) ω -
          Access.signedKernel (I.Q F) Φ (D i) ω| ∂I.Q F) ≤ 2 * I.β := by
      intro i _
      refine (integral_abs_signedKernel_sub_le I W Φ (hDint i)).trans ?_
      have habs : (∫ ω, |D i ω| ∂I.Q F) = ∫ ω, D i ω ∂I.Q F :=
        integral_congr_ae ((hDb i).2.2.mono fun ω h => abs_of_nonneg h)
      rw [habs]
      linarith [(hDb i).2.1]
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
        (∫ ω, |Access.signedKernel (I.Q F) W (fun ω' => R j ω' - e j ω') ω -
          Access.signedKernel (I.Q F) Φ (fun ω' => R j ω' - e j ω') ω| ∂I.Q F) ≤
          2 * (Cb * I.β) := by
      intro j _
      refine (integral_abs_signedKernel_sub_le I W Φ (hRe j)).trans ?_
      have habs : (∫ ω, |R j ω - e j ω| ∂I.Q F) = ∫ ω, |e j ω - R j ω| ∂I.Q F :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => abs_sub_comm _ _)
      rw [habs]
      linarith [hb j]
    have s1 := Finset.sum_le_sum h1
    have s2 := Finset.sum_le_sum h2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s2
    push_cast at s1 s2
    nlinarith [I.β_pos]
  have hΔi : Integrable (gDelta hPF hp hMoment hμ I w o b a m) (I.Q F) := by
    rw [hΔ]
    exact (hQwi.sub hDsum).sub hRsum
  refine ⟨?_, (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hGi
    hle).trans hGmean⟩
  unfold offsetErr
  exact (((((Access.integrable_signedKernel _ Φ
    (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _)).add
    (Access.integrable_signedKernel _ W hΔi)).sub (Access.integrable_signedKernel _ Φ hΔi)).sub
    (Access.integrable_signedKernel _ (cWin I o b a m) hQi)).sub (integrable_const _)).add
    (integrable_const _)

theorem phasedRegistration_preserved (I : Run P p S) (w : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (m : ℤ) (ω : I.Ω) :
    phasedRegistration I a (w, preservedCopy I o b, m, 0) ω =
      Gauges.registration I a (w, preservedCopy I o b, m, 0) := by
  unfold phasedRegistration phasedNominalPoint Gauges.displacement Gauges.registration
    Gauges.nominalPoint
  rw [preservedCopy_phase, PilotPrimary.offsetVector_zero, add_zero]

theorem avg_sub_avg {n : ℕ} (hn : (n : ℝ) ≠ 0) (G H : Fin n → ℝ) (c₁ c₂ : ℝ) :
    (∑ a, G a) / (n : ℝ) - (c₁ + (∑ a, H a) / (n : ℝ) - c₂) =
      (∑ a, (G a - H a - c₁ + c₂)) / (n : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- **The per-cut difference is the average of the offset errors.** -/
theorem gauge_sub_eq (I : Run P p S) (w : WorldKey) (o b : Fin 2) (m : ℤ) (ω : I.Ω) :
    phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
      commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω =
      (∑ a : Fin (I.plan.phaseSize : ℕ), offsetErr hPF hp hMoment hμ I w o b a m ω) /
        (I.plan.phaseSize : ℝ) := by
  have hM : ((I.plan.phaseSize : ℕ) : ℝ) ≠ 0 := by
    have := I.plan.phaseSize.pos
    positivity
  unfold phasedGauge commonGauge offsetErr gWin cWin gDelta
  simp only [phasedRegistration_preserved, labelWorld]
  exact avg_sub_avg hM _ _ _ _

/-- **The comparison of the phased and the common gauge at one preserved cut.** -/
theorem cut_bound (I : Run P p S) (hI : Improvement.Side I) (o b : Fin 2)
    (kind kind₀ : WorldKind) (i' : ℤ) (w : WorldKey)
    (hW : w = Gauges.worldKey kind o (i' • I.periods o))
    (hw₀ : preservedWorld o b = Gauges.worldKey kind₀ o 0)
    (hsub : Gauges.trackingEdges I (preservedCopy I o b) ⊆
      Gauges.retained I (preservedWorld o b) ∩ Gauges.retained I w)
    (hroad : ∀ ω, Gauges.road I w (preservedCopy I o b) ω =
      Gauges.road I (preservedWorld o b) (preservedCopy I o b) ω) (m : ℤ)
    (hmean : (∫ ω, Gauges.potential hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω ∂I.Q F) =
      ∫ ω, Gauges.potential hPF hp hMoment hμ I (comparisonWorld o b, preservedCopy I o b, m, 0) ω
        ∂I.Q F)
    {Cb : ℝ}
    (hroute : ∀ (a : Fin (I.plan.phaseSize : ℕ)) (j : Fin 5), ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I w o b a m j ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧ Integrable (routeInc hPF hp hMoment hμ I w o b a m j) (I.Q F) ∧
      (∫ ω, |e ω - routeInc hPF hp hMoment hμ I w o b a m j ω| ∂I.Q F) ≤ Cb * I.β) :
    Integrable (fun ω => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
      commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω) (I.Q F) ∧
    (∫ ω, |phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
      commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω| ∂I.Q F) ≤
      (2 * (commonLag I : ℝ) + 10 * Cb) * I.β := by
  have hM : (0 : ℝ) < (I.plan.phaseSize : ℝ) := by exact_mod_cast I.plan.phaseSize.pos
  have hb := fun a => offsetErr_bound hPF hp hMoment hμ I hI o b kind kind₀ i' w hW hw₀ hsub hroad
    a m hmean (hroute a)
  have hfun : (fun ω => phasedGauge hPF hp hMoment hμ I (w, preservedCopy I o b, m, 0) ω -
      commonGauge hPF hp hMoment hμ I (preservedWorld o b) (preservedCopy I o b) m ω) =
      fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ), offsetErr hPF hp hMoment hμ I w o b a m ω) /
        (I.plan.phaseSize : ℝ) := funext (gauge_sub_eq hPF hp hMoment hμ I w o b m)
  have hsum : Integrable (fun ω => ∑ a : Fin (I.plan.phaseSize : ℕ),
      offsetErr hPF hp hMoment hμ I w o b a m ω) (I.Q F) :=
    integrable_finsetSum _ fun a _ => (hb a).1
  refine ⟨by rw [hfun]; exact hsum.div_const _, ?_⟩
  simp only [gauge_sub_eq hPF hp hMoment hμ I w o b m]
  have habs : Integrable (fun ω => (∑ a : Fin (I.plan.phaseSize : ℕ),
      |offsetErr hPF hp hMoment hμ I w o b a m ω|) / (I.plan.phaseSize : ℝ)) (I.Q F) :=
    (integrable_finsetSum _ fun a _ => (hb a).1.abs).div_const _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) habs
    (Filter.Eventually.of_forall fun ω => ?_)).trans ?_
  · dsimp only
    rw [abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hM.le
  · rw [integral_div, integral_finsetSum _ fun a _ => (hb a).1.abs, div_le_iff₀ hM]
    calc ∑ a : Fin (I.plan.phaseSize : ℕ),
          ∫ ω, |offsetErr hPF hp hMoment hμ I w o b a m ω| ∂I.Q F
        ≤ ∑ _a : Fin (I.plan.phaseSize : ℕ), (2 * (commonLag I : ℝ) + 10 * Cb) * I.β :=
          Finset.sum_le_sum fun a _ => (hb a).2
      _ = (2 * (commonLag I : ℝ) + 10 * Cb) * I.β * (I.plan.phaseSize : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
