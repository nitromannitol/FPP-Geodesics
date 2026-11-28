/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.KernelShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.TemplateKernels
import Mathlib.Tactic

/-! # Product-kernel algebra on the run's sample space

For the explicit product kernel `K_A f (x) = ∫ f(merge A x y) dQ(y)`:
* it is additive almost surely, for integrable integrands (`ae_signedKernel_add`,
  `ae_signedKernel_sub`, `ae_signedKernel_sum`): almost every section of an integrable
  function along the merge is integrable (Fubini, `measurePreserving_merge`);
* it contracts `L¹` (`integral_abs_signedKernel_le`);
* keeping only the phases, it is the mean of a function that reads no phase
  (`signedKernel_phase_of_phaseFree`);
* two kept sets with the same trace on the read coordinates give the same kernel
  (`signedKernel_congr_of`);
* a function measurable for the observation of `A` reads only `A` (`dependsOn_of_measurable`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- A function measurable for the observation of `A` reads only the coordinates in `A`. -/
theorem dependsOn_of_measurable (I : Run P p S) {A : Set I.Coord} {f : I.Ω → ℝ}
    (hf : Measurable[World.observation A] f) (x y : I.Ω) (hxy : ∀ i ∈ A, x i = y i) :
    f x = f y :=
  Access.eq_of_measurable_iSup_comap hf hxy

/-- Almost every section of an integrable function along the merge is integrable. -/
theorem ae_integrable_merge (I : Run P p S) (A : Set I.Coord) {f : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) :
    ∀ᵐ x ∂I.Q F, Integrable (fun y => f (Access.merge A x y)) (I.Q F) := by
  have hm := Access.measurePreserving_merge (World.coordinateLaw I.U I.periods I.plan.phaseSize F) A
  have hi : Integrable (fun q : I.Ω × I.Ω => f (Access.merge A q.1 q.2)) ((I.Q F).prod (I.Q F)) :=
    hm.integrable_comp_of_integrable hf
  exact hi.prod_right_ae

theorem ae_signedKernel_add (I : Run P p S) (A : Set I.Coord) {f g : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) (hg : Integrable g (I.Q F)) :
    ∀ᵐ x ∂I.Q F, Access.signedKernel (I.Q F) A (fun ω => f ω + g ω) x =
      Access.signedKernel (I.Q F) A f x + Access.signedKernel (I.Q F) A g x := by
  filter_upwards [ae_integrable_merge I A hf, ae_integrable_merge I A hg] with x hfx hgx
  exact integral_add hfx hgx

theorem ae_signedKernel_sub (I : Run P p S) (A : Set I.Coord) {f g : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) (hg : Integrable g (I.Q F)) :
    ∀ᵐ x ∂I.Q F, Access.signedKernel (I.Q F) A (fun ω => f ω - g ω) x =
      Access.signedKernel (I.Q F) A f x - Access.signedKernel (I.Q F) A g x := by
  filter_upwards [ae_integrable_merge I A hf, ae_integrable_merge I A hg] with x hfx hgx
  exact integral_sub hfx hgx

theorem ae_signedKernel_sum (I : Run P p S) (A : Set I.Coord) {ι : Type*} (s : Finset ι)
    {f : ι → I.Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) (I.Q F)) :
    ∀ᵐ x ∂I.Q F, Access.signedKernel (I.Q F) A (fun ω => ∑ i ∈ s, f i ω) x =
      ∑ i ∈ s, Access.signedKernel (I.Q F) A (f i) x := by
  have h : ∀ᵐ x ∂I.Q F, ∀ i ∈ s, Integrable (fun y => f i (Access.merge A x y)) (I.Q F) :=
    (Filter.eventually_all_finset s).2 fun i hi => ae_integrable_merge I A (hf i hi)
  filter_upwards [h] with x hx
  exact integral_finsetSum s hx

/-- **The kernel contracts `L¹`.** -/
theorem integral_abs_signedKernel_le (I : Run P p S) (A : Set I.Coord) {f : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) :
    (∫ x, |Access.signedKernel (I.Q F) A f x| ∂I.Q F) ≤ ∫ x, |f x| ∂I.Q F := by
  set g := hf.aestronglyMeasurable.mk f with hgdef
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[I.Q F] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgi : Integrable g (I.Q F) := hf.congr hfg
  have hK := PilotReplacement.ae_signedKernel_congr I A hfg
  have hgabs : Measurable (fun y => |g y|) := continuous_abs.measurable.comp hgm
  have hki : Integrable (Access.signedKernel (I.Q F) A (fun y => |g y|)) (I.Q F) :=
    Access.integrable_signedKernel _ A hgi.abs
  have hle : ∀ x, |Access.signedKernel (I.Q F) A g x| ≤
      Access.signedKernel (I.Q F) A (fun y => |g y|) x := fun x => abs_integral_le_integral_abs
  calc (∫ x, |Access.signedKernel (I.Q F) A f x| ∂I.Q F)
      = ∫ x, |Access.signedKernel (I.Q F) A g x| ∂I.Q F :=
        integral_congr_ae (hK.mono fun x hx => by simp only [hx])
    _ ≤ ∫ x, Access.signedKernel (I.Q F) A (fun y => |g y|) x ∂I.Q F :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hki
          (Filter.Eventually.of_forall hle)
    _ = ∫ x, |g x| ∂I.Q F := Access.integral_signedKernel _ A hgabs hgi.abs
    _ = ∫ x, |f x| ∂I.Q F := integral_congr_ae (hfg.mono fun x hx => by simp only [hx])

/-- The difference of two kernels of `f` has `L¹` norm at most `2 ‖f‖₁`. -/
theorem integral_abs_signedKernel_sub_le (I : Run P p S) (A B : Set I.Coord) {f : I.Ω → ℝ}
    (hf : Integrable f (I.Q F)) :
    (∫ x, |Access.signedKernel (I.Q F) A f x - Access.signedKernel (I.Q F) B f x| ∂I.Q F) ≤
      2 * ∫ x, |f x| ∂I.Q F := by
  have hA := (Access.integrable_signedKernel _ A hf).abs
  have hB := (Access.integrable_signedKernel _ B hf).abs
  calc (∫ x, |Access.signedKernel (I.Q F) A f x - Access.signedKernel (I.Q F) B f x| ∂I.Q F)
      ≤ ∫ x, (|Access.signedKernel (I.Q F) A f x| + |Access.signedKernel (I.Q F) B f x|) ∂I.Q F :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hA.add hB)
          (Filter.Eventually.of_forall fun _ => abs_sub _ _)
    _ = (∫ x, |Access.signedKernel (I.Q F) A f x| ∂I.Q F) +
        ∫ x, |Access.signedKernel (I.Q F) B f x| ∂I.Q F := integral_add hA hB
    _ ≤ 2 * ∫ x, |f x| ∂I.Q F := by
        have h1 := integral_abs_signedKernel_le I A hf
        have h2 := integral_abs_signedKernel_le I B hf
        linarith

omit [IsProbabilityMeasure F] in
/-- **Keeping only the phases, the kernel of a phase-free function is its mean.** -/
theorem signedKernel_phase_of_phaseFree (I : Run P p S) {f : I.Ω → ℝ}
    (hf : ∀ x y : I.Ω, (∀ i, i ∉ Fields.phaseCoordinates (I := I) → x i = y i) → f x = f y)
    (x : I.Ω) :
    Access.signedKernel (I.Q F) (Fields.phaseCoordinates (I := I)) f x = ∫ y, f y ∂I.Q F := by
  unfold Access.signedKernel
  congr 1
  funext y
  exact hf _ _ fun i hi => by simp only [Access.merge, hi, ite_false]

omit [IsProbabilityMeasure F] in
/-- Kept sets with the same trace on the read coordinates give the same kernel. -/
theorem signedKernel_congr_of (I : Run P p S) {A B M : Set I.Coord} (hAB : A ∩ M = B ∩ M)
    {f : I.Ω → ℝ} (hf : ∀ x y : I.Ω, (∀ i ∈ M, x i = y i) → f x = f y) (x : I.Ω) :
    Access.signedKernel (I.Q F) A f x = Access.signedKernel (I.Q F) B f x := by
  unfold Access.signedKernel
  congr 1
  funext y
  apply hf
  intro i hi
  have hiff : i ∈ A ↔ i ∈ B :=
    ⟨fun h => ((Set.ext_iff.1 hAB i).1 ⟨h, hi⟩).1, fun h => ((Set.ext_iff.1 hAB i).2 ⟨h, hi⟩).1⟩
  simp only [Access.merge, hiff]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
