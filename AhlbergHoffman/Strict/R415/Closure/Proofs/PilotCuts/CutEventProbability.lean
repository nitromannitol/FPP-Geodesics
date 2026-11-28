/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CutEvent
public import AhlbergHoffman.Strict.R415.Recipes.Access.CutTailsActual
import Mathlib.Tactic

/-! # The probability of the cut event

* **Removing the phase conditioning.** Under the product law, keeping the phases of one sample and
  the rest of an independent one is again a sample (`measurePreserving_merge`), and that merge is
  `withPhases`. So a measurable event has probability at most the supremum over phase assignments of
  its probability at fixed phases (`measure_le_of_withPhases`).
* **Union bound** over the cells of the box (`sourceCutEvent_compl_le`).
* **Asymptotics**: `(2 n^{L+5} + 1)² |T| (A/(λ n^{1−γ}))^m ≤ 9 |T| (A/λ)^m n^{−δ}` with
  `δ = m(1−γ) − (2L+10) > 0`, which is eventually at most `1/32` (`cutEvent_tail_le`,
  `exists_small_tail`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- Keeping the phases of `ω'` and the rest of `ω` is fixing the phases of `ω` to those of `ω'`. -/
theorem merge_phaseSet (I : Run P p S) (ω' ω : I.Ω) :
    merge (phaseSet I) ω' ω = withPhases I (fun k => ω' (phaseCoord I k)) ω := by
  funext i
  rcases i with e | r | k
  · have h : (Sum.inl e : I.Coord) ∉ phaseSet I := by
      rintro ⟨w, x, h⟩
      cases h
    simp only [merge, withPhases, h, ite_false]
  · have h : (Sum.inr (Sum.inl r) : I.Coord) ∉ phaseSet I := by
      rintro ⟨w, x, h⟩
      cases h
    simp only [merge, withPhases, h, ite_false]
  · have h : (Sum.inr (Sum.inr k) : I.Coord) ∈ phaseSet I := ⟨k.1, k.2, rfl⟩
    simp only [merge, withPhases, h, ite_true, phaseCoord]

/-- **Removing the phase conditioning**: a measurable event whose probability at every fixed
phase assignment is at most `B` has probability at most `B`. -/
theorem measure_le_of_withPhases (I : Run P p S) {E : Set I.Ω} (hE : MeasurableSet E)
    {B : ℝ≥0∞} (hB : ∀ π, I.Q F (withPhases I π ⁻¹' E) ≤ B) : I.Q F E ≤ B := by
  have hmp := measurePreserving_merge (World.coordinateLaw (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) F) (phaseSet I)
  have hQ : I.Q F = Measure.infinitePi (World.coordinateLaw (U := I.U) (d := I.periods)
    (m := I.plan.phaseSize) F) := rfl
  have hpre : I.Q F E = ((I.Q F).prod (I.Q F))
      ((fun q : I.Ω × I.Ω => merge (phaseSet I) q.1 q.2) ⁻¹' E) := by
    rw [hQ]
    exact (hmp.measure_preimage hE.nullMeasurableSet).symm
  rw [hpre, Measure.prod_apply (measurable_merge _ hE)]
  calc ∫⁻ ω', I.Q F (Prod.mk ω' ⁻¹'
        ((fun q : I.Ω × I.Ω => merge (phaseSet I) q.1 q.2) ⁻¹' E)) ∂I.Q F
      ≤ ∫⁻ _ω', B ∂I.Q F := lintegral_mono fun ω' => by
        have hset : Prod.mk ω' ⁻¹' ((fun q : I.Ω × I.Ω => merge (phaseSet I) q.1 q.2) ⁻¹' E) =
            withPhases I (fun k => ω' (phaseCoord I k)) ⁻¹' E := by
          ext ω
          simp only [mem_preimage, merge_phaseSet]
        rw [hset]
        exact hB _
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **Union bound for the cut event**: with a uniform tail `B` at fixed phases for every cell of
the box, the complement of the cut event has probability at most `|box| B`. -/
theorem sourceCutEvent_compl_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (R : ℕ)
    (lam : ℝ) (hE : MeasurableSet (sourceCutEvent hPF hp hMoment hμ D I o R lam)) {B : ℝ}
    (hB : ∀ c π, I.Q F {ω | lam * (I.n : ℝ) / gaugeNorm D I <
      (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)} ≤
        ENNReal.ofReal B) :
    I.Q F (sourceCutEvent hPF hp hMoment hμ D I o R lam)ᶜ ≤
      ENNReal.ofReal (((cellBox (0, 0) R).card : ℝ) * B) := by
  refine measure_le_of_withPhases I hE.compl fun π => ?_
  have hsub : withPhases I π ⁻¹' (sourceCutEvent hPF hp hMoment hμ D I o R lam)ᶜ ⊆
      ⋃ c ∈ cellBox (0, 0) R, {ω | lam * (I.n : ℝ) / gaugeNorm D I <
        (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)} := by
    intro ω hω
    simp only [mem_preimage, mem_compl_iff, sourceCutEvent, mem_ofPred_eq, not_forall,
      not_le] at hω
    obtain ⟨c, hc, hlt⟩ := hω
    exact mem_iUnion₂.mpr ⟨c, hc, hlt⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ c ∈ cellBox (0, 0) R, I.Q F {ω | lam * (I.n : ℝ) / gaugeNorm D I <
        (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)}
      ≤ ∑ _c ∈ cellBox (0, 0) R, ENNReal.ofReal B := Finset.sum_le_sum fun c _ => hB c π
    _ = ENNReal.ofReal (((cellBox (0, 0) R).card : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- The tail bound in closed form: `(2 n^{L+5} + 1)² T (A n^γ/(λ n))^m ≤ 9 T (A/λ)^m n^{−δ}`. -/
theorem cutEvent_tail_le (n L m : ℕ) (hn : 1 ≤ n) {γ A lam T : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hT : 0 ≤ T) :
    (((2 * n ^ (L + 5) + 1) * (2 * n ^ (L + 5) + 1) : ℕ) : ℝ) *
        (T * (A / (lam * (n : ℝ) / (n : ℝ) ^ γ)) ^ m) ≤
      9 * T * (A / lam) ^ m * (n : ℝ) ^ (-((1 - γ) * m - (2 * L + 10))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ (n : ℝ) ^ (L + 5) := one_le_pow₀ hn1
  have hbox : (((2 * n ^ (L + 5) + 1) * (2 * n ^ (L + 5) + 1) : ℕ) : ℝ) ≤
      9 * ((n : ℝ) ^ (L + 5)) ^ 2 := by
    push_cast
    nlinarith
  have hq : A / (lam * (n : ℝ) / (n : ℝ) ^ γ) = A / lam * (n : ℝ) ^ (γ - 1) := by
    rw [Real.rpow_sub hn0, Real.rpow_one]
    field_simp
  have hpow : (A / (lam * (n : ℝ) / (n : ℝ) ^ γ)) ^ m =
      (A / lam) ^ m * (n : ℝ) ^ ((γ - 1) * m) := by
    rw [hq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (γ - 1)), ← Real.rpow_mul hn0.le]
  have hexp : ((n : ℝ) ^ (L + 5)) ^ 2 * (n : ℝ) ^ ((γ - 1) * m) =
      (n : ℝ) ^ (-((1 - γ) * m - (2 * L + 10))) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  have hnn : 0 ≤ T * ((A / lam) ^ m * (n : ℝ) ^ ((γ - 1) * m)) := by
    have := div_nonneg hA hlam.le
    positivity
  rw [hpow]
  calc (((2 * n ^ (L + 5) + 1) * (2 * n ^ (L + 5) + 1) : ℕ) : ℝ) *
        (T * ((A / lam) ^ m * (n : ℝ) ^ ((γ - 1) * m)))
      ≤ 9 * ((n : ℝ) ^ (L + 5)) ^ 2 * (T * ((A / lam) ^ m * (n : ℝ) ^ ((γ - 1) * m))) :=
        mul_le_mul_of_nonneg_right hbox hnn
    _ = 9 * T * (A / lam) ^ m * (((n : ℝ) ^ (L + 5)) ^ 2 * (n : ℝ) ^ ((γ - 1) * m)) := by ring
    _ = 9 * T * (A / lam) ^ m * (n : ℝ) ^ (-((1 - γ) * m - (2 * L + 10))) := by rw [hexp]

/-- A negative power with a fixed constant is eventually at most `1/32`. -/
theorem exists_small_tail (K δ : ℝ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ x : ℝ, (M₀ : ℝ) ≤ x → K * x ^ (-δ) ≤ 1 / 32 := by
  have hlim : Tendsto (fun x : ℝ => K * x ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul K
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num)))
  exact ⟨⌈a⌉₊, fun x hx => (ha x ((Nat.le_ceil a).trans hx)).le⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts
