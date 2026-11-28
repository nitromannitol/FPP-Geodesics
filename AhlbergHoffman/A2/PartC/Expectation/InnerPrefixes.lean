/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.InnerOrder
public import AhlbergHoffman.A2.PartC.Barrier.Prefixes

/-! # Measurable prefix errors for the inner approximants

For each fixed prefix depth, the approximation error tends to zero.
In the empty-gap alternative that error event is empty and the exact
canonical endpoint supplies the prefix alternative.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_lower_inner_prefix_cases (P : Measure Config) [IsFiniteMeasure P]
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    {rm : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGm : IsCanonicalFamily P Gm rm) (K : ℕ → Config → ℕ → ℤ × ℤ)
    (hKm : ∀ n k, Measurable fun ω => K n ω k)
    (hcase : (∀ᵐ ω ∂P, Tendsto (fun n => K n ω) atTop (𝓝 (Gm ω 0))) ∨
      ∃ (b : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F b ∧ GapEmpty P rm b ∧ ∀ n ω, K n ω = F ω 0) :
    ∃ (f : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
      (B : ℕ → ℕ → Set Config), IsCanonicalFamily P F f ∧
      (∀ m n, MeasurableSet (B m n)) ∧
      (∀ m, Tendsto (fun n => P (B m n)) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∀ m n, ω ∉ B m n → AgreeUpTo (K n ω) (Gm ω 0) m ∨
        (K n ω = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (Gm ω 0) g (F ω 0)) := by
  classical
  rcases hcase with hconv | ⟨b, F, hF, he, hconst⟩
  · let B : ℕ → ℕ → Set Config := fun m n => {ω | ¬ AgreeUpTo (K n ω) (Gm ω 0) m}
    have hgm (k : ℕ) : Measurable fun ω => Gm ω 0 k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGm.1.1)
    refine ⟨rm, Gm, B, hGm,
      fun m n => (Barrier.measurableSet_agreeUpTo (K n) (fun ω => Gm ω 0) (hKm n) hgm m).compl,
      fun m => Barrier.tendsto_measure_not_agreeUpTo P K (fun ω => Gm ω 0) hKm hgm hconv m, ?_⟩
    exact Eventually.of_forall fun ω m n hn => Or.inl (of_not_not hn)
  · refine ⟨b, F, fun _ _ => ∅, hF, fun _ _ => MeasurableSet.empty,
      fun _ => by simpa only [measure_empty] using tendsto_const_nhds, ?_⟩
    filter_upwards [expectation_ae_empty_interval_of_gapEmpty P hA20 hGm hF he] with ω he m n _
    exact Or.inr ⟨hconst n ω, he 0⟩

theorem expectation_upper_inner_prefix_cases (P : Measure Config) [IsFiniteMeasure P]
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    {rp : Plane →L[ℝ] ℝ} {Gp : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGp : IsCanonicalFamily P Gp rp) (K : ℕ → Config → ℕ → ℤ × ℤ)
    (hKm : ∀ n k, Measurable fun ω => K n ω k)
    (hcase : (∀ᵐ ω ∂P, Tendsto (fun n => K n ω) atTop (𝓝 (Gp ω 0))) ∨
      ∃ (a : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        IsCanonicalFamily P F a ∧ GapEmpty P a rp ∧ ∀ n ω, K n ω = F ω 0) :
    ∃ (f : Plane →L[ℝ] ℝ) (F : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
      (B : ℕ → ℕ → Set Config), IsCanonicalFamily P F f ∧
      (∀ m n, MeasurableSet (B m n)) ∧
      (∀ m, Tendsto (fun n => P (B m n)) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∀ m n, ω ∉ B m n → AgreeUpTo (K n ω) (Gp ω 0) m ∨
        (K n ω = F ω 0 ∧ ∀ g ∈ rays ω 0, ¬ EndsCCW (F ω 0) g (Gp ω 0)) := by
  classical
  rcases hcase with hconv | ⟨a, F, hF, he, hconst⟩
  · let B : ℕ → ℕ → Set Config := fun m n => {ω | ¬ AgreeUpTo (K n ω) (Gp ω 0) m}
    have hgp (k : ℕ) : Measurable fun ω => Gp ω 0 k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply 0).comp hGp.1.1)
    refine ⟨rp, Gp, B, hGp,
      fun m n => (Barrier.measurableSet_agreeUpTo (K n) (fun ω => Gp ω 0) (hKm n) hgp m).compl,
      fun m => Barrier.tendsto_measure_not_agreeUpTo P K (fun ω => Gp ω 0) hKm hgp hconv m, ?_⟩
    exact Eventually.of_forall fun ω m n hn => Or.inl (of_not_not hn)
  · refine ⟨a, F, fun _ _ => ∅, hF, fun _ _ => MeasurableSet.empty,
      fun _ => by simpa only [measure_empty] using tendsto_const_nhds, ?_⟩
    filter_upwards [expectation_ae_empty_interval_of_gapEmpty P hA20 hF hGp he] with ω he m n _
    exact Or.inr ⟨hconst n ω, he 0⟩

end AhlbergHoffman.A2.PartC
