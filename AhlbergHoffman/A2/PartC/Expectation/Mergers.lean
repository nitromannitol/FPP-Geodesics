/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.PartC.Barrier.Probability
public import Mathlib.Data.Fintype.BigOperators

/-! # A deterministic coalescence depth for finitely many roots

Coalescence is used only for the canonical families. The event below asks
for one common vertex reached by every selected root within a bounded
number of steps; it imposes no covariance on the rooted approximants.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

def expectationMergerEvent (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    {ι : Type*} (x : ι → ℤ × ℤ) (m : ℕ) : Set Config :=
  {ω | ∃ z : ℤ × ℤ, ∀ i, ∃ n ≤ m, G ω (x i) n = z}

theorem expectation_measurableSet_mergerEvent {ι : Type*} [Countable ι]
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (x : ι → ℤ × ℤ) (m : ℕ) : MeasurableSet (expectationMergerEvent G x m) := by
  have heq : expectationMergerEvent G x m =
      ⋃ z : ℤ × ℤ, ⋂ i : ι, ⋃ n : ℕ, ⋃ (_ : n ≤ m), {ω | G ω (x i) n = z} := by
    ext ω
    simp only [expectationMergerEvent, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
  rw [heq]
  apply MeasurableSet.iUnion
  intro z
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro _
  exact measurableSet_eq_fun
    ((measurable_pi_apply n).comp ((measurable_pi_apply (x i)).comp hG)) measurable_const

theorem expectation_mergerEvent_mono {ι : Type*}
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (x : ι → ℤ × ℤ) :
    Monotone (expectationMergerEvent G x) := by
  rintro m n hmn ω ⟨z, hz⟩
  exact ⟨z, fun i => (hz i).imp fun _ hn => ⟨hn.1.trans hmn, hn.2⟩⟩

theorem expectation_common_vertex_of_coalesce {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℤ × ℤ) (base : ℕ → ℤ × ℤ)
    (hco : ∀ i, Coalesce (g i) base) :
    ∃ m : ℕ, ∃ z : ℤ × ℤ, ∀ i, ∃ n ≤ m, g i n = z := by
  classical
  choose a b hab using hco
  let N := Finset.univ.sup b
  let t : ι → ℕ := fun i => a i + (N - b i)
  refine ⟨Finset.univ.sup t, base N, fun i => ⟨t i, Finset.le_sup (Finset.mem_univ i), ?_⟩⟩
  have hb : b i ≤ N := Finset.le_sup (Finset.mem_univ i)
  simpa only [t, Nat.add_sub_cancel' hb] using hab i (N - b i)

theorem expectation_tendsto_merger_failure {ι : Type*} [Fintype ι]
    (P : Measure Config) [IsFiniteMeasure P]
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G)
    (x : ι → ℤ × ℤ) :
    Tendsto (fun m => P (expectationMergerEvent G x m)ᶜ) atTop (𝓝 0) := by
  apply Barrier.tendsto_measure_zero_of_ae_eventually_not_mem P
    (fun m => (expectationMergerEvent G x m)ᶜ)
    (fun m => (expectation_measurableSet_mergerEvent hG.1 x m).compl)
  filter_upwards [hG.2.2.2] with ω hω
  obtain ⟨m, z, hz⟩ := expectation_common_vertex_of_coalesce
    (fun i => G ω (x i)) (G ω 0) (fun i => hω (x i) 0)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fun hnot => hnot (expectation_mergerEvent_mono G x hn ⟨z, hz⟩)

end AhlbergHoffman.A2.PartC
