/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Wedge
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Deterministic depths and indices for random finite prefixes

Almost-sure convergence of paths gives agreement of each fixed prefix with probability tending
to one. Almost-sure inequality of two paths gives disagreement at a deterministic depth with
probability tending to one. These statements do not assume geodesicity.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measurableSet_agreeUpTo (g h : Config → ℕ → ℤ × ℤ)
    (hg : ∀ i, Measurable fun ω => g ω i) (hh : ∀ i, Measurable fun ω => h ω i) (m : ℕ) :
    MeasurableSet {ω | AgreeUpTo (g ω) (h ω) m} := by
  have heq : {ω | AgreeUpTo (g ω) (h ω) m} =
      ⋂ i : ℕ, ⋂ (_ : i ≤ m), {ω | g ω i = h ω i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, AgreeUpTo]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (hg i) (hh i)

/-- Prefix convergence in the product of discrete vertex spaces is eventual agreement of
each fixed finite prefix. -/
theorem eventually_agreeUpTo_of_tendsto {g : ℕ → ℕ → ℤ × ℤ} {h : ℕ → ℤ × ℤ}
    (hlim : Tendsto g atTop (𝓝 h)) (m : ℕ) :
    ∀ᶠ n in atTop, AgreeUpTo (g n) h m := by
  have hcoord (i : ℕ) : ∀ᶠ n in atTop, g n i = h i := by
    have hi := ((continuous_apply i).tendsto h).comp hlim
    exact hi.eventually ((isOpen_discrete ({h i} : Set (ℤ × ℤ))).mem_nhds rfl)
  induction m with
  | zero =>
      filter_upwards [hcoord 0] with n hn i hi
      have : i = 0 := by omega
      subst i
      exact hn
  | succ m ih =>
      filter_upwards [ih, hcoord (m + 1)] with n hn hlast i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hn i (by omega)
      · exact hlast

/-- A deterministic barrier index gives a prescribed common prefix outside arbitrarily
small probability, when the paths converge almost surely in prefixes. -/
theorem tendsto_measure_not_agreeUpTo (P : Measure Config) [IsFiniteMeasure P]
    (g : ℕ → Config → ℕ → ℤ × ℤ) (h : Config → ℕ → ℤ × ℤ)
    (hg : ∀ n i, Measurable fun ω => g n ω i)
    (hh : ∀ i, Measurable fun ω => h ω i)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (h ω))) (m : ℕ) :
    Tendsto (fun n => P {ω | ¬ AgreeUpTo (g n ω) (h ω) m}) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet {ω | ¬ AgreeUpTo (g n ω) (h ω) m} :=
    (measurableSet_agreeUpTo (g n) h (hg n) hh m).compl
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ω ∈ {ω | ¬ AgreeUpTo (g n ω) (h ω) m} ↔ ω ∈ (∅ : Set Config) := by
    filter_upwards [hlim] with ω hω
    filter_upwards [eventually_agreeUpTo_of_tendsto hω m] with n hn
    simp only [not_true_eq_false, hn, mem_empty_iff_false]
  simpa only [measure_empty] using
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hmeas hev

/-- Two almost-surely distinct random paths have different prefixes with probability
tending to one as the deterministic depth increases. -/
theorem tendsto_measure_agreeUpTo (P : Measure Config) [IsFiniteMeasure P]
    (g h : Config → ℕ → ℤ × ℤ)
    (hg : ∀ i, Measurable fun ω => g ω i) (hh : ∀ i, Measurable fun ω => h ω i)
    (hne : ∀ᵐ ω ∂P, g ω ≠ h ω) :
    Tendsto (fun m => P {ω | AgreeUpTo (g ω) (h ω) m}) atTop (𝓝 0) := by
  have hev : ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      ω ∈ {ω | AgreeUpTo (g ω) (h ω) m} ↔ ω ∈ (∅ : Set Config) := by
    filter_upwards [hne] with ω hω
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hω
    filter_upwards [eventually_ge_atTop i] with m hm
    have hnot : ¬ AgreeUpTo (g ω) (h ω) m := fun h => hi (h i hm)
    simp only [hnot, mem_empty_iff_false]
  simpa only [measure_empty] using
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (measurableSet_agreeUpTo g h hg hh) hev

end AhlbergHoffman.A2.PartC.Barrier
