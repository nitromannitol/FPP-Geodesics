/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.Config

/-!
# Measure-theoretic helpers for the divergence of the additive excess

Measure-theoretic input for `excess_diverges` (Part III, Section 4.4, `eq:excess-diverges`).

* `excessHeavyEvent w t γ n`: the translated heavy-bond event of the finite sweep argument, written as the
  event of `tendsto_measure_translated_heavy`;
* `measurableSet_excessHeavyEvent`: it is a Borel event (a countable intersection of measurable
  passage-time inequalities);
* `excessAux_ae_kernel_notMem`: if the output law `P.bind κ` is dominated by a multiple of `P`, a
  measurable `P`-null set is almost surely avoided by the output `κ ω`, for `P`-almost every input `ω`.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- The translated heavy event at scale `n` centred at `c_n = w - n e₁`: every geodesic path from the inner
to the outer boundary of the box has more than `γ` times its length bonds of weight `> t`. -/
@[expose] def excessHeavyEvent (w : ℤ × ℤ) (t γ : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ x y : ℤ × ℤ,
    max |(x - (w - ((n : ℤ), 0))).1| |(x - (w - ((n : ℤ), 0))).2| = (n : ℤ) →
    max |(y - (w - ((n : ℤ), 0))).1| |(y - (w - ((n : ℤ), 0))).2| = 2 * (n : ℤ) →
    ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
      γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)}

theorem measurable_excessAux_countP (t : ℝ) (l : List grid.Dart) :
    Measurable fun ω : Config => l.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_lt measurable_const
      ((measurable_pi_apply (⟨a.edge, a.edge_mem⟩ : Edge)).coe_nnreal_real)

theorem measurableSet_excessHeavyEvent (w : ℤ × ℤ) (t γ : ℝ) (n : ℕ) :
    MeasurableSet (excessHeavyEvent w t γ n) := by
  unfold excessHeavyEvent
  refine PartB.Transfer.measurableSet_all fun x => ?_
  refine PartB.Transfer.measurableSet_all fun y => ?_
  refine PartB.Transfer.measurableSet_imp (PartB.Transfer.measurableSet_const_pred _)
    (PartB.Transfer.measurableSet_imp (PartB.Transfer.measurableSet_const_pred _) ?_)
  refine PartB.Transfer.measurableSet_all fun p => ?_
  refine PartB.Transfer.measurableSet_imp (PartB.Transfer.measurableSet_const_pred _)
    (PartB.Transfer.measurableSet_imp (PartB.Transfer.measurableSet_isGeodesic measurable_id p) ?_)
  exact measurableSet_lt measurable_const
    ((measurable_from_nat (f := ((↑) : ℕ → ℝ))).comp (measurable_excessAux_countP t p.darts))

/-- A measurable `P`-null set is almost surely avoided by the output of a kernel whose output law is
dominated by a multiple of `P`. -/
theorem excessAux_ae_kernel_notMem {P : Measure Config} {κ : ProbabilityTheory.Kernel Config Config}
    {C : ℝ≥0∞} (hdom : P.bind κ ≤ C • P) {N : Set Config} (hN : MeasurableSet N) (hPN : P N = 0) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(κ ω), ω' ∉ N := by
  have h0 : P.bind κ N = 0 := by
    refine le_antisymm ((hdom N).trans ?_) bot_le
    simp [hPN]
  rw [Measure.bind_apply hN κ.aemeasurable] at h0
  have h1 := (lintegral_eq_zero_iff (κ.measurable_coe hN)).1 h0
  filter_upwards [h1] with ω hω
  exact measure_eq_zero_iff_ae_notMem.1 hω

end AhlbergHoffman.A2.Prescribed
