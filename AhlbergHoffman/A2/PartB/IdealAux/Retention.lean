/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Measurability
public import AhlbergHoffman.Infra.WeakLimit

/-!
# Retaining agreement with a marked family

In the ideal cut lemma the family paths must be retained as coordinates of the weakly converging laws.
Agreement of each fixed prefix is then a closed condition. An error tending to zero can be
removed by Portmanteau, and continuity from above retains full-ray agreement. The latter step
takes place in one fixed limit law; it exchanges no depth and averaging limits.
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.Ideal

/-- Prefix lower bounds in a single finite law give the same bound for equality of whole paths. -/
theorem le_measure_eq_of_prefix_bounds {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] {g h : Ω → ℕ → ℤ × ℤ}
    (hg : Measurable g) (hh : Measurable h) {c : ℝ≥0∞}
    (hp : ∀ j, c ≤ Q {w | AgreeUpTo (g w) (h w) j}) :
    c ≤ Q {w | g w = h w} := by
  let F : ℕ → Set Ω := fun j => {w | AgreeUpTo (g w) (h w) j}
  have hF : Antitone F := by
    intro i j hij w hw k hk
    exact hw k (hk.trans hij)
  have hFm : ∀ j, MeasurableSet (F j) := fun j =>
    Transfer.measurableSet_agreeUpTo hg hh j
  have heq : {w | g w = h w} = ⋂ j, F j := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, F]
    constructor
    · intro hw j k _
      exact congrFun hw k
    · intro hw
      exact funext fun k => hw k k le_rfl
  rw [heq, hF.measure_iInter (fun j => (hFm j).nullMeasurableSet)
    ⟨0, measure_ne_top Q _⟩]
  exact le_iInf hp

/-- Closed-event lower bounds with a vanishing error persist under weak convergence. -/
theorem le_measure_closed_of_tendsto {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetrizableSpace X]
    {μ : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hμ : Tendsto μ atTop (𝓝 ν))
    {F : Set X} (hF : IsClosed F) {c : ℝ≥0∞} {ε : ℕ → ℝ≥0∞}
    (hε : Tendsto ε atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, c ≤ (μ n : Measure X) F + ε n) :
    c ≤ (ν : Measure X) F := by
  calc
    c = limsup (fun _n : ℕ => c) atTop := (limsup_const c).symm
    _ ≤ limsup (fun n => (μ n : Measure X) F + ε n) atTop := limsup_le_limsup hp
    _ = limsup (fun n => (μ n : Measure X) F) atTop :=
      ENNReal.limsup_add_of_right_tendsto_zero hε _
    _ ≤ (ν : Measure X) F := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF

/-- Prefix agreement is closed when both paths are retained as continuous coordinates. -/
theorem isClosed_agreeUpTo {X : Type*} [TopologicalSpace X]
    {g h : X → ℕ → ℤ × ℤ} (hg : Continuous g) (hh : Continuous h) (j : ℕ) :
    IsClosed {w | AgreeUpTo (g w) (h w) j} := by
  have heq : {w | AgreeUpTo (g w) (h w) j} =
      ⋂ i, ⋂ (_hi : i ≤ j), {w | g w i = h w i} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, AgreeUpTo]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp hg) ((continuous_apply i).comp hh)

end AhlbergHoffman.A2.PartB.Ideal
