/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.ExteriorVertexMerge
import Mathlib.Tactic

/-! # Corrected costs along roads are dominated by access envelopes

The access envelope `U_c` dominates the corrected cost of every near label between two parameters
of its window (`abs_correctedCost_le_env`) and the gauge difference of two near labels at a common
point of their windows (`abs_switch_le_env`). Corrected costs are additive, so along a road whose
clocks cover `[T₀, T₀ + N + 1]` the corrected cost between any two parameters is at most the sum of
the envelopes of the `N + 1` unit windows, each at a cell whose center level is within `1/2` of the
middle of its unit interval (`abs_correctedCost_chain_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3

open Integrator Recipes Recipes.Access Closure.Proofs.PilotCorridors2

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The envelope dominates the corrected cost of a near label on its window.** -/
theorem ofReal_correctedCost_le_env (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels D.labelRadius c) (hmult : 1 ≤ D.mult) (ω : I.Ω)
    {u t : ℝ} (hu : RealizedAccess.InWindow I o D.window ℓ c ω u)
    (ht : RealizedAccess.InWindow I o D.window ℓ c ω t) :
    ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| ≤
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω := by
  unfold RealizedAccess.accessEnvelope
  calc ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t|
      ≤ ⨆ (u : ℝ) (t : ℝ) (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
          RealizedAccess.InWindow I o D.window ℓ c ω t),
          ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| :=
        le_iSup_of_le u (le_iSup_of_le t (le_iSup_of_le ⟨hu, ht⟩ le_rfl))
    _ ≤ ∑ ℓ ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (t : ℝ)
          (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
            RealizedAccess.InWindow I o D.window ℓ c ω t),
          ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| :=
        Finset.single_le_sum (f := fun ℓ => ⨆ (u : ℝ) (t : ℝ)
          (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
            RealizedAccess.InWindow I o D.window ℓ c ω t),
          ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t|)
          (fun _ _ => zero_le) hℓ
    _ ≤ _ := le_self_add
    _ ≤ _ := le_mul_of_one_le_left zero_le (by exact_mod_cast hmult)

/-- **The envelope dominates the gauge difference of two near labels at a common point.** -/
theorem ofReal_switch_le_env (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    {ℓ ℓ' : RoadLabel} (hℓ : ℓ ∈ nearLabels D.labelRadius c)
    (hℓ' : ℓ' ∈ nearLabels D.labelRadius c) (hmult : 1 ≤ D.mult) (ω : I.Ω)
    {u v : ℝ} (hu : RealizedAccess.InWindow I o D.window ℓ c ω u)
    (hv : RealizedAccess.InWindow I o D.window ℓ' c ω v)
    (hpt : walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v) :
    ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v| ≤
      RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω := by
  unfold RealizedAccess.accessEnvelope
  calc ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v|
      ≤ ⨆ (u : ℝ) (v : ℝ) (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
          RealizedAccess.InWindow I o D.window ℓ' c ω v ∧
          walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v| :=
        le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le ⟨hu, hv, hpt⟩ le_rfl))
    _ ≤ ∑ ℓ' ∈ nearLabels D.labelRadius c, ⨆ (u : ℝ) (v : ℝ)
          (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
            RealizedAccess.InWindow I o D.window ℓ' c ω v ∧
            walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v| :=
        Finset.single_le_sum (f := fun ℓ' => ⨆ (u : ℝ) (v : ℝ)
          (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
            RealizedAccess.InWindow I o D.window ℓ' c ω v ∧
            walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v|)
          (fun _ _ => zero_le) hℓ'
    _ ≤ ∑ ℓ ∈ nearLabels D.labelRadius c, ∑ ℓ' ∈ nearLabels D.labelRadius c,
          ⨆ (u : ℝ) (v : ℝ)
          (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
            RealizedAccess.InWindow I o D.window ℓ' c ω v ∧
            walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v| :=
        Finset.single_le_sum (f := fun ℓ => ∑ ℓ' ∈ nearLabels D.labelRadius c,
          ⨆ (u : ℝ) (v : ℝ)
          (_ : RealizedAccess.InWindow I o D.window ℓ c ω u ∧
            RealizedAccess.InWindow I o D.window ℓ' c ω v ∧
            walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v),
          ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
            RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v|)
          (fun _ _ => zero_le) hℓ
    _ ≤ _ := le_add_self
    _ ≤ _ := le_mul_of_one_le_left zero_le (by exact_mod_cast hmult)

theorem abs_correctedCost_le_env (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels D.labelRadius c) (hmult : 1 ≤ D.mult) (ω : I.Ω)
    (hfin : RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω ≠ ⊤)
    {u t : ℝ} (hu : RealizedAccess.InWindow I o D.window ℓ c ω u)
    (ht : RealizedAccess.InWindow I o D.window ℓ c ω t) :
    |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (ofReal_correctedCost_le_env hPF hp hMoment hμ D I o c hℓ hmult ω hu ht)

theorem abs_switch_le_env (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ)
    {ℓ ℓ' : RoadLabel} (hℓ : ℓ ∈ nearLabels D.labelRadius c)
    (hℓ' : ℓ' ∈ nearLabels D.labelRadius c) (hmult : 1 ≤ D.mult) (ω : I.Ω)
    (hfin : RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω ≠ ⊤)
    {u v : ℝ} (hu : RealizedAccess.InWindow I o D.window ℓ c ω u)
    (hv : RealizedAccess.InWindow I o D.window ℓ' c ω v)
    (hpt : walkPoint (RealizedAccess.road I o ℓ ω) u = walkPoint (RealizedAccess.road I o ℓ' ω) v) :
    |RealizedAccess.gauge hPF hp hMoment hμ I o ℓ ω u -
        RealizedAccess.gauge hPF hp hMoment hμ I o ℓ' ω v| ≤
      (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (ofReal_switch_le_env hPF hp hMoment hμ D I o c hℓ hℓ' hmult ω hu hv hpt)

/-- Corrected costs are additive along a road. -/
theorem correctedCost_add (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (ω : I.Ω) (u s t : ℝ) :
    RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t =
      RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u s +
        RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω s t := by
  unfold RealizedAccess.correctedCost
  rw [← P2.rawOccurrenceCost_add _ _ _ u s t]
  ring

/-- **The unit-window chain**: along a road, between two parameters whose clocks lie in
`[T₀, T₀ + N + 1]`, the corrected cost is at most the sum of the envelopes of the `N + 1` unit
windows. -/
theorem abs_correctedCost_chain_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel)
    (hmult : 1 ≤ D.mult) (hW : 2 ≤ D.window) (ω : I.Ω) (cellAt : ℝ → ℤ × ℤ)
    (hcell : ∀ T, ℓ ∈ nearLabels D.labelRadius (cellAt T) ∧
      |T - RealizedAccess.centerLevel I o ℓ (cellAt T) ω| ≤ 1 / 2)
    (hfin : ∀ c, RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω ≠ ⊤) (T₀ : ℝ) :
    ∀ (N : ℕ) (u t : ℝ),
      (RealizedAccess.road I o ℓ ω).1.2 u ∈ Icc T₀ (T₀ + N + 1) →
      (RealizedAccess.road I o ℓ ω).1.2 t ∈ Icc T₀ (T₀ + N + 1) →
      |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| ≤
        ∑ i ∈ Finset.range (N + 1), (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
          (cellAt (T₀ + i + 1 / 2)) ω).toReal := by
  have hW' : (2 : ℝ) ≤ (D.window : ℝ) := by exact_mod_cast hW
  -- one unit window
  have hone : ∀ (T : ℝ) (u t : ℝ), (RealizedAccess.road I o ℓ ω).1.2 u ∈ Icc T (T + 1) →
      (RealizedAccess.road I o ℓ ω).1.2 t ∈ Icc T (T + 1) →
      |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| ≤
        (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellAt (T + 1 / 2)) ω).toReal := by
    intro T u t hu ht
    obtain ⟨hn, hc⟩ := hcell (T + 1 / 2)
    rw [abs_le] at hc
    refine abs_correctedCost_le_env hPF hp hMoment hμ D I o _ hn hmult ω (hfin _) ?_ ?_
    · exact ⟨by linarith [hu.1, hu.2, hc.1, hc.2], by linarith [hu.1, hu.2, hc.1, hc.2]⟩
    · exact ⟨by linarith [ht.1, ht.2, hc.1, hc.2], by linarith [ht.1, ht.2, hc.1, hc.2]⟩
  have hnn : ∀ c, 0 ≤ (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c ω).toReal :=
    fun c => ENNReal.toReal_nonneg
  intro N
  induction N with
  | zero =>
    intro u t hu ht
    simp only [Nat.cast_zero, add_zero, zero_add, Finset.sum_range_one] at hu ht ⊢
    exact hone T₀ u t hu ht
  | succ N ih =>
    intro u t hu ht
    rw [Finset.sum_range_succ]
    set R := RealizedAccess.road I o ℓ ω with hR
    set s := cutParameter R (T₀ + N + 1) with hs
    have hcs : R.1.2 s = T₀ + N + 1 := P1.clock_cutParameter R _
    have hlast := hone (T₀ + (N + 1 : ℕ))
    push_cast at hu ht hlast ⊢
    have hlast' : ∀ (u t : ℝ), R.1.2 u ∈ Icc (T₀ + N + 1) (T₀ + N + 1 + 1) →
        R.1.2 t ∈ Icc (T₀ + N + 1) (T₀ + N + 1 + 1) →
        |RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u t| ≤
          (RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o (cellAt (T₀ + (N + 1) + 1 / 2))
            ω).toReal := by
      intro u t hu' ht'
      have := hlast u t (by rw [show T₀ + ((N : ℝ) + 1) + 1 = T₀ + N + 1 + 1 by ring,
          show T₀ + ((N : ℝ) + 1) = T₀ + N + 1 by ring]; exact hu')
        (by rw [show T₀ + ((N : ℝ) + 1) + 1 = T₀ + N + 1 + 1 by ring,
          show T₀ + ((N : ℝ) + 1) = T₀ + N + 1 by ring]; exact ht')
      exact this
    have hsum0 := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (N + 1)) =>
      hnn (cellAt (T₀ + i + 1 / 2)))
    have hlastnn := hnn (cellAt (T₀ + (N + 1) + 1 / 2))
    rcases le_total (R.1.2 u) (T₀ + N + 1) with hu1 | hu1 <;>
      rcases le_total (R.1.2 t) (T₀ + N + 1) with ht1 | ht1
    · have := ih u t ⟨hu.1, hu1⟩ ⟨ht.1, ht1⟩
      linarith
    · rw [correctedCost_add hPF hp hMoment hμ I o ℓ ω u s t]
      have h1 := ih u s ⟨hu.1, hu1⟩ ⟨by rw [hcs]; linarith, by rw [hcs]⟩
      have h2 := hlast' s t ⟨by rw [hcs], by rw [hcs]; linarith⟩ ⟨ht1, by linarith [ht.2]⟩
      linarith [abs_add_le (RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u s)
        (RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω s t)]
    · rw [correctedCost_add hPF hp hMoment hμ I o ℓ ω u s t]
      have h1 := hlast' u s ⟨hu1, by linarith [hu.2]⟩ ⟨by rw [hcs], by rw [hcs]; linarith⟩
      have h2 := ih s t ⟨by rw [hcs]; linarith, by rw [hcs]⟩ ⟨ht.1, ht1⟩
      linarith [abs_add_le (RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω u s)
        (RealizedAccess.correctedCost hPF hp hMoment hμ I o ℓ ω s t)]
    · have := hlast' u t ⟨hu1, by linarith [hu.2]⟩ ⟨ht1, by linarith [ht.2]⟩
      linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3
