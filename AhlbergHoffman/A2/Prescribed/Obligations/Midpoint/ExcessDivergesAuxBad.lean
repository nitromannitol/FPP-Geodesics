/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.Avoidance
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.FiniteSweep
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.TranslatedHeavy
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessGeometry
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessDivergesAuxGeometry
public import AhlbergHoffman.A2.Prescribed.Obligations.Midpoint.ExcessDivergesAuxMeasure

/-!
# The input event of a bounded additive excess is null

Core of `excess_diverges` (Part III, Section 4.4, `eq:excess-diverges`). Fix a prescribed direction
`u`, a site `w` and a level `M`.

* `ExcessBad u w M`: the configurations for which, at every scale `j`, some pair `x, z` at distance
  `≥ j` from `w`, with the direction of `z - w` within `1 / (j + 1)` of `u`, has additive excess at
  most `M`;
* `excessAux_not_bad_of_sweep`: the pathwise contradiction. A metric input `ω` in the translated heavy
  event, a metric output `ω'` of the sweep of the box that avoids the box exactly, cannot be in
  `ExcessBad u w M` once `M ≤ γ n δ` (geometry of the sweep, `visits_box_of_sweep_excess_le`);
* `excessAux_measure_bad`: `P (ExcessBad u w M) = 0`. For every large `n` the sweep kernel gives
  `P (ExcessBad ∩ heavy_n) = 0`, by absolute continuity of its output and exact avoidance; then
  `P (ExcessBad) ≤ 1 - P (heavy_n) → 0`.
-/

public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- The input event of a bounded additive excess: arbitrarily far pairs `x, z` (from `w`) with the
direction of `z - w` arbitrarily close to `u` and `D_w(x, z) ≤ M`. -/
@[expose] def ExcessBad (u : Plane) (w : ℤ × ℤ) (M : ℝ) : Set Config :=
  {ω | ∀ j : ℕ, ∃ x z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane (x - w)‖ ∧ (j : ℝ) ≤ ‖toPlane (z - w)‖ ∧
    ‖unitDir (z - w) - u‖ < 1 / ((j : ℝ) + 1) ∧
      (passageTime ω x w : ℝ) + passageTime ω w z - passageTime ω x z ≤ M}

/-- **The pathwise contradiction.** -/
theorem excessAux_not_bad_of_sweep (u : Plane) (w : ℤ × ℤ) (M t δ γ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (hn : M ≤ γ * n * δ) (ω ω' : Config) (hω : IsMetricConfig ω) (hω' : IsMetricConfig ω')
    (hheavy : ω ∈ excessHeavyEvent w t γ n)
    (hsw : (∀ f : Edge, f ∉ excessEdges (excessBox (w - ((n : ℤ), 0)) n) → ω' f = ω f) ∧
      (∀ f ∈ excessEdges (excessBox (w - ((n : ℤ), 0)) n), ω' f ≤ ω f) ∧
      ∀ f ∈ excessEdges (excessBox (w - ((n : ℤ), 0)) n), t < (ω f : ℝ) → (ω' f : ℝ) < t - δ)
    (havoid : ∃ j : ℕ, ∀ x z : ℤ × ℤ, (j : ℝ) ≤ ‖toPlane x‖ → (j : ℝ) ≤ ‖toPlane z‖ →
      ‖unitDir z - u‖ < 1 / ((j : ℝ) + 1) → ∀ p : grid.Walk x z, IsGeodesic ω' p →
        ∀ v ∈ excessBox (w - ((n : ℤ), 0)) n, v ∉ p.support) :
    ω ∉ ExcessBad u w M := by
  intro hbad
  obtain ⟨j₀, hj₀⟩ := havoid
  obtain ⟨J, hJ⟩ := excessAux_exists_scale w n j₀ u
  obtain ⟨x, z, hx, hz, hdir, hexc⟩ := hbad J
  obtain ⟨hzS, hx₀, hz₀, hdir₀⟩ := hJ x z hx hz hdir
  obtain ⟨p, hp, -⟩ := hω'.2.2 x z
  obtain ⟨v, hv, hvp⟩ := visits_box_of_sweep_excess_le ω ω' hω t δ γ M hδ w n hn
    (w - ((n : ℤ), 0)) rfl (excessBox (w - ((n : ℤ), 0)) n) (fun v => mem_excessBox)
    (excessEdges (excessBox (w - ((n : ℤ), 0)) n)) (fun f => mem_excessEdges) hheavy hsw.1
    hsw.2.1 hsw.2.2 x z hzS hexc p hp
  exact hj₀ x z hx₀ hz₀ hdir₀ p hp v hv hvp

/-- **The input event of a bounded additive excess is null.** -/
theorem excessAux_measure_bad (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (u : Plane) (hu : ‖u‖ = 1) (w : ℤ × ℤ) (M : ℝ) :
    P (ExcessBad u w M) = 0 := by
  obtain ⟨t, δ, γ, ht, hδ, hγ, hlow, hheavy⟩ := tendsto_measure_translated_heavy P hP w
  have hheavy' : Tendsto (fun n : ℕ => P (excessHeavyEvent w t γ n)) atTop (𝓝 1) := hheavy
  have hgood := (ae_isMetricConfig P hP).and (ae_exact_avoidance P hP μ hμ u hu)
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hbound : ∀ n : ℕ, M ≤ γ * n * δ →
      P (ExcessBad u w M) ≤ 1 - P (excessHeavyEvent w t γ n) := by
    intro n hn
    obtain ⟨κ, hκ, hsweep, hdom⟩ :=
      exists_finite_sweep P t δ hδ hlow (excessEdges (excessBox (w - ((n : ℤ), 0)) n))
    have hae := excessAux_ae_kernel_notMem hdom hNm hN0
    have hnull : P (ExcessBad u w M ∩ excessHeavyEvent w t γ n) = 0 := by
      refine measure_mono_null (t := {ω | ¬ (IsMetricConfig ω ∧ ∀ᵐ ω' ∂(κ ω), ω' ∉ N)}) ?_
        (ae_iff.1 ((ae_isMetricConfig P hP).and hae))
      rintro ω ⟨hbad, hheavyω⟩ hcon
      have := hκ
      obtain ⟨ω', hω'N, hsw⟩ := (hcon.2.and (hsweep ω)).exists
      have hG : IsMetricConfig ω' ∧ _ := not_not.1 fun h => hω'N (hsub h)
      exact excessAux_not_bad_of_sweep u w M t δ γ hδ n hn ω ω' hcon.1 hG.1 hheavyω hsw
        (hG.2 (excessBox (w - ((n : ℤ), 0)) n)) hbad
    calc P (ExcessBad u w M)
        ≤ P ((ExcessBad u w M ∩ excessHeavyEvent w t γ n) ∪ (excessHeavyEvent w t γ n)ᶜ) :=
          measure_mono fun ω hω => by
            by_cases hE : ω ∈ excessHeavyEvent w t γ n
            · exact Or.inl ⟨hω, hE⟩
            · exact Or.inr hE
      _ ≤ P (ExcessBad u w M ∩ excessHeavyEvent w t γ n) + P (excessHeavyEvent w t γ n)ᶜ :=
          measure_union_le _ _
      _ = P (excessHeavyEvent w t γ n)ᶜ := by rw [hnull, zero_add]
      _ = 1 - P (excessHeavyEvent w t γ n) :=
          prob_compl_eq_one_sub (measurableSet_excessHeavyEvent w t γ n)
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ≥0∞) - P (excessHeavyEvent w t γ n)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hheavy' (Or.inl ENNReal.one_ne_top)
    simpa using this
  have hev : ∀ᶠ n : ℕ in atTop, M ≤ γ * n * δ := by
    have h1 : Tendsto (fun n : ℕ => (γ * δ) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hγ hδ)
    filter_upwards [h1.eventually_ge_atTop M] with n hn
    calc M ≤ γ * δ * n := hn
      _ = γ * n * δ := by ring
  exact le_antisymm (ge_of_tendsto hlim (hev.mono fun n hn => hbound n hn)) bot_le

end AhlbergHoffman.A2.Prescribed
