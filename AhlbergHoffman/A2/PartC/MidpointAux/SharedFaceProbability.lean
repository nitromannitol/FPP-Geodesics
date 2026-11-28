/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Obligations.Wedge
public import AhlbergHoffman.A2.PartC.Barrier.Measurable
public import AhlbergHoffman.A2.PartC.Barrier.Probability

/-! # Probabilities of shifted inner wedges

The finite-walk test makes wedge membership measurable on its almost-sure domain.
The inner-cone statement for wedges supplies a finite radius in each configuration. Translation
invariance is used at each fixed index, before taking the probability limit.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC

theorem tendsto_shifted_wedge_compl (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (Rm Rp E : Config → ℕ → ℤ × ℤ)
    (hRm : ∀ n, Measurable fun ω => Rm ω n)
    (hRp : ∀ n, Measurable fun ω => Rp ω n)
    {K : Set Plane} (hKc : IsCompact K) (hKs : K ⊆ Metric.sphere (0 : Plane) 1)
    (hgood : ∀ᵐ ω ∂P, Rm ω ∈ rays ω 0 ∧ Rp ω ∈ rays ω 0 ∧ E ω ∈ rays ω 0 ∧
      EndsCCW (Rp ω) (E ω) (Rm ω) ∧
      (Disjoint (dir (E ω)) (dir (Rm ω) ∪ dir (Rp ω)) ∧
        ∀ e ∈ dir (E ω), ∀ a ∈ dir (Rm ω), ∀ b ∈ dir (Rp ω),
          ¬ ArgCCW ⟨a 0, a 1⟩ ⟨e 0, e 1⟩ ⟨b 0, b 1⟩) ∧
      ∀ k ∈ K, ∀ a ∈ dir (Rm ω), ∀ b ∈ dir (Rp ω),
        ArgCCW ⟨a 0, a 1⟩ ⟨k 0, k 1⟩ ⟨b 0, b 1⟩)
    (x z : ℕ → ℤ × ℤ)
    (hz : Tendsto (fun k => ‖toPlane (z k)‖) atTop atTop)
    (hzK : ∀ᶠ k in atTop, unitDir (z k) ∈ K) :
    Tendsto (fun k => P {ω | ¬ ∃
      (hω : IsMetricConfig (latticeShift (x k) ω))
      (hm : Rm (latticeShift (x k) ω) ∈ rays (latticeShift (x k) ω) 0)
      (hp : Rp (latticeShift (x k) ω) ∈ rays (latticeShift (x k) ω) 0)
      (he : E (latticeShift (x k) ω) ∈ rays (latticeShift (x k) ω) 0)
      (hx : Rm (latticeShift (x k) ω) = Rp (latticeShift (x k) ω) ∨
        EndsCCW (Rp (latticeShift (x k) ω)) (E (latticeShift (x k) ω))
          (Rm (latticeShift (x k) ω))),
      z k ∈ wedge (Rm (latticeShift (x k) ω)) (Rp (latticeShift (x k) ω))
        (E (latticeShift (x k) ω)) hω hm hp he hx}) atTop (𝓝 0) := by
  let A : ℕ → Set Config := fun k => (Barrier.wedgeByWalkEvent Rm Rp (z k))ᶜ
  have hAm (k : ℕ) : MeasurableSet (A k) :=
    (Barrier.measurableSet_wedgeByWalkEvent Rm Rp hRm hRp (z k)).compl
  have havoid : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k := by
    filter_upwards [ae_isMetricConfig P hP, hgood] with ω hω hg
    rcases hg with ⟨hm, hp, he, hx, hhull, hK⟩
    obtain ⟨R, hR⟩ := exists_mem_wedge_of_dir hω hm hp he hx hhull hKc hKs hK
    filter_upwards [hz.eventually (eventually_gt_atTop R), hzK] with k hk hkK
    apply not_not.mpr
    apply (Barrier.mem_wedgeByWalkEvent_iff hω hm hp he hx (z k)).mpr
    exact hR (z k) (by simpa only [sub_zero] using hk)
      (by simpa only [sub_zero] using hkK)
  have hlim := Barrier.tendsto_measure_zero_of_ae_eventually_not_mem P A hAm havoid
  have heq (k : ℕ) :
      P {ω | ¬ ∃ (hω : IsMetricConfig (latticeShift (x k) ω))
        (hm : Rm (latticeShift (x k) ω) ∈ rays (latticeShift (x k) ω) 0)
        (hp : Rp (latticeShift (x k) ω) ∈ rays (latticeShift (x k) ω) 0)
        (he : E (latticeShift (x k) ω) ∈ rays (latticeShift (x k) ω) 0)
        (hx : Rm (latticeShift (x k) ω) = Rp (latticeShift (x k) ω) ∨
          EndsCCW (Rp (latticeShift (x k) ω)) (E (latticeShift (x k) ω))
            (Rm (latticeShift (x k) ω))),
        z k ∈ wedge (Rm (latticeShift (x k) ω)) (Rp (latticeShift (x k) ω))
          (E (latticeShift (x k) ω)) hω hm hp he hx} = P (A k) := by
    have hshift := hP.ergodic.1 (x k)
    calc
      _ = P (latticeShift (x k) ⁻¹' A k) := by
        apply measure_congr
        filter_upwards [hshift.quasiMeasurePreserving.ae (ae_isMetricConfig P hP),
          hshift.quasiMeasurePreserving.ae hgood] with ω hω hg
        rcases hg with ⟨hm, hp, he, hx, -, -⟩
        have hiff := Barrier.mem_wedgeByWalkEvent_iff hω hm hp he hx (z k)
        apply propext
        constructor
        · intro hnot hmem
          exact hnot ⟨hω, hm, hp, he, Or.inr hx, hiff.mp hmem⟩
        · rintro hnot ⟨hω', hm', hp', he', hx', hmem⟩
          exact hnot (hiff.mpr hmem)
      _ = P (A k) := hshift.measure_preimage (hAm k).nullMeasurableSet
  simpa only [heq] using hlim

/-- A midpoint event is covered by its intersection with two bracket events and
the two complements. All measures may be outer measures on the written events. -/
theorem tendsto_midpoint_of_bracket_and_complements
    (P : Measure Config) (H B1 B2 : ℕ → Set Config)
    (hbracket : Tendsto (fun k => P (H k ∩ B1 k ∩ B2 k)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => P (B1 k)ᶜ) atTop (𝓝 0))
    (h2 : Tendsto (fun k => P (B2 k)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun k => P (H k)) atTop (𝓝 0) := by
  have hbound (k : ℕ) :
      P (H k) ≤ P (H k ∩ B1 k ∩ B2 k) + P (B1 k)ᶜ + P (B2 k)ᶜ := by
    calc
      _ ≤ P ((H k ∩ B1 k ∩ B2 k) ∪ (B1 k)ᶜ ∪ (B2 k)ᶜ) := by
        apply measure_mono
        intro ω hω
        by_cases hω1 : ω ∈ B1 k
        · by_cases hω2 : ω ∈ B2 k
          · exact Or.inl (Or.inl ⟨⟨hω, hω1⟩, hω2⟩)
          · exact Or.inr hω2
        · exact Or.inl (Or.inr hω1)
      _ ≤ _ := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
  have hsum : Tendsto
      (fun k => P (H k ∩ B1 k ∩ B2 k) + P (B1 k)ᶜ + P (B2 k)ᶜ) atTop (𝓝 0) := by
    simpa only [add_zero] using (hbracket.add h1).add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hbound

end AhlbergHoffman.A2.PartC
