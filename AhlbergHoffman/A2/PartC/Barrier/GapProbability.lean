/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.GapShift
public import AhlbergHoffman.A2.PartC.Barrier.InvariantEvents
public import AhlbergHoffman.A2.Core.Gaps

/-! # Nonemptiness at a root from full-group ergodicity

The root dichotomy (the rays in a gap are absent at every root or infinitely many at every root)
and a measurable ray selected on the nonempty event are explicit inputs. They come from the
dichotomy for gaps and the rooted gap approximation, and are not imported here.
-/

@[expose] public section

open Set MeasureTheory Filter

namespace AhlbergHoffman.A2.PartC.Barrier

theorem ae_rooted_gap_nonempty (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (H : Config → ℕ → ℤ × ℤ) (hH : ∀ i, Measurable fun ω => H ω i)
    (hselect : ∀ᵐ ω ∂P, (∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0)) →
      H ω ∈ rays ω 0 ∧ EndsCCW (Ga ω 0) (H ω) (Gb ω 0))
    (hroots : ∀ᵐ ω ∂P,
      (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hnotempty : ¬ GapEmpty P a b) :
    ∀ᵐ ω ∂P, ∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0) := by
  let A := gapInteriorEvent (fun ω => Ga ω 0) (fun ω => Gb ω 0) H
  have hAm : MeasurableSet A := measurableSet_gapInteriorEvent _ _ H
    (fun i => (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hGa.1.1))
    (fun i => (measurable_pi_apply i).comp ((measurable_pi_apply (0 : ℤ × ℤ)).comp hGb.1.1)) hH
  have hregular : ∀ᵐ ω ∂P, IsMetricConfig ω ∧
      (∀ x : ℤ × ℤ, Ga ω x ∈ rays ω x) ∧ ∀ x : ℤ × ℤ, Gb ω x ∈ rays ω x := by
    filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1] with ω hω ha hb
    exact ⟨hω, ha, hb⟩
  have hAeq : ∀ᵐ ω ∂P, ω ∈ A ↔ ∃ g ∈ rays ω 0, EndsCCW (Ga ω 0) g (Gb ω 0) := by
    filter_upwards [hregular, hselect] with ω hω hs
    rw [mem_gapInteriorEvent_iff hω.1 (hω.2.1 0) (hω.2.2 0)]
    exact ⟨fun h => ⟨H ω, h.1, h.2⟩, hs⟩
  have hinv (z : ℤ × ℤ) : latticeShift z ⁻¹' A =ᵐ[P] A := by
    have hmp := (hP.ergodic.1 z).quasiMeasurePreserving
    filter_upwards [hAeq, hmp.ae hAeq, hregular, hmp.ae hregular, hroots,
      hGa.1.2.2.1, hGb.1.2.2.1] with ω hA hAz hω hωz hroot hcovA hcovB
    apply propext
    change latticeShift z ω ∈ A ↔ ω ∈ A
    rw [hAz, hA, exists_ray_endsCCW_iff_treeSBtw hωz.1 (hωz.2.1 0) (hωz.2.2 0),
      exists_ray_treeSBtw_latticeShift_iff z
        (by simpa only [zero_add] using hcovA 0 z)
        (by simpa only [zero_add] using hcovB 0 z),
      ← exists_ray_endsCCW_iff_treeSBtw hω.1 (hω.2.1 z) (hω.2.2 z)]
    rcases hroot with hempty | hinfinite
    · constructor
      · rintro ⟨g, hg, ho⟩
        exact False.elim (hempty z g hg ho)
      · rintro ⟨g, hg, ho⟩
        exact False.elim (hempty 0 g hg ho)
    · obtain ⟨g0, hg0, ho0⟩ := (hinfinite 0).nonempty
      obtain ⟨gz, hgz, hoz⟩ := (hinfinite z).nonempty
      exact iff_of_true ⟨gz, hgz, hoz⟩ ⟨g0, hg0, ho0⟩
  have hpos : P A ≠ 0 := by
    intro hzero
    have hnot := measure_eq_zero_iff_ae_notMem.mp hzero
    apply hnotempty
    refine ⟨Ga, Gb, hGa, hGb, ?_⟩
    filter_upwards [hnot, hAeq, hroots] with ω hω hiff hroot
    rcases hroot with hempty | hinfinite
    · exact hempty
    · obtain ⟨g, hg, ho⟩ := (hinfinite 0).nonempty
      exact False.elim (hω (hiff.mpr ⟨g, hg, ho⟩))
  filter_upwards [ae_mem_of_ae_latticeShift_of_measure_ne_zero P hP.ergodic hAm hinv hpos,
    hAeq] with ω hω hiff
  exact hiff.mp hω

end AhlbergHoffman.A2.PartC.Barrier
