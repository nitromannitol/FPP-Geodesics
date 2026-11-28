/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartC.BranchAuxPacking
public import AhlbergHoffman.A2.PartC.MarkAux
public import AhlbergHoffman.Statements.IsBigeodesic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import AhlbergHoffman.A2.PartC.LinesAux.Calibration.Exclusion

/-!
# Calibration along a deterministic axis

For each of two fixed canonical families, successor recentering and the supplied zero-average
implication exclude every line velocity calibrated by that family's slope. The positive and
negative multiples of the deterministic axis are calibrated by the respective slopes. All
assertions for the two families are combined on one almost sure event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem ae_occ_eq_empty_of_axis {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {Q : Measure Ω}
    [IsProbabilityMeasure Q] {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π) {occ : Ω → Set (ℤ × ℤ)} {s : Ω → ℤ × ℤ → ℤ × ℤ}
    (hocc : ∀ x, MeasurableSet {w | x ∈ occ w}) (hs : ∀ x, Measurable fun w => s w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧ s (τ z w) x = s w (x + z))
    (hline : ∀ᵐ w ∂Q, ∀ x ∈ occ w, x + s w x ∈ occ w ∧ (∃! y, y ∈ occ w ∧ y + s w y = x) ∧
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧ ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {u : Plane} (hu : u ≠ 0)
    (haxis : ∀ᵐ w ∂Q, ∀ x ∈ occ w, ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (arrowPath (s w) x n)) atTop (𝓝 (c • u)))
    {Gp Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {rp rm : Plane →L[ℝ] ℝ}
    (hGp : IsCanonicalFamily P Gp rp) (hGm : IsCanonicalFamily P Gm rm)
    (hrp : rp u = μ.1 u) (hrm : rm (-u) = μ.1 (-u))
    (hfinp : ∀ᵐ ω ∂P, ∀ y, (ancestors (Gp ω) y).Finite)
    (hfinm : ∀ᵐ ω ∂P, ∀ y, (ancestors (Gm ω) y).Finite)
    (hA06 : ∀ ω : Config, IsMetricConfig ω → ∀ (H : ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ x, H x ∈ rays ω x) → (∀ x y, Coalesce (H x) (H y)) → IsBusemann ω (H 0) B →
        ∀ x y, IsTightSuccessor ω B x y ↔ y = H x 1)
    (hA07 : ∀ (Q' : Measure Ω) [IsProbabilityMeasure Q'] (S : Ω → Ω), MeasurePreserving S Q' Q' →
      ∀ d : Ω → ℝ, Measurable d → (∀ a, 0 ≤ d a) →
        (∀ᵐ a ∂Q', Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, d (S^[j] a)) atTop
          (𝓝 0)) → ∀ᵐ a ∂Q', d a = 0) :
    ∀ᵐ w ∂Q, occ w = ∅ := by
  have hp := Calibration.ae_no_calibrated_velocity P hP hE hocc hs hcov hline μ hμ
    hGp hfinp hA06 hA07
  have hm := Calibration.ae_no_calibrated_velocity P hP hE hocc hs hcov hline μ hμ
    hGm hfinm hA06 hA07
  have hroot : ∀ᵐ w ∂Q, 0 ∉ occ w := by
    filter_upwards [hp, hm, haxis] with w hpw hmw hw hw0
    obtain ⟨c, hc, hV⟩ := hw 0 hw0
    have hVne : c • u ≠ 0 := smul_ne_zero hc hu
    rcases lt_trichotomy c 0 with hcneg | rfl | hcpos
    · apply hmw hw0 (c • u) _ hV
      have he : c • u = (-c) • (-u) := by simp only [smul_neg, neg_smul, neg_neg]
      rw [he]
      simpa only [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (neg_pos.2 hcneg)] using congrArg (fun t => (-c) * t) hrm.symm
    · exact hVne (zero_smul ℝ u)
    · apply hpw hw0 (c • u) _ hV
      simpa only [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos hcpos] using congrArg (fun t => c * t) hrp.symm
  filter_upwards [hE.ae_forall_act hroot, hcov] with w hw hc
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  apply hw x
  exact (hc x 0).1.2 (by simpa only [zero_add] using hx)

end AhlbergHoffman.A2.PartC
