/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Limit

/-!
# Sublinear disjoint-ray packing from the absence of stationary lines

The only stationary-line input is the explicit hypothesis `hC17`. Finite
simple geodesic paths, selected from a countable type, replace measurable
selection of infinite rays. Their spatial averages preserve the weight law.
Every weak limit is balanced and carries disjoint two-sided geodesics, so
`hC17` forces its occupation to vanish. The finite occupation estimate then
gives the asserted limit of the packing expectations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem tendsto_integral_rayPacking_div (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    (hC17 : ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (τ : ℤ × ℤ → Ω → Ω) (π : Ω → Config),
      R418.IsStationaryExtension P Q τ π → ∀ (occ : Ω → Set (ℤ × ℤ)) (s : Ω → ℤ × ℤ → ℤ × ℤ),
      (∀ x, MeasurableSet {w | x ∈ occ w}) → (∀ x, Measurable fun w => s w x) →
      (∀ᵐ w ∂Q, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧ s (τ z w) x = s w (x + z)) →
      (∀ᵐ w ∂Q, ∀ x ∈ occ w, x + s w x ∈ occ w ∧ (∃! y, y ∈ occ w ∧ y + s w y = x) ∧
        ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ ℓ 0 = x ∧
          ∀ i, ℓ i ∈ occ w ∧ ℓ (i + 1) = ℓ i + s w (ℓ i)) →
      ∀ᵐ w ∂Q, occ w = ∅) :
    Tendsto (fun n : ℕ => (∫ ω, (rayPacking ω n : ℝ) ∂P) / n) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ν, φ, hφ, hν⟩ := WeakLimit.exists_subseq_tendsto_of_isTightMeasureSet
    (fun k => Packing.packingLaw P (ns k))
    (Packing.tight_of_fixed_marginal _ (fun k => Packing.packingLaw_fst hP.ergodic.1 (ns k)))
  have ht : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hE := Packing.limit_stationary hP.ergodic.1 ht hν
  have hc := Packing.limit_ae_constraints ht hν
  have he : ∀ᵐ ξ ∂(ν : Measure Packing.State), Packing.occupied ξ.2 = ∅ := by
    apply hC17 Packing.State (ν : Measure Packing.State) Packing.translate Prod.fst hE
      (fun ξ => Packing.occupied ξ.2) (fun ξ => Packing.displacement ξ.2)
    · intro x
      exact (Packing.isClopen_occupied x).isClosed.measurableSet
    · exact Packing.measurable_displacement
    · exact ae_of_all _ fun ξ z x =>
        ⟨Packing.occupied_translate z x ξ, Packing.displacement_translate z x ξ⟩
    · filter_upwards [hc] with ξ hξ
      exact Packing.lines_of_constraints ξ hξ.1 hξ.2.1 hξ.2.2.1 hξ.2.2.2
  have ho := Packing.tendsto_occupation_of_limit_empty hν he
  refine ⟨φ, ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun k =>
    div_nonneg (integral_nonneg fun ω => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((ht.eventually (eventually_ge_atTop 1)).mono fun k hk =>
      Packing.packingLaw_occupation_bound P _ hk)
  simpa only [mul_zero] using ho.const_mul (25 : ℝ)

end AhlbergHoffman.A2.PartC
