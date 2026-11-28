/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.TransportAux

/-!
# Endpoint slopes, reference construction: lower ancestors along a ray

Finite confinement of ancestors below a fixed normal level would make one ancestor least for every
sufficiently late vertex of a ray. Least-ancestor receiver finiteness rules this out.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- Almost surely, no ray has all of its ancestors below a fixed normal level confined to a finite
set, when its root lies below that level. -/
theorem ae_not_finite_lower_ancestors_along_ray
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (n : Z2) (hn : n ≠ 0) :
    ∀ᵐ w ∂Q, ¬ ∃ (N : ℤ) (K : Finset Z2) (x : Z2), normalCoord n x ≤ N ∧
      ∀ k : ℕ, ∀ z ∈ ancestors (arrowPath (d w)) (arrowPath (d w) x k),
        normalCoord n z ≤ N → z ∈ K := by
  have hleast := ae_finite_least_ancestor_receivers hE hd hcov n hn
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  filter_upwards [hleast, hgeo, hmetric] with w hwleast hwgeo hwmetric
  rintro ⟨N, K, x, hxN, hconf⟩
  let f : Z2 → ℕ → Z2 := arrowPath (d w)
  let S : Set Z2 := {z | ∃ k, z ∈ ancestors f (f x k) ∧ normalCoord n z ≤ N}
  have hSK : S ⊆ (K : Set Z2) := by
    intro z hz
    rcases hz with ⟨k, hzanc, hzn⟩
    exact hconf k z hzanc hzn
  have hSfinite : S.Finite := K.finite_toSet.subset hSK
  have hSnonempty : S.Nonempty := by
    refine ⟨x, ⟨0, ?_, hxN⟩⟩
    change ∃ j, f x j = f x 0
    exact ⟨0, rfl⟩
  let orderValue : Z2 → ℤ ×ₗ ℤ := fun z =>
    toLex (normalCoord n z, transverseCoord n z)
  obtain ⟨z, hzS, hzmin⟩ := Set.exists_min_image S orderValue hSfinite hSnonempty
  rcases hzS with ⟨k₀, hzanc, hzn⟩
  change ∃ m, f z m = f x k₀ at hzanc
  obtain ⟨m, hmeet⟩ := hzanc
  have hzfuture : ∀ j, z ∈ ancestors f (f x (k₀ + j)) := by
    intro j
    change ∃ q, f z q = f x (k₀ + j)
    refine ⟨m + j, ?_⟩
    calc
      f z (m + j) = f (f z m) j := (arrowPath_add (d w) z m j).symm
      _ = f (f x k₀) j := by rw [hmeet]
      _ = f x (k₀ + j) := arrowPath_add (d w) x k₀ j
  have hleastFuture : ∀ j, ∀ a ∈ ancestors f (f x (k₀ + j)),
      orderValue z ≤ orderValue a := by
    intro j a ha
    by_cases hN : normalCoord n a ≤ N
    · exact hzmin a ⟨k₀ + j, ha, hN⟩
    · have hlt : normalCoord n z < normalCoord n a := by omega
      change toLex (normalCoord n z, transverseCoord n z) ≤
        toLex (normalCoord n a, transverseCoord n a)
      rw [Prod.Lex.toLex_le_toLex]
      exact Or.inl hlt
  let T : Set Z2 := {y | z ∈ ancestors f y ∧
    ∀ a ∈ ancestors f y, orderValue z ≤ orderValue a}
  have hTfinite : T.Finite := by
    simpa [T, orderValue] using hwleast z
  have hTimage : Set.range (fun j : ℕ => f x (k₀ + j)) ⊆ T := by
    rintro y ⟨j, rfl⟩
    change z ∈ ancestors f (f x (k₀ + j)) ∧
      ∀ a ∈ ancestors f (f x (k₀ + j)), orderValue z ≤ orderValue a
    exact ⟨hzfuture j, hleastFuture j⟩
  have hpathInjective : Function.Injective (f x) := by
    obtain ⟨-, hray⟩ := hwgeo x
    exact (Glue.isRay_planar hwmetric.1 hray).injective
  have htailInjective : Function.Injective fun j : ℕ => f x (k₀ + j) := by
    intro i j hij
    have hidx := hpathInjective hij
    omega
  have hTInfinite : T.Infinite :=
    (Set.infinite_range_of_injective htailInjective).mono hTimage
  exact hTInfinite hTfinite

end AhlbergHoffman.A2.PartA
