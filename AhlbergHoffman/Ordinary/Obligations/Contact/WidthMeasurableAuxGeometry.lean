/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Terminal
public import Mathlib.Order.Filter.CountablyGenerated
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Helpers: widths are measurable

For compact `K`, the filter `toContact K` of terminals `z → K` is countably generated (the cofinite filter on the
countable lattice and the pull-back of the neighbourhood filter of `K`, which has the thickenings of radius
`1 / (n + 1)` as a basis). Hence the limsup and the liminf along it of a family of measurable functions indexed by the
lattice are measurable (the paper's countable terminal tails).
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.WidthMeasurableAux

/-- The cofinite filter on the lattice is countably generated: the complements of finsets form a countable basis. -/
theorem isCountablyGenerated_cofinite : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated := by
  have h : (cofinite : Filter (ℤ × ℤ)).HasBasis (fun _ : Finset (ℤ × ℤ) => True)
      (fun F => (↑F : Set (ℤ × ℤ))ᶜ) := by
    refine Filter.hasBasis_cofinite.to_hasBasis' (fun s hs => ⟨hs.toFinset, trivial, ?_⟩)
      (fun F _ => F.finite_toSet.compl_mem_cofinite)
    rw [Set.Finite.coe_toFinset]
  exact h.isCountablyGenerated

/-- The neighbourhood filter of a compact set of the plane is countably generated: the thickenings of radius
`1 / (n + 1)` form a basis. -/
theorem isCountablyGenerated_nhdsSet {K : Set Plane} (hK : IsCompact K) : (𝓝ˢ K).IsCountablyGenerated := by
  have h : (𝓝ˢ K).HasBasis (fun _ : ℕ => True)
      (fun n : ℕ => Metric.thickening (1 / ((n : ℝ) + 1)) K) := by
    refine (Metric.hasBasis_nhdsSet_thickening hK).to_hasBasis' (fun δ hδ => ?_)
      (fun n _ => Metric.thickening_mem_nhdsSet K (by positivity))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, trivial, Metric.thickening_mono hn.le K⟩
  exact h.isCountablyGenerated

/-- The filter of terminals `z → K` is countably generated for compact `K`. -/
theorem isCountablyGenerated_toContact {K : Set Plane} (hK : IsCompact K) :
    (toContact K).IsCountablyGenerated := by
  have := isCountablyGenerated_cofinite
  have := isCountablyGenerated_nhdsSet hK
  unfold toContact
  infer_instance

/-- The filter of terminals `z → K` has a countable basis (the tails `U_j(K)`). -/
theorem exists_hasCountableBasis_toContact {K : Set Plane} (hK : IsCompact K) :
    ∃ s : ℕ → Set (ℤ × ℤ), (toContact K).HasCountableBasis (fun _ => True) s := by
  have := isCountablyGenerated_toContact hK
  obtain ⟨s, hs⟩ := Filter.exists_antitone_basis (toContact K)
  exact ⟨s, hs.toHasBasis, to_countable _⟩

/-- The limsup along `z → K` of a family of measurable functions indexed by the lattice is measurable. -/
theorem measurable_limsup_toContact {δ : Type*} [MeasurableSpace δ] {K : Set Plane} (hK : IsCompact K)
    {f : ℤ × ℤ → δ → ℝ} (hf : ∀ z, Measurable (f z)) :
    Measurable fun ω => Filter.limsup (fun z => f z ω) (toContact K) := by
  obtain ⟨s, hs⟩ := exists_hasCountableBasis_toContact hK
  exact Measurable.limsup' hf hs fun _ => Set.to_countable _

/-- The liminf along `z → K` of a family of measurable functions indexed by the lattice is measurable. -/
theorem measurable_liminf_toContact {δ : Type*} [MeasurableSpace δ] {K : Set Plane} (hK : IsCompact K)
    {f : ℤ × ℤ → δ → ℝ} (hf : ∀ z, Measurable (f z)) :
    Measurable fun ω => Filter.liminf (fun z => f z ω) (toContact K) := by
  obtain ⟨s, hs⟩ := exists_hasCountableBasis_toContact hK
  exact Measurable.liminf' hf hs fun _ => Set.to_countable _

end AhlbergHoffman.Ordinary.WidthMeasurableAux
