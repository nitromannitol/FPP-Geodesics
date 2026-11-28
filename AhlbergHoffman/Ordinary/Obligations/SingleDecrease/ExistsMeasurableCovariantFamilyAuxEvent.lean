/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.MeasurableEventuallyIsGeodesic
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.ExistsMeasurableCovariantFamilyAuxGeometry

/-!
# A measurable covariant version of the prescribed family: events and measurability

Source: Part I, Section 9 ("the limits are measurable along every deterministic
sequence; intersect the Borel full events over the countably many translates; empty paths on their invariant
complement").

* `exists_invariant_measurable_full`: an almost sure property holds on a measurable, shift-invariant full event
  (the intersection of the preimages of a measurable full event under all the shifts).
* `measurable_famRay`: on the invariant event, the family ray at `x` takes the value `v` at step `n` exactly on the
  countable-test event "for all terminals `z → K`, every geodesic from `x` to `z` has `v` as its `n`-th vertex", which
  is Borel; off the event the family is constant. Hence each coordinate of the family is measurable.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ExistsMeasurableCovariantFamilyAux

/-- The pathwise data of the prescribed family at `ω`: finite geodesics exist between all pairs of sites, and there is
a family of injective fixed-slope rays, unique at each root, coalescing, whose finite prefixes are the prefixes of every
geodesic to late terminals `z → K`. -/
def FamilyData (K : Set Plane) (f : Plane →L[ℝ] ℝ) (ω : Config) : Prop :=
  (∀ u v : ℤ × ℤ, ∃ p : grid.Walk u v, IsGeodesic ω p) ∧ ∃ G : ℤ × ℤ → ℕ → ℤ × ℤ,
    (∀ x, G x ∈ rays ω x ∧ Function.Injective (G x) ∧ BusemannLinearTo ω (G x) f) ∧
    (∀ x, ∀ g ∈ rays ω x, BusemannLinearTo ω g f → g = G x) ∧
    (∀ x y, ∃ m n : ℕ, ∀ k : ℕ, G x (m + k) = G y (n + k)) ∧
    ∀ x (i : ℕ), ∀ᶠ z in toContact K, ∀ p : grid.Walk x z, IsGeodesic ω p → ∀ j ≤ i, p.getVert j = G x j

/-- An almost sure property holds on a measurable, shift-invariant event of full measure. -/
theorem exists_invariant_measurable_full {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {p : Config → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ Ω₀ : Set Config, MeasurableSet Ω₀ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₀) ∧
      (∀ z ω, Shape.shift z ω ∈ Ω₀ ↔ ω ∈ Ω₀) ∧ ∀ ω ∈ Ω₀, p ω := by
  obtain ⟨t, hsub, ht, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hE : MeasurableSet tᶜ := ht.compl
  have hEfull : ∀ᵐ ω ∂P, ω ∈ tᶜ := by
    rw [ae_iff]
    simpa using ht0
  have hmeas : ∀ z : ℤ × ℤ, Measurable (Shape.shift z : Config → Config) := fun z =>
    (Shape.measurePreserving_shift hP z).measurable
  refine ⟨⋂ z : ℤ × ℤ, Shape.shift z ⁻¹' tᶜ, MeasurableSet.iInter fun z => hmeas z hE, ?_, ?_, ?_⟩
  · have h : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, Shape.shift z ω ∈ tᶜ :=
      ae_all_iff.2 fun z => (Shape.measurePreserving_shift hP z).quasiMeasurePreserving.ae hEfull
    filter_upwards [h] with ω hω
    exact mem_iInter.2 hω
  · intro z ω
    simp only [mem_iInter, mem_preimage, Shape.shift_shift]
    constructor
    · intro h w
      have := h (w - z)
      rwa [show z + (w - z) = w by abel] at this
    · intro h w
      exact h (z + w)
  · intro ω hω
    have h0 := mem_iInter.1 hω 0
    rw [mem_preimage, Shape.shift_zero] at h0
    by_contra hp'
    exact h0 (hsub hp')

/-- On the invariant full event, the value of the family ray at step `n` is the countable test above, so the family is
measurable. -/
theorem measurable_famRay {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (hNe : (toContact K).NeBot)
    (f : Plane →L[ℝ] ℝ) {Ω₀ : Set Config} (hΩ : MeasurableSet Ω₀) (hdata : ∀ ω ∈ Ω₀, FamilyData K f ω)
    (x : ℤ × ℤ) (n : ℕ) : Measurable fun ω => famRay f Ω₀ ω x n := by
  refine measurable_to_countable' fun v => ?_
  set M : Set Config := {ω : Config | ∀ᶠ z in toContact K, ∀ b ∈ ({x} : Finset (ℤ × ℤ)),
    (∃ p : grid.Walk b z, IsGeodesic ω p) ∧
      ∀ p : grid.Walk b z, IsGeodesic ω p → (fun (b z : ℤ × ℤ) (p : grid.Walk b z) => p.getVert n = v) b z p}
    with hM
  have hMm : MeasurableSet M :=
    measurableSet_eventually_toContact_isGeodesic hK hne {x} (fun b z p => p.getVert n = v)
  have key : ∀ ω ∈ Ω₀, famRay f Ω₀ ω x n = v ↔ ω ∈ M := by
    intro ω hω
    obtain ⟨hgeo, G, h1, h2, -, h4⟩ := hdata ω hω
    have hG : famRay f Ω₀ ω x = G x :=
      famRay_eq_of_mem hω (fun x => ⟨(h1 x).1, (h1 x).2.2⟩) (fun x g hg => h2 x g hg.1 hg.2) x
    rw [hG]
    constructor
    · rintro rfl
      filter_upwards [h4 x n] with z hz b hb
      rw [Finset.mem_singleton] at hb
      subst hb
      exact ⟨hgeo b z, fun p hp => (hz p hp n le_rfl)⟩
    · intro hMω
      have hMω' : ∀ᶠ z in toContact K, ∀ b ∈ ({x} : Finset (ℤ × ℤ)),
          (∃ p : grid.Walk b z, IsGeodesic ω p) ∧ ∀ p : grid.Walk b z, IsGeodesic ω p → p.getVert n = v :=
        hMω
      obtain ⟨z, hz1, hz2⟩ := (hMω'.and (h4 x n)).exists
      obtain ⟨⟨p, hp⟩, hall⟩ := hz1 x (Finset.mem_singleton_self x)
      rw [← hz2 p hp n le_rfl]
      exact hall p hp
  have hset : {ω : Config | famRay f Ω₀ ω x n = v} = (Ω₀ ∩ M) ∪ (Ω₀ᶜ ∩ {_ω : Config | x = v}) := by
    ext ω
    by_cases hω : ω ∈ Ω₀
    · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, hω, true_and, not_true_eq_false,
        false_and, or_false]
      exact key ω hω
    · simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, hω, false_and, not_false_eq_true,
        true_and, false_or]
      rw [famRay_of_not_mem hω]
  show MeasurableSet {ω : Config | famRay f Ω₀ ω x n = v}
  rw [hset]
  exact (hΩ.inter hMm).union (hΩ.compl.inter (MeasurableSet.const _))

end AhlbergHoffman.Ordinary.ExistsMeasurableCovariantFamilyAux
