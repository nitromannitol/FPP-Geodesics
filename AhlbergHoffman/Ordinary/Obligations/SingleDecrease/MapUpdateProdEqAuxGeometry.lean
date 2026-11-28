/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw

/-!
# Helpers for resampling one coordinate of an i.i.d. configuration

Source: Part I, Section 9 and (9.1).

* `eq_infinitePi_of_iIndepFun`: independent coordinates of common law `F` form the product measure
  `Measure.infinitePi (fun _ => F)`;
* `map_update_prod_infinitePi`: replacing the coordinate `e` of a sample of `Measure.infinitePi (fun _ => F)` by an
  independent draw of `F` gives again a sample of `Measure.infinitePi (fun _ => F)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AhlbergHoffman.Ordinary.MapUpdateProdEqAux

variable {ι α : Type*} [MeasurableSpace α]

/-- Independent coordinates of common law `F` have the product law `Measure.infinitePi (fun _ => F)`. -/
theorem eq_infinitePi_of_iIndepFun {P : Measure (ι → α)} {F : Measure α} [IsProbabilityMeasure F]
    (hind : iIndepFun (fun (i : ι) (ω : ι → α) => ω i) P)
    (hlaw : ∀ i : ι, HasLaw (fun ω : ι → α => ω i) F P) :
    P = Measure.infinitePi (fun _ : ι => F) := by
  have h := iIndepFun.hasLaw_infinitePi (X := fun (i : ι) (ω : ι → α) => ω i)
    (μ := fun _ => F) hlaw hind measurable_id.aemeasurable
  simpa using h.map_eq

omit [MeasurableSpace α] in
/-- The preimage of a measurable box under `(ω, x) ↦ update ω e x`. -/
theorem preimage_update_pi [DecidableEq ι] (e : ι) (s : Finset ι) (t : ι → Set α) :
    (fun p : (ι → α) × α => Function.update p.1 e p.2) ⁻¹' Set.pi (↑s : Set ι) t =
      if e ∈ s then Set.pi (↑(s.erase e) : Set ι) t ×ˢ t e else Set.pi (↑s : Set ι) t ×ˢ Set.univ := by
  ext ⟨ω, x⟩
  by_cases he : e ∈ s
  · simp only [he, ite_true, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i ⟨hne, hi⟩ => ?_, ?_⟩
      · simpa [Function.update_of_ne hne] using h i hi
      · simpa using h e he
    · rintro ⟨h1, h2⟩ i hi
      by_cases hie : i = e
      · subst hie; simpa using h2
      · simpa [Function.update_of_ne hie] using h1 i ⟨hie, hi⟩
  · simp only [he, ite_false, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hie : i ≠ e := fun h => he (h ▸ hi)
    simp [Function.update_of_ne hie]

/-- Replacing one coordinate of an i.i.d. sample by an independent draw of the common law keeps the law. -/
theorem map_update_prod_infinitePi [DecidableEq ι] (F : Measure α) [IsProbabilityMeasure F] (e : ι) :
    ((Measure.infinitePi (fun _ : ι => F)).prod F).map
        (fun p : (ι → α) × α => Function.update p.1 e p.2) =
      Measure.infinitePi (fun _ : ι => F) := by
  have hmeas : Measurable (fun p : (ι → α) × α => Function.update p.1 e p.2) :=
    measurable_update'
  refine Measure.eq_infinitePi (fun _ : ι => F) fun s t ht => ?_
  rw [Measure.map_apply hmeas (.pi s.countable_toSet fun i _ => ht i), preimage_update_pi]
  by_cases he : e ∈ s
  · rw [ite_eq_left he, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
    exact Finset.prod_erase_mul s (fun i => F (t i)) he
  · rw [ite_eq_right he, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
    simp

end AhlbergHoffman.Ordinary.MapUpdateProdEqAux
