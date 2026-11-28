/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartB.TransferAux.Select
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartB.GapSetAux.SectorCompact

/-!
# Borel cylinder maxima

In a prefix cylinder that does not contain the cut ray the
cut order is the lexicographic order of planar ray codes, so the maximum is the Borel extremal ray
given by `exists_measurable_cylinder_extremum` (the reverse order). No convexity or
closedness hypothesis is needed.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.Planar

/-- The path `v, Q₀, Q₁, …` continued by the root, used as the cylinder seed. -/
private def cylMaxSeed (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) : ℕ → ℤ × ℤ :=
  fun i => if i = 0 then v else Q.getD (i - 1) v

private theorem cylMax_mem_iff {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω v) :
    (∀ i (hi : i < Q.length), g (i + 1) = Q[i]) ↔ AgreeUpTo g (cylMaxSeed v Q) Q.length := by
  constructor
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [cylMaxSeed, hg.1]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [cylMaxSeed, h j (by omega), List.getElem?_eq_getElem (show j < Q.length by omega)]
  · intro h i hi
    have := h (i + 1) (by omega)
    simpa [cylMaxSeed, List.getElem?_eq_getElem hi] using this

theorem exists_measurable_cylMax_proof (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r) :
    ∃ gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ,
      (∀ v Q k, Measurable fun ω => gmax v Q ω k) ∧
      ∀ᵐ ω ∂P, ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)), (cyl ω v Q).Nonempty →
        Q ≠ pathPrefix (Gm ω v) Q.length →
        gmax v Q ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE (Gm ω v) g (gmax v Q ω) := by
  classical
  have key := fun (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) =>
    PartB.Transfer.exists_measurable_cylinder_extremum true v (cylMaxSeed v Q) Q.length
  choose a ha hprop using key
  refine ⟨fun v Q ω k => a v Q ω k, fun v Q k => ?_, ?_⟩
  · exact (measurable_pi_apply k).comp (ha v Q)
  filter_upwards [ae_isMetricConfig P hP, hGm.1.2.1] with ω hω hE v Q ⟨h0, hh0⟩ hne
  have hEv : Gm ω v ∈ rays ω v := hE v
  obtain ⟨hamem, hagree, hmax⟩ := hprop v Q ω hω
    ⟨h0, hh0.1, (cylMax_mem_iff hh0.1).1 hh0.2⟩
  have hacyl : a v Q ω ∈ cyl ω v Q := ⟨hamem, (cylMax_mem_iff hamem).2 hagree⟩
  refine ⟨hacyl, fun g hg => ?_⟩
  by_cases hga : g = a v Q ω
  · subst hga
    exact endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩
  · right; right
    have hgA : AgreeUpTo g (cylMaxSeed v Q) Q.length := (cylMax_mem_iff hg.1).1 hg.2
    have hab : AgreeUpTo g (a v Q ω) Q.length := fun i hi => (hgA i hi).trans (hagree i hi).symm
    have hcut : ¬ AgreeUpTo g (Gm ω v) Q.length := by
      intro hc
      apply hne
      apply List.ext_getElem
      · simp [pathPrefix]
      · intro i h1 h2
        have := hg.2 i h1
        simp only [pathPrefix, List.getElem_map, List.getElem_range]
        rw [← this]
        exact hc (i + 1) (by omega)
    rw [PartB.Transfer.endsCCW_cylinder_iff_rayCode_lt hω hEv hg.1 hamem hab hcut]
    exact lt_of_le_of_ne (hmax g hg.1 ((cylMax_mem_iff hg.1).1 hg.2))
      (fun h => hga (PartB.GapSetAux.eq_of_rayCode_eq_of_mem_rays hω hg.1 hamem h))

end AhlbergHoffman.A2.PartD
