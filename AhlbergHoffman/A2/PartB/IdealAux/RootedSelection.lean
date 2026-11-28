/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.SectorOrder

/-!
# A measurable infimum of the whole reference sector

Split the ideal at the exterior ray's lexicographic code. If the upper block
is nonempty, choose its least prefix limit; otherwise choose the least prefix
limit of the ideal. Closedness of the sector excludes the exterior ray.
This includes the case in which the infimum is the lower boundary.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem measurable_turnDigit {α : Type*} [MeasurableSpace α]
    {g : α → ℕ → ℤ × ℤ} (hg : Measurable g) (n : ℕ) :
    Measurable (fun z => turnDigit (g z) n) := by
  have he (i : ℕ) := (measurable_pi_apply i).comp hg
  unfold turnDigit
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact (measurable_of_countable dirIndex).comp ((he 1).sub (he 0))
  · simp only [hn, ↓reduceIte]
    exact (((measurable_of_countable dirIndex).comp ((he (n + 1)).sub (he n))).sub
      ((measurable_of_countable dirIndex).comp ((he (n - 1)).sub (he n)))).sub
        measurable_const

theorem measurableSet_rayCode_lt {α : Type*} [MeasurableSpace α]
    {a b : α → ℕ → ℤ × ℤ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {z | rayCode (a z) < rayCode (b z)} := by
  simp_rw [rayCode_lt_iff]
  apply Transfer.measurableSet_some
  intro n
  refine MeasurableSet.inter ?_ ?_
  · apply Transfer.measurableSet_all
    intro i
    exact Transfer.measurableSet_imp (Transfer.measurableSet_const_pred (i < n))
      (measurableSet_eq_fun (measurable_turnDigit ha i) (measurable_turnDigit hb i))
  · exact Transfer.measurableSet_pred
      ((measurable_turnDigit ha n).prodMk (measurable_turnDigit hb n))
      (fun p : Fin 4 × Fin 4 => p.1 < p.2)

/-- A Borel version of the rooted infimum over the entire closed reference sector.
The ideal need only be nonempty and Borel; upper closure is not needed for this selection. -/
theorem exists_measurable_rooted_infimum (P : Measure Config) [SFinite P]
    {𝒰 : Config → Set (ℕ → ℤ × ℤ)}
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (x : ℤ × ℤ) {E : Config → ℕ → ℤ × ℤ} (hEm : Measurable E) :
    ∃ a : Config → ℕ → ℤ × ℤ, Measurable a ∧
      ∀ᵐ ω ∂P, IsMetricConfig ω →
        ∀ L U : ℕ → ℤ × ℤ, L ∈ rays ω x → U ∈ rays ω x → E ω ∈ rays ω x →
          EndsCCW U (E ω) L →
          (∀ g ∈ 𝒰 ω, g ∈ rays ω x → EndsIcc L U g) →
          (∃ g ∈ 𝒰 ω, g ∈ rays ω x) →
          a ω ∈ rays ω x ∧ EndsIcc L U (a ω) ∧
          (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (a ω) m) ∧
          (∀ g ∈ 𝒰 ω, g ∈ rays ω x → a ω = g ∨ EndsCCW (E ω) (a ω) g) ∧
          ∀ h ∈ rays ω x, EndsIcc L U h →
            (∀ g ∈ 𝒰 ω, g ∈ rays ω x → h = g ∨ EndsCCW (E ω) h g) →
            h = a ω ∨ EndsCCW (E ω) h (a ω) := by
  classical
  let C : Config → Set (ℕ → ℤ × ℤ) := fun ω =>
    {g | g ∈ 𝒰 ω ∧ rayCode (E ω) < rayCode g}
  have hCm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1} :=
    hm.inter (measurableSet_rayCode_lt (hEm.comp measurable_fst) measurable_snd)
  let p : ℕ → ℤ × ℤ := fun _ => x
  obtain ⟨a₀, ha₀m, ha₀⟩ := exists_measurable_ideal_cylinder_infimum P hm x p 0
  obtain ⟨a₁, ha₁m, ha₁⟩ := exists_measurable_ideal_cylinder_infimum P hCm x p 0
  let H : Set Config := {ω | ∃ g ∈ C ω, g ∈ rays ω x ∧ AgreeUpTo g p 0}
  have hH : NullMeasurableSet H P :=
    nullMeasurableSet_ideal_ray_prefix P hCm x 0 measurable_const
  let a : Config → ℕ → ℤ × ℤ := (toMeasurable P H).piecewise a₁ a₀
  have ham : Measurable a := ha₁m.piecewise (measurableSet_toMeasurable P H) ha₀m
  refine ⟨a, ham, ?_⟩
  filter_upwards [ha₀, ha₁, hH.toMeasurable_ae_eq] with ω h₀ h₁ hHω
  intro hω L U hL hU hE hext hsect hnonempty
  have hseed : ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g p 0 := by
    obtain ⟨g, hgC, hg⟩ := hnonempty
    exact ⟨g, hgC, hg, fun i hi => by simpa only [Nat.eq_zero_of_le_zero hi] using hg.1⟩
  have hchoose : a ω = if ω ∈ H then a₁ ω else a₀ ω := by
    change (if ω ∈ toMeasurable P H then a₁ ω else a₀ ω) = _
    rw [show (ω ∈ toMeasurable P H) = (ω ∈ H) from hHω]
  have hselected : a ω ∈ rays ω x ∧
      (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (a ω) m) ∧
      (∀ g ∈ 𝒰 ω, g ∈ rays ω x → a ω = g ∨ EndsCCW (E ω) (a ω) g) := by
    by_cases hhigh : ω ∈ H
    · rw [hchoose, ite_eq_left hhigh]
      obtain ⟨ha, _, happ, hmin⟩ := h₁ hω hhigh
      have happrox (m : ℕ) : ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (a₁ ω) m := by
        obtain ⟨g, hgC, hg, _, hga⟩ := happ m
        exact ⟨g, hgC.1, hg, hga⟩
      have hasec : EndsIcc L U (a₁ ω) := endsIcc_of_prefix_approx hω hL hU ha
        (fun m => by
          obtain ⟨g, hgC, hg, hga⟩ := happrox m
          exact ⟨g, hg, hsect g hgC hg, hga⟩)
      have haE : a₁ ω ≠ E ω := fun he =>
        not_endsIcc_exterior hω hL hU hE hext (he ▸ hasec)
      have hEc : rayCode (E ω) < rayCode (a₁ ω) := by
        have hle := rayCode_le_of_prefix_lower_bounds (C ω)
          (fun m => by
            obtain ⟨g, hgC, _, _, hga⟩ := happ m
            exact ⟨g, hgC, hga⟩)
          (fun g hgC => hgC.2.le)
        apply lt_of_le_of_ne hle
        intro he
        exact haE (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.2).adj
          (Glue.isRay_planar hω.1 hE.2).adj (ha.1.trans hE.1.symm) he.symm)
      refine ⟨ha, happrox, fun g hgC hg => ?_⟩
      by_cases hag : a₁ ω = g
      · exact Or.inl hag
      have hEg : E ω ≠ g := fun he =>
        not_endsIcc_exterior hω hL hU hE hext (he.symm ▸ hsect g hgC hg)
      apply Or.inr
      rw [PartC.endsCCW_iff_treeSBtw hω hE ha hg (Ne.symm haE) hag hEg]
      by_cases hEgc : rayCode (E ω) < rayCode g
      · have hle := hmin g ⟨hgC, hEgc⟩ hg (fun i hi => by
          simpa only [Nat.eq_zero_of_le_zero hi] using hg.1)
        have hlt : rayCode (a₁ ω) < rayCode g := by
          apply lt_of_le_of_ne hle
          intro he
          exact hag (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.2).adj
            (Glue.isRay_planar hω.1 hg.2).adj (ha.1.trans hg.1.symm) he)
        exact Or.inl ⟨hEc, hlt⟩
      · have hgcE : rayCode g < rayCode (E ω) := by
          apply lt_of_le_of_ne (le_of_not_gt hEgc)
          intro he
          exact hEg (eq_of_rayCode_eq (Glue.isRay_planar hω.1 hE.2).adj
            (Glue.isRay_planar hω.1 hg.2).adj (hE.1.trans hg.1.symm) he.symm)
        exact Or.inr (Or.inr ⟨hgcE, hEc⟩)
    · rw [hchoose, ite_eq_right hhigh]
      obtain ⟨ha, _, happ, hmin⟩ := h₀ hω hseed
      refine ⟨ha, fun m => ?_, fun g hgC hg => ?_⟩
      · obtain ⟨g, hgC, hg, _, hga⟩ := happ m
        exact ⟨g, hgC, hg, hga⟩
      · by_cases hag : a₀ ω = g
        · exact Or.inl hag
        have hEg : E ω ≠ g := fun he =>
          not_endsIcc_exterior hω hL hU hE hext (he.symm ▸ hsect g hgC hg)
        have hgcE : rayCode g < rayCode (E ω) := by
          have hle : rayCode g ≤ rayCode (E ω) := by
            by_contra hnot
            exact hhigh ⟨g, ⟨hgC, lt_of_not_ge hnot⟩, hg,
              fun i hi => by simpa only [Nat.eq_zero_of_le_zero hi] using hg.1⟩
          apply lt_of_le_of_ne hle
          intro he
          exact hEg (eq_of_rayCode_eq (Glue.isRay_planar hω.1 hE.2).adj
            (Glue.isRay_planar hω.1 hg.2).adj (hE.1.trans hg.1.symm) he.symm)
        have hlt : rayCode (a₀ ω) < rayCode g := by
          apply lt_of_le_of_ne (hmin g hgC hg (fun i hi => by
            simpa only [Nat.eq_zero_of_le_zero hi] using hg.1))
          intro he
          exact hag (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.2).adj
            (Glue.isRay_planar hω.1 hg.2).adj (ha.1.trans hg.1.symm) he)
        have haE : E ω ≠ a₀ ω := fun he =>
          (lt_irrefl _ ((he ▸ hlt).trans hgcE)).elim
        exact Or.inr ((PartC.endsCCW_iff_treeSBtw hω hE ha hg haE hag hEg).2
          (Or.inr (Or.inl ⟨hlt, hgcE⟩)))
  obtain ⟨ha, happ, hmin⟩ := hselected
  have hasect := endsIcc_of_prefix_approx hω hL hU ha (fun m => by
    obtain ⟨g, hgC, hg, hga⟩ := happ m
    exact ⟨g, hg, hsect g hgC hg, hga⟩)
  have haE : a ω ≠ E ω := fun he =>
    not_endsIcc_exterior hω hL hU hE hext (he ▸ hasect)
  exact ⟨ha, hasect, happ, hmin, fun h hh _ hlower =>
    cut_lower_bound_of_prefix_approx hω hE hh ha haE (𝒰 ω) happ hlower⟩

/-- The rooted selections have one Borel family version and one simultaneous full event. -/
theorem exists_measurable_sector_infima (P : Measure Config) [SFinite P]
    {𝒰 : Config → Set (ℕ → ℤ × ℤ)}
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    {FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hEm : Measurable FE) :
    ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, Measurable G ∧
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, IsMetricConfig ω →
        ∀ L U : ℕ → ℤ × ℤ, L ∈ rays ω x → U ∈ rays ω x → FE ω x ∈ rays ω x →
          EndsCCW U (FE ω x) L →
          (∀ g ∈ 𝒰 ω, g ∈ rays ω x → EndsIcc L U g) →
          (∃ g ∈ 𝒰 ω, g ∈ rays ω x) →
          G ω x ∈ rays ω x ∧ EndsIcc L U (G ω x) ∧
          (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
          (∀ g ∈ 𝒰 ω, g ∈ rays ω x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
          ∀ h ∈ rays ω x, EndsIcc L U h →
            (∀ g ∈ 𝒰 ω, g ∈ rays ω x → h = g ∨ EndsCCW (FE ω x) h g) →
            h = G ω x ∨ EndsCCW (FE ω x) h (G ω x) := by
  choose a ham hae using fun x => exists_measurable_rooted_infimum P hm x
    ((measurable_pi_apply x).comp hEm)
  exact ⟨fun ω x => a x ω, measurable_pi_iff.mpr ham, ae_all_iff.mpr hae⟩

end AhlbergHoffman.A2.PartB.Ideal
