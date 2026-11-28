/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.CutCylinder.OrderAux

/-!
# Extreme rays in a cylinder avoiding the cut

The cylinder is compact in the product topology. Closed code sublevels and superlevels
have the finite intersection property, giving its least and greatest rays. These are
also its least and greatest ends in the prescribed cut order.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartD

/-- Prescribing finitely many vertices gives a compact subset of the rooted ray space. -/
theorem cutCylinder_isCompact (ω : Config) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    IsCompact (cyl ω v P) := by
  have hprefix : IsClosed {g : ℕ → ℤ × ℤ | ∀ i (hi : i < P.length), g (i + 1) = P[i]} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply (i + 1)) continuous_const
  exact (PartA.isCompact_rays ω v).inter_right hprefix

/-- A nonempty compact path set has a greatest planar ray code. -/
theorem cutCylinder_exists_greatest_rayCode {s : Set (ℕ → ℤ × ℤ)}
    (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ g ∈ s, ∀ h ∈ s, rayCode h ≤ rayCode g := by
  classical
  let T : s → Set (ℕ → ℤ × ℤ) := fun h => {g | rayCode h.1 ≤ rayCode g}
  have hT : ∀ h : s, IsClosed (T h) := by
    intro h
    have heq : T h = {g | rayCode g < rayCode h.1}ᶜ := by
      ext g
      change rayCode h.1 ≤ rayCode g ↔ ¬ rayCode g < rayCode h.1
      exact not_lt.symm
    rw [heq]
    exact (PartB.isOpen_rayCode_gt_fixed h.1).isClosed_compl
  have hfinite : ∀ u : Finset s, (s ∩ ⋂ i ∈ u, T i).Nonempty := by
    intro u
    by_cases hu : u.Nonempty
    · let S : Finset (Lex (ℕ → Fin 4)) := u.image fun h : s => rayCode h.1
      have hS : S.Nonempty := Finset.image_nonempty.mpr hu
      let c := S.max' hS
      obtain ⟨j, _, hjc⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
      refine ⟨j.1, j.2, ?_⟩
      simp only [mem_iInter]
      intro k hk
      have hkc : rayCode k.1 ≤ c :=
        Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      change rayCode k.1 ≤ rayCode j.1
      rw [hjc]
      exact hkc
    · obtain ⟨g, hg⟩ := hne
      refine ⟨g, hg, ?_⟩
      simp only [mem_iInter]
      intro k hk
      exact (hu ⟨k, hk⟩).elim
  obtain ⟨g, hg, hmax⟩ := hs.inter_iInter_nonempty T hT hfinite
  exact ⟨g, hg, fun h hh => Set.mem_iInter.mp hmax ⟨h, hh⟩⟩

theorem exists_max_min_cyl_proof {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω v) {P : List (ℤ × ℤ)}
    (hP : P ≠ pathPrefix E P.length) (hne : (cyl ω v P).Nonempty) :
    (∃ g ∈ cyl ω v P, ∀ g' ∈ cyl ω v P, EndsLE E g' g) ∧
      ∃ g ∈ cyl ω v P, ∀ g' ∈ cyl ω v P, EndsLE E g g' := by
  have hcompact := cutCylinder_isCompact ω v P
  obtain ⟨gmax, hmax, hmaxle⟩ := cutCylinder_exists_greatest_rayCode hcompact hne
  obtain ⟨gmin, hmin, hminle⟩ := PartB.exists_least_rayCode hcompact hne
  exact ⟨⟨gmax, hmax, fun g hg =>
    (cutCylinder_endsLE_iff_rayCode_le hω hE hP hg hmax).2 (hmaxle g hg)⟩,
    ⟨gmin, hmin, fun g hg =>
      (cutCylinder_endsLE_iff_rayCode_le hω hE hP hmin hg).2 (hminle g hg)⟩⟩

end AhlbergHoffman.A2.PartD
