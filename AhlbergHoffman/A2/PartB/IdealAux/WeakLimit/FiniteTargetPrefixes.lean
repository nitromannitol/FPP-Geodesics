/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteArrowPath
public import AhlbergHoffman.R418.Trap.Compact

/-!
# Finite prefixes from unique subsequential limits

If every prefix limit of geodesics to a ray is one fixed ray, then all sufficiently distant finite
geodesics have each prescribed finite prefix. The proof uses compactness of the space of nearest
neighbor paths rooted at the source.
-/

@[expose] public section

open Filter

namespace AhlbergHoffman.A2.PartB.Ideal

open AhlbergHoffman.Planar

/-- Unique finite-prefix limits force eventual agreement of finite geodesics at each fixed depth. -/
theorem eventually_finiteGeodesic_prefix_eq_of_unique_limit {ω : Config}
    (hω : IsMetricConfig ω) {x v : WeakVertex} {r g : ℕ → WeakVertex}
    (hr : r ∈ rays ω v)
    (hunique : ∀ k, IsGeodesicPrefixLimit ω x r k → k = g) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ p : grid.Walk x (r j), IsGeodesic ω p → m < p.length →
      ∀ i ≤ m, p.getVert i = g i := by
  classical
  let p : ∀ j, grid.Walk x (r j) := fun j => Classical.choose (hω.2.2 x (r j)).exists
  have hp (j : ℕ) : IsGeodesic ω (p j) :=
    Classical.choose_spec (hω.2.2 x (r j)).exists
  let paths : ℕ → ℕ → WeakVertex := fun j i => (p j).getVert i
  have hesc : Tendsto r atTop cofinite :=
    R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hr
  have hlong : ∀ᶠ j in atTop, m < (p j).length := by
    have h := R418.Trap.eventually_le_length hesc p (m + 1)
    exact h.mono fun j hj => by omega
  have hgood : ∀ᶠ j in atTop, ∀ i ≤ m, paths j i = g i := by
    by_contra hnot
    have hbad : ∃ᶠ j in atTop, ¬ ∀ i ≤ m, paths j i = g i :=
      Filter.not_eventually.mp hnot
    let D : Set ℕ := {j | ¬ ∀ i ≤ m, paths j i = g i}
    let l : Filter ℕ := atTop ⊓ 𝓟 D
    have hl' : l ≤ atTop := inf_le_left
    have hne : l.NeBot := by
      rw [← Filter.frequently_true_iff_neBot, Filter.frequently_inf_principal]
      exact hbad.mono fun j hj => ⟨hj, trivial⟩
    have hpath : ∀ j, paths j ∈ R418.Trap.pathBox x := fun j =>
      R418.Trap.getVert_mem_pathBox (p j)
    obtain ⟨k, -, hk⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt_of_frequently
      (l := l) (f := paths) (by
        rw [Filter.frequently_inf_principal]
        exact hbad.mono fun j hj => ⟨hj, hpath j⟩)
    have hlimit : IsGeodesicPrefixLimit ω x r k := by
      intro q
      have hagree := R418.Trap.frequently_agree_of_mapClusterPt hk (q + 1)
      have hlen : ∀ᶠ j in l, q + 1 ≤ (p j).length :=
        Filter.Eventually.filter_mono hl' (R418.Trap.eventually_le_length hesc p (q + 1))
      exact ((hagree.and_eventually hlen).filter_mono hl').mono fun j hj => by
        refine ⟨p j, ?_⟩
        refine ⟨hp j, ?_⟩
        constructor
        · omega
        · intro i hi
          exact hj.1 i (by omega)
    have hk_eq : k = g := hunique k hlimit
    have hagree := R418.Trap.frequently_agree_of_mapClusterPt hk (m + 1)
    have hlong' : ∀ᶠ j in l, m < (p j).length := Filter.Eventually.filter_mono hl' hlong
    have hD : ∀ᶠ j in l, j ∈ D := by
      change D ∈ atTop ⊓ 𝓟 D
      rw [Filter.mem_inf_principal]
      simp
    obtain ⟨j, hjagree, hjlong, hjbad⟩ :=
      (hagree.and_eventually (hlong'.and hD)).exists
    have hjprefix : ∀ i ≤ m, paths j i = g i := by
      intro i hi
      rw [← hk_eq]
      exact hjagree i (by omega)
    exact hjbad (by simpa [D] using hjprefix)
  filter_upwards [hgood, hlong] with j hj hlen p' hp' hp'len
  have hp_eq : p' = p j := (hω.2.2 x (r j)).unique hp' (hp j)
  intro i hi
  rw [hp_eq]
  exact hj i hi

end AhlbergHoffman.A2.PartB.Ideal
