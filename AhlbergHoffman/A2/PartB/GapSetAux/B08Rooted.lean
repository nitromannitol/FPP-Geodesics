/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B08Order
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance

/-!
# Rooted order arguments for inward prefix density
-/

@[expose] public section

open Set Topology

namespace AhlbergHoffman.A2.PartB.GapSetAux

open AhlbergHoffman.Planar

/-- Outer cut order `E, L, B` together with `L, g, B` places `g` after `L` in the cut order. -/
theorem endsCCW_outer_of_inner {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    {E L B g : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hB : B ∈ rays ω x)
    (hg : g ∈ rays ω x) (h1 : EndsCCW E L B) (h2 : EndsCCW L g B) : EndsCCW E L g := by
  rw [Ideal.endsCCW_iff_treeSBtw_of_mem_rays hω hE hL hg]
  rw [Ideal.endsCCW_iff_treeSBtw_of_mem_rays hω hE hL hB] at h1
  rw [Ideal.endsCCW_iff_treeSBtw_of_mem_rays hω hL hg hB] at h2
  unfold TreeSBtw at *
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
  first
  | (exfalso; order)
  | (left; constructor <;> order)
  | (right; left; constructor <;> order)
  | (right; right; constructor <;> order)

/-- An interior ray lies in the reference sector, strictly above `L` in the cut order. -/
theorem interior_mem_sector {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    {E L B U g : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hB : B ∈ rays ω x)
    (hU : U ∈ rays ω x) (hg : g ∈ rays ω x) (hEB : EndsCCW E L B)
    (hBU : B = U ∨ EndsCCW L B U) (hint : EndsCCW L g B) :
    EndsIcc L U g ∧ EndsCCW E L g := by
  refine ⟨?_, endsCCW_outer_of_inner hω hE hL hB hg hEB hint⟩
  rcases hBU with rfl | hBU
  · exact Or.inr (Or.inr hint)
  · exact Or.inr (Or.inr (endsCCW_interval_mono hω hL hg hB hU hint hBU))

/-- If the infimum `G` lies above `L` and some interior ray is above or at `G`, then `G` is interior. -/
theorem endsCCW_inner_of_infimum {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    {E L B g G : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hB : B ∈ rays ω x)
    (hg : g ∈ rays ω x) (hG : G ∈ rays ω x) (hint : EndsCCW L g B)
    (hGg : G = g ∨ EndsCCW E G g) (hLG : EndsCCW E L G) : EndsCCW L G B := by
  rcases hGg with rfl | hGg
  · exact hint
  · exact endsCCW_interval_mono hω hL hG hg hB
      (endsCCW_inner_of_chain hω hE hL hG hg hLG hGg) hint

/-- Prefix density at the infimum of a rooted upper class. -/
theorem exists_interior_agreeUpTo {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    (hRc : IsCompact (rays ω x)) {E L B U G : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x)
    (hL : L ∈ rays ω x) (hB : B ∈ rays ω x) (hU : U ∈ rays ω x)
    (hEU : EndsCCW E L U) (hEB : EndsCCW E L B) (Q : (ℕ → ℤ × ℤ) → Prop)
    (hS : ∀ g, Q g → g 0 = x → g ∈ rays ω x ∧ EndsIcc L U g ∧ EndsCCW E L g)
    (hUQ : Q U)
    (hcl2 : ∀ h ∈ rays ω x, EndsIcc L U h →
      (∀ g, Q g → g 0 = x → h = g ∨ EndsCCW E h g) → h = G ∨ EndsCCW E h G)
    (hGL : G = L) (m : ℕ) :
    ∃ g, Q g ∧ g ∈ rays ω x ∧ g 0 = x ∧ EndsCCW E L g ∧ EndsCCW L g B ∧ AgreeUpTo g L m := by
  subst hGL
  have ⟨hELne, hLBne, hEBne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hEB
  have hEcB := rayCode_ne_of_ne hω hE hB hEBne
  have hEcL := rayCode_ne_of_ne hω hE hL hELne
  have hLcB := rayCode_ne_of_ne hω hL hB hLBne
  have hLO : G ∈ {g | cutRayCode E g < cutRayCode E B} :=
    (endsCCW_iff_cutRayCode_lt hω hE hL hB hEcL hEcB hLcB).1 hEB
  obtain ⟨m0, hm0⟩ := exists_agreeUpTo_subset_of_isOpen (isOpen_cutRayCode_lt_fixed E B hEcB) hLO
  have hU0 : U 0 = x := hU.1
  obtain ⟨g, ⟨hgQ, hg0⟩, hgag⟩ := exists_mem_agreeUpTo_of_ideal_inf hω hRc hE hL hU hEU
    {g | Q g ∧ g 0 = x} (fun g hg => ⟨(hS g hg.1 hg.2).1, (hS g hg.1 hg.2).2.1⟩)
    ⟨hUQ, hU0⟩ (fun g hg => Or.inr (hS g hg.1 hg.2).2.2)
    (fun h hh hicc hlow => hcl2 h hh hicc (fun g hgQ hg0 => hlow g ⟨hgQ, hg0⟩)) (max m m0)
  have hgm : AgreeUpTo g G m := fun i hi => hgag i (le_trans hi (le_max_left _ _))
  have hgm0 : AgreeUpTo g G m0 := fun i hi => hgag i (le_trans hi (le_max_right _ _))
  obtain ⟨hgr, _, hLg⟩ := hS g hgQ hg0
  have hlt : cutRayCode E g < cutRayCode E B := hm0 g hgm0
  have hEg := (AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hLg).2.2
  have hEcg := rayCode_ne_of_ne hω hE hgr hEg
  have hgcB : rayCode g ≠ rayCode B := fun hc => by
    rw [cutRayCode_eq_iff.mpr hc] at hlt; exact lt_irrefl _ hlt
  have hgB := (endsCCW_iff_cutRayCode_lt hω hE hgr hB hEcg hEcB hgcB).2 hlt
  exact ⟨g, hgQ, hgr, hg0, hLg, endsCCW_inner_of_chain hω hE hL hgr hB hLg hgB, hgm⟩

end AhlbergHoffman.A2.PartB.GapSetAux
