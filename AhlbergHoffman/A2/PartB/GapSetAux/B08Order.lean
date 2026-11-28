/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.SectorCompact
public import AhlbergHoffman.A2.PartB.GapSetAux.EndsOrder
public import AhlbergHoffman.A2.Core.Wedge

/-!
# Order facts for rooted ends cut at an exterior ray (inward prefix density)
-/

@[expose] public section

open Set Topology

namespace AhlbergHoffman.A2.PartB.GapSetAux

open AhlbergHoffman.Planar

theorem treeSBtw_chain {E a b c : ℕ → ℤ × ℤ} (h1 : TreeSBtw E a b) (h2 : TreeSBtw E b c) :
    TreeSBtw a b c := by
  unfold TreeSBtw at *
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
  first
  | (exfalso; order)
  | (left; constructor <;> order)
  | (right; left; constructor <;> order)
  | (right; right; constructor <;> order)

/-- Two chained cut orders give the inner circular order. -/
theorem endsCCW_inner_of_chain {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω)
    {E a b c : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hc : c ∈ rays ω x) (hab : EndsCCW E a b) (hbc : EndsCCW E b c) : EndsCCW a b c := by
  have ⟨hEa, hab', hEb⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hab
  have ⟨_, hbc', hEc⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hbc
  have hac : EndsCCW E a c := endsCCW_cut_trans hω hE ha hb hc hab hbc
  have hac' := (AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hac).2.1
  have t1 := (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω hE ha hb hEa hab' hEb).1 hab
  have t2 := (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω hE hb hc hEb hbc' hEc).1 hbc
  exact (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω ha hb hc hab' hbc' hac').2
    (treeSBtw_chain t1 t2)

theorem rayCode_ne_of_ne {ω : Config} {x : ℤ × ℤ} (hω : IsMetricConfig ω) {g h : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (hh : h ∈ rays ω x) (hne : g ≠ h) : rayCode g ≠ rayCode h :=
  fun hc => hne (eq_of_rayCode_eq_of_mem_rays hω hg hh hc)

/-- A ray in the cut interval `[L, U]` lies in the end interval from `L` to `U`. -/
theorem endsIcc_of_mem_cutRayCodeIcc {ω : Config} {x : ℤ × ℤ}
    {E L U g : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hg : g ∈ rays ω x)
    (hEL : EndsCCW E L U) (hmem : g ∈ cutRayCodeIcc E L U) : EndsIcc L U g := by
  have ⟨hELne, hLUne, hEUne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hEL
  have hEcL := rayCode_ne_of_ne hω hE hL hELne
  have hEcU := rayCode_ne_of_ne hω hE hU hEUne
  have hLcU := rayCode_ne_of_ne hω hL hU hLUne
  have hcut : cutRayCode E L < cutRayCode E U :=
    (endsCCW_iff_cutRayCode_lt hω hE hL hU hEcL hEcU hLcU).1 hEL
  have hEg : E ≠ g := fun h => not_mem_cutRayCodeIcc_cut hEcL hEcU hcut (h ▸ hmem)
  have hEcg := rayCode_ne_of_ne hω hE hg hEg
  obtain ⟨h1, h2⟩ := hmem
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · right; right
      have hLg : L ≠ g := fun h => (ne_of_lt h1) (by rw [h])
      have hgU : g ≠ U := fun h => (ne_of_lt h2) (by rw [h])
      have hc1 := (endsCCW_iff_cutRayCode_lt hω hE hL hg hEcL hEcg
        (rayCode_ne_of_ne hω hL hg hLg)).2 h1
      have hc2 := (endsCCW_iff_cutRayCode_lt hω hE hg hU hEcg hEcU
        (rayCode_ne_of_ne hω hg hU hgU)).2 h2
      exact endsCCW_inner_of_chain hω hE hL hg hU hc1 hc2
    · right; left
      have : g = U := eq_of_rayCode_eq_of_mem_rays hω hg hU (cutRayCode_eq_iff.mp h2)
      subst this
      exact ⟨0, 0, fun _ => rfl⟩
  · left
    have : L = g := eq_of_rayCode_eq_of_mem_rays hω hL hg (cutRayCode_eq_iff.mp h1)
    subst this
    exact ⟨0, 0, fun _ => rfl⟩

/-- A cylinder neighbourhood: an open set of rays contains all rays agreeing long enough with a member. -/
theorem exists_agreeUpTo_subset_of_isOpen {O : Set (ℕ → ℤ × ℤ)} (hO : IsOpen O)
    {L : ℕ → ℤ × ℤ} (hL : L ∈ O) : ∃ m, ∀ g, AgreeUpTo g L m → g ∈ O := by
  rw [isOpen_pi_iff] at hO
  obtain ⟨I, u, hu, hsub⟩ := hO L hL
  refine ⟨I.sup id, fun g hg => hsub ?_⟩
  intro i hi
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
  rw [hg i hle]
  exact (hu i hi).2

/-- Infimum of a rooted upper class cut at `E`: prefixes of `L` are approached. -/
theorem exists_mem_agreeUpTo_of_ideal_inf {ω : Config} {x : ℤ × ℤ}
    (hω : IsMetricConfig ω) (hRc : IsCompact (rays ω x))
    {E L U : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x)
    (hEL : EndsCCW E L U) (S : Set (ℕ → ℤ × ℤ))
    (hS : ∀ g ∈ S, g ∈ rays ω x ∧ EndsIcc L U g) (hUS : U ∈ S)
    (h1 : ∀ g ∈ S, L = g ∨ EndsCCW E L g)
    (h2 : ∀ h ∈ rays ω x, EndsIcc L U h → (∀ g ∈ S, h = g ∨ EndsCCW E h g) →
      h = L ∨ EndsCCW E h L) (m : ℕ) : ∃ g ∈ S, AgreeUpTo g L m := by
  have ⟨hELne, hLUne, hEUne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hEL
  have hEcL := rayCode_ne_of_ne hω hE hL hELne
  have hEcU := rayCode_ne_of_ne hω hE hU hEUne
  have hLcU := rayCode_ne_of_ne hω hL hU hLUne
  have hcutLU : cutRayCode E L < cutRayCode E U :=
    (endsCCW_iff_cutRayCode_lt hω hE hL hU hEcL hEcU hLcU).1 hEL
  have hEnotR : ∀ g ∈ cutRaySector ω x E L U, rayCode E ≠ rayCode g := by
    intro g hg hc
    exact not_mem_cutRayCodeIcc_cut hEcL hEcU hcutLU
      ((eq_of_rayCode_eq_of_mem_rays hω hE hg.1 hc) ▸ hg.2)
  have hcut_eq_of (g v : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (hv : v ∈ rays ω x)
      (hgR : rayCode E ≠ rayCode g) (hvR : rayCode E ≠ rayCode v) :
      (g = v ∨ EndsCCW E g v) ↔ cutRayCode E g ≤ cutRayCode E v := by
    constructor
    · rintro (rfl | h)
      · exact le_rfl
      · exact le_of_lt
          ((endsCCW_iff_cutRayCode_lt hω hE hg hv hgR hvR
            (rayCode_ne_of_ne hω hg hv (AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne h).2.1)).1 h)
    · intro h
      rcases h.lt_or_eq with h | h
      · right
        have hne : rayCode g ≠ rayCode v := fun hc => by
          rw [cutRayCode_eq_iff.mpr hc] at h; exact lt_irrefl _ h
        exact (endsCCW_iff_cutRayCode_lt hω hE hg hv hgR hvR hne).2 h
      · left
        exact eq_of_rayCode_eq_of_mem_rays hω hg hv (cutRayCode_eq_iff.mp h)
  have hSR : S ⊆ cutRaySector ω x E L U := fun g hg =>
    subset_cutRaySector_of_endsIcc hω hE hL hU hEL ⟨(hS g hg).1, (hS g hg).2⟩
  have hcomp := isCompact_cutRaySector hRc hEcL hEcU hcutLU
  refine exists_mem_agreeUpTo_of_cutInfimum hω E (cutRaySector ω x E L U) S hcomp
    hcomp.isClosed hSR ⟨U, hUS⟩ hEnotR hL (fun g hg => hg.1) hEcL ?_ ?_ m
  · intro g hg
    exact (hcut_eq_of L g hL (hS g hg).1 hEcL
      (hEnotR g (hSR hg))).1 (h1 g hg)
  · intro g hg hlb
    have hgE := hEnotR g hg
    have hicc := endsIcc_of_mem_cutRayCodeIcc hω hE hL hU hg.1 hEL hg.2
    have := h2 g hg.1 hicc (fun v hv =>
      (hcut_eq_of g v hg.1 (hS v hv).1 hgE (hEnotR v (hSR hv))).2 (hlb v hv))
    exact (hcut_eq_of g L hg.1 hL hgE hEcL).1 (by
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr h) |> fun h => h

end AhlbergHoffman.A2.PartB.GapSetAux
