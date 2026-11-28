/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.CutOrder
public import AhlbergHoffman.A2.Core.Wedge

/-!
# Compactness of a rooted interval of ends
-/

@[expose] public section

open Set Topology

namespace AhlbergHoffman.A2.PartB.GapSetAux

open AhlbergHoffman.Planar

/-- Rays with the same root and the same planar ray code are equal. -/
theorem eq_of_rayCode_eq_of_mem_rays {ω : Config} {x : ℤ × ℤ} {g h : ℕ → ℤ × ℤ}
    (hω : IsMetricConfig ω) (hg : g ∈ rays ω x) (hh : h ∈ rays ω x)
    (hcode : rayCode g = rayCode h) : g = h :=
  eq_of_rayCode_eq (Glue.isRay_planar hω.1 hg.2).adj (Glue.isRay_planar hω.1 hh.2).adj
    (hg.1.trans hh.1.symm) hcode

/-- Strict rooted circular order places a ray in the corresponding closed interval of the cut order. -/
theorem mem_cutRayCodeIcc_of_endsCCW {ω : Config} {x : ℤ × ℤ}
    {E L U g : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hg : g ∈ rays ω x)
    (hEL : EndsCCW E L U) (hLgU : EndsCCW L g U) :
    g ∈ cutRayCodeIcc E L U := by
  have ⟨hELne, hLUne, hEUne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hEL
  have ⟨hLg, hgU, _⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hLgU
  have hEcodeL : rayCode E ≠ rayCode L := by
    intro h
    exact hELne (eq_of_rayCode_eq_of_mem_rays hω hE hL h)
  have hEcodeU : rayCode E ≠ rayCode U := by
    intro h
    exact hEUne (eq_of_rayCode_eq_of_mem_rays hω hE hU h)
  have hLcodeU : rayCode L ≠ rayCode U := by
    intro h
    exact hLUne (eq_of_rayCode_eq_of_mem_rays hω hL hU h)
  have hLcodeG : rayCode L ≠ rayCode g := by
    intro h
    exact hLg (eq_of_rayCode_eq_of_mem_rays hω hL hg h)
  have hGcodeU : rayCode g ≠ rayCode U := by
    intro h
    exact hgU (eq_of_rayCode_eq_of_mem_rays hω hg hU h)
  have hcut : cutRayCode E L < cutRayCode E U :=
    (endsCCW_iff_cutRayCode_lt hω hE hL hU hEcodeL hEcodeU hLcodeU).1 hEL
  have hinner : cutRayCode L g < cutRayCode L U :=
    (endsCCW_iff_cutRayCode_lt hω hL hg hU hLcodeG hLcodeU hGcodeU).1 hLgU
  let ρ := rayCode
  by_cases heL : ρ E < ρ L
  · by_cases heU : ρ E < ρ U
    · have hLUraw : ρ L < ρ U := by
        simpa [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex] using hcut
      by_cases hLgRaw : ρ L < ρ g
      · have hUgRaw : ρ g < ρ U := by
          simpa [cutRayCode, ρ, hLgRaw, hLUraw, Prod.Lex.toLex_lt_toLex] using hinner
        have hEgRaw : ρ E < ρ g := lt_trans heL hLgRaw
        simpa [cutRayCodeIcc, cutRayCode, ρ, heL, heU, hEgRaw,
          Prod.Lex.toLex_le_toLex] using
          (show ρ L ≤ ρ g ∧ ρ g ≤ ρ U from ⟨le_of_lt hLgRaw, le_of_lt hUgRaw⟩)
      · have hgLRaw : ρ g < ρ L := lt_of_le_of_ne (le_of_not_gt hLgRaw) (Ne.symm hLcodeG)
        have hnotLg : ¬ ρ L < ρ g := not_lt_of_ge (le_of_lt hgLRaw)
        have hbad : ¬ cutRayCode L g < cutRayCode L U := by
          simp [cutRayCode, ρ, hnotLg, hLUraw, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
        exact (hbad hinner).elim
    · have hUE : ρ U < ρ E := lt_of_le_of_ne (le_of_not_gt heU) (Ne.symm hEcodeU)
      by_cases hLgRaw : ρ L < ρ g
      · have hEgRaw : ρ E < ρ g := lt_trans heL hLgRaw
        simpa [cutRayCodeIcc, cutRayCode, ρ, heL, heU, hEgRaw,
          Prod.Lex.toLex_le_toLex] using
          (le_of_lt hLgRaw : ρ L ≤ ρ g)
      · have hgLRaw : ρ g < ρ L := lt_of_le_of_ne (le_of_not_gt hLgRaw) (Ne.symm hLcodeG)
        have hLUraw : ρ U < ρ L := lt_trans hUE heL
        have hnotLgRaw : ¬ ρ L < ρ g := not_lt_of_ge (le_of_lt hgLRaw)
        have hnotLUraw : ¬ ρ L < ρ U := not_lt_of_ge (le_of_lt hLUraw)
        have hgURaw : ρ g < ρ U := by
          simpa [cutRayCode, ρ, hnotLgRaw, hnotLUraw,
            Prod.Lex.toLex_lt_toLex] using hinner
        have hgE : ¬ ρ E < ρ g := not_lt_of_ge (le_of_lt (lt_trans hgURaw hUE))
        simpa [cutRayCodeIcc, cutRayCode, ρ, heL, heU, hgE,
          Prod.Lex.toLex_le_toLex] using
          (le_of_lt hgURaw : ρ g ≤ ρ U)
  · have hLE : ρ L < ρ E := lt_of_le_of_ne (le_of_not_gt heL) (Ne.symm hEcodeL)
    by_cases heU : ρ E < ρ U
    · have hbad : ¬ cutRayCode E L < cutRayCode E U := by
        simp [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
      exact (hbad hcut).elim
    · have hUE : ρ U < ρ E := lt_of_le_of_ne (le_of_not_gt heU) (Ne.symm hEcodeU)
      have hLUraw : ρ L < ρ U := by
        simpa [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex] using hcut
      by_cases hLgRaw : ρ L < ρ g
      · have hUgRaw : ρ g < ρ U := by
          simpa [cutRayCode, ρ, hLgRaw, hLUraw, Prod.Lex.toLex_lt_toLex] using hinner
        have hgE : ¬ ρ E < ρ g := not_lt_of_ge (le_of_lt (lt_trans hUgRaw hUE))
        simpa [cutRayCodeIcc, cutRayCode, ρ, heL, heU, hgE,
          Prod.Lex.toLex_le_toLex] using
          (show ρ L ≤ ρ g ∧ ρ g ≤ ρ U from ⟨le_of_lt hLgRaw, le_of_lt hUgRaw⟩)
      · have hgLRaw : ρ g < ρ L := lt_of_le_of_ne (le_of_not_gt hLgRaw) (Ne.symm hLcodeG)
        have hnotLg : ¬ ρ L < ρ g := not_lt_of_ge (le_of_lt hgLRaw)
        have hbad : ¬ cutRayCode L g < cutRayCode L U := by
          simp [cutRayCode, ρ, hnotLg, hLUraw, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
        exact (hbad hinner).elim

/-- The exterior cut point is outside an interval whose endpoints occur strictly in order. -/
theorem not_mem_cutRayCodeIcc_cut {E L U : ℕ → ℤ × ℤ}
    (hEL : rayCode E ≠ rayCode L) (hEU : rayCode E ≠ rayCode U)
    (hLU : cutRayCode E L < cutRayCode E U) : E ∉ cutRayCodeIcc E L U := by
  classical
  let ρ := rayCode
  have hEE : ¬ ρ E < ρ E := lt_irrefl _
  by_cases heL : ρ E < ρ L
  · by_cases heU : ρ E < ρ U
    · intro h
      have hnot : ¬ cutRayCode E E ≤ cutRayCode E U := by
        simp [cutRayCode, ρ, heU, hEE, Prod.Lex.toLex_le_toLex, Bool.le_iff_imp]
      exact hnot h.2
    · have hUE : ρ U < ρ E := lt_of_le_of_ne (le_of_not_gt heU) (Ne.symm hEU)
      intro h
      have hEU' : ρ E ≤ ρ U := by
        simpa [cutRayCode, ρ, heU, hEE, Prod.Lex.toLex_le_toLex] using h.2
      exact (not_le_of_gt hUE) hEU'
  · have hLE : ρ L < ρ E := lt_of_le_of_ne (le_of_not_gt heL) (Ne.symm hEL)
    by_cases heU : ρ E < ρ U
    · have hbad : ¬ cutRayCode E L < cutRayCode E U := by
        simp [cutRayCode, ρ, heL, heU, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
      exact (hbad hLU).elim
    · have hUE : ρ U < ρ E := lt_of_le_of_ne (le_of_not_gt heU) (Ne.symm hEU)
      intro h
      have hEU' : ρ E ≤ ρ U := by
        simpa [cutRayCode, ρ, heU, hEE, Prod.Lex.toLex_le_toLex] using h.2
      exact (not_le_of_gt hUE) hEU'

/-- The rays at a root in the interval between `L` and `U`, cut at `E`. -/
def cutRaySector (ω : Config) (x : ℤ × ℤ) (E L U : ℕ → ℤ × ℤ) :
    Set (ℕ → ℤ × ℤ) := rays ω x ∩ cutRayCodeIcc E L U

/-- The cut sector is compact when the full rooted ray space is compact. -/
theorem isCompact_cutRaySector {ω : Config} {x : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ}
    (hR : IsCompact (rays ω x))
    (hEL : rayCode E ≠ rayCode L) (hEU : rayCode E ≠ rayCode U)
    (hLU : cutRayCode E L < cutRayCode E U) : IsCompact (cutRaySector ω x E L U) := by
  exact hR.inter_right (isClosed_cutRayCodeIcc hEL hEU hLU)

/-- An inclusive rooted interval is contained in the corresponding cut-code interval. -/
theorem mem_cutRayCodeIcc_of_endsIcc {ω : Config} {x : ℤ × ℤ}
    {E L U g : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hg : g ∈ rays ω x)
    (hEL : EndsCCW E L U) (hsector : EndsIcc L U g) :
    g ∈ cutRayCodeIcc E L U := by
  have ⟨hELne, hLUne, hEUne⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne hEL
  have hEcodeL : rayCode E ≠ rayCode L := by
    intro h
    exact hELne (eq_of_rayCode_eq_of_mem_rays hω hE hL h)
  have hEcodeU : rayCode E ≠ rayCode U := by
    intro h
    exact hEUne (eq_of_rayCode_eq_of_mem_rays hω hE hU h)
  have hLcodeU : rayCode L ≠ rayCode U := by
    intro h
    exact hLUne (eq_of_rayCode_eq_of_mem_rays hω hL hU h)
  have hcut : cutRayCode E L < cutRayCode E U :=
    (endsCCW_iff_cutRayCode_lt hω hE hL hU hEcodeL hEcodeU hLcodeU).1 hEL
  rcases hsector with hcoL | hcoU | hstrict
  · have hEq : g = L := eq_of_coalesce_of_mem_rays hω hg hL hcoL
    subst g
    exact ⟨le_rfl, le_of_lt hcut⟩
  · have hEq : g = U := eq_of_coalesce_of_mem_rays hω hg hU hcoU
    subst g
    exact ⟨le_of_lt hcut, le_rfl⟩
  · exact mem_cutRayCodeIcc_of_endsCCW hω hE hL hU hg hEL hstrict

/-- Every ray in the rooted end interval lies in the compact cut sector. -/
theorem subset_cutRaySector_of_endsIcc {ω : Config} {x : ℤ × ℤ}
    {E L U : ℕ → ℤ × ℤ} (hω : IsMetricConfig ω)
    (hE : E ∈ rays ω x) (hL : L ∈ rays ω x) (hU : U ∈ rays ω x)
    (hEL : EndsCCW E L U) :
    {g | g ∈ rays ω x ∧ EndsIcc L U g} ⊆ cutRaySector ω x E L U := by
  intro g hg
  refine ⟨hg.1, ?_⟩
  exact mem_cutRayCodeIcc_of_endsIcc hω hE hL hU hg.1 hEL hg.2

end AhlbergHoffman.A2.PartB.GapSetAux
