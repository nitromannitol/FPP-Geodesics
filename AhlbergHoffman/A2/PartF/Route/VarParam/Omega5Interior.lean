/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# An interior variation parameter

Apply the two endpoint alternatives to the
Palm bigeodesic. Uniqueness of its Busemann function excludes both endpoints.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF

theorem Route.F709 (hF749 : Stmt.F749) (hF751 : Stmt.F751)
    (hF752 : Stmt.F752) (hF707 : Stmt.F707) : Stmt.F709 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ Xint hXint
  filter_upwards [hF749 P hP hμ hQ hC hJ hO Ms Xint hXint,
    hF751 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint,
    hF752 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ Xint,
    hF707 P hP hμ hQ hC hJ hO Ms Xint] with ω hbi hm hp hn
  intro ρ hρ
  obtain ⟨v, q, hq0, hqi, hq, hl, hlo, hhi⟩ := hbi ρ hρ
  have hex : ∃ g ∈ varFamily C J O ω ρ,
      0 < varValue C J O ω ρ g ∧ varValue C J O ω ρ g < varLength C J O ω ρ := by
    rcases hm ρ hρ v q hq0 hqi hq hl hlo hhi with h | hbm
    · exact h
    rcases hp ρ hρ v q hq0 hqi hq hl hlo hhi with h | hbp
    · exact h
    exact (hρ.1.2.2 (R418.isBusemann_unique hbp hbm)).elim
  obtain ⟨g, hg, hpos, hlt⟩ := hex
  have hfin := (hn ρ hρ).1
  have hgfin : varValue C J O ω ρ g ≠ ⊤ := ne_top_of_lt hlt
  refine ⟨(varValue C J O ω ρ g).toReal,
    varValues_subset_varNodes C J O ω ρ ⟨ENNReal.toReal_nonneg, g, hg,
      (ENNReal.ofReal_toReal hgfin).symm⟩, ?_, ?_⟩
  · exact ENNReal.toReal_pos hpos.ne' hgfin
  · exact (ENNReal.toReal_lt_toReal hgfin hfin).2 hlt

end AhlbergHoffman.A2.PartF
