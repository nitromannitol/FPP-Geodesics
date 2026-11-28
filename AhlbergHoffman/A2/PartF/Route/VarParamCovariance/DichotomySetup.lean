/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.VarParam

/-!
# The divergence dichotomy

Nearest nodes leave no node between them;
an interior family value and either one-sided case supply the contradiction.
All inputs from the rest of the proof remain explicit statement hypotheses.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamCovarianceAux

/-- An open interval meeting the node set meets the family values themselves. -/
theorem exists_varValue_in_Ioo {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    {ρ : Slope} {a b : ℝ} (h : (varNodes C J O ω ρ ∩ Ioo a b).Nonempty) :
    ∃ s ∈ Ioo a b, ∃ g ∈ varFamily C J O ω ρ,
      0 ≤ s ∧ varValue C J O ω ρ g = ENNReal.ofReal s := by
  have hn : (varValues C J O ω ρ ∩ Ioo a b).Nonempty := by
    exact closure_nonempty_iff.mp (h.mono isOpen_Ioo.closure_inter)
  obtain ⟨s, hs, hi⟩ := hn
  obtain ⟨h0, g, hg, hv⟩ := hs
  exact ⟨s, hi, g, hg, h0, hv⟩

end VarParamCovarianceAux

theorem Route.F734 (hF708 : Stmt.F708) (hF709 : Stmt.F709)
    (hF730 : Stmt.F730) (hF731 : Stmt.F731) (hF732 : Stmt.F732)
    (hF733 : Stmt.F733) : Stmt.F734 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ X hX D hD
  filter_upwards [hF708 P hP hμ hQ hC hJ hO Ms X D hD,
    hF709 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ X hX,
    hF730 P hP hμ hQ hC hJ hO Ms X D hD,
    hF731 P hP hμ hQ hC hJ hO Ms X D hD,
    hF732 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ X D hD,
    hF733 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ X D hD]
    with ω hlen hint hup hdown hleft hright
  intro ρ hρ t _ hl hr
  have hL := hlen ρ hρ
  have hI : (varNodes C J O ω ρ ∩ Ioo 0 (D.L ω ρ)).Nonempty := by
    rw [hL.1]
    exact hint ρ hρ
  obtain ⟨s, hs, g, hg, _, hvg⟩ := VarParamCovarianceAux.exists_varValue_in_Ioo hI
  have hm := tMinus_mem C J O ω ρ t hl
  have hp := tPlus_mem D C J O ω ρ t hr
  have hmr := hm.2.2.trans hp.2.1
  have up : ∀ a ∈ varNodes C J O ω ρ, ∀ b ∈ varNodes C J O ω ρ,
      a ≤ b → a ∈ D.divPlus C J O ω ρ → b ∈ D.divPlus C J O ω ρ := by
    intro a ha b hb hab hd
    rcases hab.eq_or_lt with he | he
    · exact he ▸ hd
    · exact hup ρ hρ a ha b hb he hd
  have down : ∀ a ∈ varNodes C J O ω ρ, ∀ b ∈ varNodes C J O ω ρ,
      a ≤ b → b ∈ D.divMinus C J O ω ρ → a ∈ D.divMinus C J O ω ρ := by
    intro a ha b hb hab hd
    rcases hab.eq_or_lt with he | he
    · exact he.symm ▸ hd
    · exact hdown ρ hρ a ha b hb he hd
  have outside : ∀ u ∈ varNodes C J O ω ρ,
      u ≤ tMinus C J O ω ρ t hl ∨ tPlus D C J O ω ρ t hr ≤ u := by
    intro u hu
    have hbounds := hL.2.1 hu
    by_cases hut : u ≤ t
    · exact Or.inl (le_tMinus C J O ω ρ t hl ⟨hu, hbounds.1, hut⟩)
    · exact Or.inr (tPlus_le D C J O ω ρ t hr ⟨hu, le_of_not_ge hut, hbounds.2⟩)
  by_cases hplus : tMinus C J O ω ρ t hl ∈ D.divPlus C J O ω ρ
  · exact Or.inl (pair_subset_iff.mpr ⟨hplus, up _ hm.1 _ hp.1 hmr hplus⟩)
  by_cases hminus : tPlus D C J O ω ρ t hr ∈ D.divMinus C J O ω ρ
  · exact Or.inr (pair_subset_iff.mpr ⟨down _ hm.1 _ hp.1 hmr hminus, hminus⟩)
  have impossible : ¬ (D.divPlus C J O ω ρ ∩ D.divMinus C J O ω ρ).Nonempty := by
    rintro ⟨u, hu, hv⟩
    rcases outside u hu.1 with he | he
    · exact hplus (up u hu.1 _ hm.1 he hu)
    · exact hminus (down _ hp.1 u hu.1 he hv)
  have hsK : s ∈ varNodes C J O ω ρ :=
    varValues_subset_varNodes C J O ω ρ ⟨hs.1.le, g, hg, hvg⟩
  rcases outside s hsK with he | he
  · have hsnot : s ∉ D.divPlus C J O ω ρ := fun h => hplus (up s hsK _ hm.1 he h)
    exact (impossible (hleft ρ hρ g hg s hs.1 hs.2 hvg hsnot)).elim
  · have hsnot : s ∉ D.divMinus C J O ω ρ := fun h => hminus (down _ hp.1 s hsK he h)
    exact (impossible (hright ρ hρ g hg s hs.1 hs.2 hvg hsnot)).elim

end AhlbergHoffman.A2.PartF
