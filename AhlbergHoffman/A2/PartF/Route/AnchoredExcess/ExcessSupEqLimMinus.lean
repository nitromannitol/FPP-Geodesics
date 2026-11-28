/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.ExcessSupEqLimFourEnd

/-!
# Antitonicity of the minus excess

The mirrored four-end inequality passes to the
monotone excess limits; the reference-cocycle difference diverges.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA
namespace AnchoredExcessAux

theorem self_excessMinus {O : OneSided} {ω : Config} {x : Vertex} {ρ : Slope}
    (h : O.Gm ρ ω x ∈ rays ω x) : canonExcessMinus O ω x ρ (O.Gm ρ ω x) h = 0 := by
  rw [canonExcessMinus_eq_iSup_nat]
  have heq : ∀ n : ℕ, rayDefect ω (O.Gm ρ ω x) x (O.Gm ρ ω x n) h = 0 := by
    intro n
    rw [rayDefect, PartE.rayBusemann_eq_limBusemann, PartE.limBusemann_self_ray h, sub_self]
  simp only [heq, EReal.coe_zero, iSup_const]

end AnchoredExcessAux

 theorem Route.F623 (hF621 : Stmt.F621) (hF618 : Stmt.F618)
    (hF220 : Stmt.F220) (hF208 : Stmt.F208) : Stmt.F623 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ.isChartArc
  have heC := hC J.rStar (hQ.1 heQ)
  have heS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ heC.1
  have hout := (OneSidedLimitsAux.reference_outside_chart heS hsep).1
  filter_upwards [hF621 P hP hμ hQ hC hJ hO, hF618 P hP hμ hQ hC hJ hO,
    hF220 P hP hμ hQ hC hJ hO, heC.2,
    OneSidedLimitsAux.ae_minMax_net hQ hC, ae_isMetricConfig P hP]
    with ω h621 h618 h220 heB hnet hmetric
  intro ρ hρ hρJ x γ γ' hγ hγ' hle
  have hρD := smoothSlopes_subset μ (slopeSet P) Q hρ
  by_cases heq : γ = γ'
  · subst γ'
    exact le_rfl
  by_cases hend : γ' = O.Gm ρ ω x
  · subst γ'
    rw [AnchoredExcessAux.self_excessMinus hγ'.1]
    exact (h618 ρ hρD hρJ x γ hγ).2.2.1
  have hm := (h220 ρ ⟨hρD, hρJ⟩ x).2
  have he := hnet J.rStar heQ x
  have hnc := AnchoredExcessAux.labelled_not_coalesce_reference hout hρJ hγ.2 he.2
  obtain ⟨hcyc, hcyc'⟩ := AnchoredExcessAux.cyclic_of_cut_chain hmetric hγ.1 hγ'.1 hm.1.1
    hnc hle (hm.2 γ' hγ') (Ne.symm heq) hend
  have hcomp : ∀ n : ℕ,
      min (O.Bm ρ ω x (O.Gm ρ ω x n) - PartE.rayBusemann ω γ' x (O.Gm ρ ω x n) hγ'.1)
        (O.Bm ρ ω x (O.Gm ρ ω x n) - C.B J.rStar ω x (O.Gm ρ ω x n)) ≤
      O.Bm ρ ω x (O.Gm ρ ω x n) - PartE.rayBusemann ω γ x (O.Gm ρ ω x n) hγ.1 := by
    intro n
    have h := AnchoredExcessAux.four_end_ray_defect hmetric hm.1.1 he.1 hγ.1 hγ'.1
      hcyc'.rotate hcyc.rotate.rotate (mem_range_self n) (O.Bm ρ ω x (O.Gm ρ ω x n))
    have heqB : PartE.rayBusemann ω (C.G J.rStar ω x) x (O.Gm ρ ω x n) he.1 =
        C.B J.rStar ω x (O.Gm ρ ω x n) := by
      rw [PartE.rayBusemann_eq_limBusemann, PartE.limBusemann_eq_of_isBusemann (heB x)]
    rwa [heqB, min_comm] at h
  have hlim := (h618 ρ hρD hρJ x γ hγ).2.2.2
  have hlim' := (h618 ρ hρD hρJ x γ' hγ').2.2.2
  have href := EReal.tendsto_coe_atTop.comp (h621 ρ hρ hρJ x).2
  have hmin := hlim'.min href
  rw [min_top_right] at hmin
  apply le_of_tendsto_of_tendsto hmin hlim
  exact Eventually.of_forall fun n => by
    change min ((_: ℝ) : EReal) ((_: ℝ) : EReal) ≤ ((_: ℝ) : EReal)
    rcases min_le_iff.mp (hcomp n) with h | h
    · exact min_le_of_left_le (EReal.coe_le_coe_iff.mpr h)
    · exact min_le_of_right_le (EReal.coe_le_coe_iff.mpr h)

end AhlbergHoffman.A2.PartF
