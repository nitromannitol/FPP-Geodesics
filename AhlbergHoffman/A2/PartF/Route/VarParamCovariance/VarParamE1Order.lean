/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.ExcessSupEqLimFourEnd
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Excess

/-!
# Order and four-end comparison for rays from different roots

Deterministic ingredients for the upward closure of the plus divergence set.
All comparisons concern ends, so the rays need not have a common root.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

theorem edgeVariation_mono_end {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hle : cutLE C J ω 0 g h) (e : EdgeIndex) :
    edgeVariation C J O ω ρ g e ≤ edgeVariation C J O ω ρ h e := by
  unfold edgeVariation
  refine iSup_le fun N => iSup_le fun f => iSup_le fun hf => iSup_le fun hord => ?_
  exact le_iSup_of_le N (le_iSup_of_le f (le_iSup_of_le hf
    (le_iSup_of_le ⟨hord.1, hord.2.1, hord.2.2.trans hle⟩ le_rfl)))

theorem varValue_mono_end {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hle : cutLE C J ω 0 g h) :
    varValue C J O ω ρ g ≤ varValue C J O ω ρ h :=
  ENNReal.tsum_le_tsum fun e => mul_le_mul_right (edgeVariation_mono_end hle e) _

theorem varValue_eq_of_coalesce {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} {g h : Ray} (hc : Coalesce g h) :
    varValue C J O ω ρ g = varValue C J O ω ρ h :=
  tsum_congr fun e => congrArg (fun v => ENNReal.ofReal (edgeCoeff e) * v)
    (VarParamAux.edgeVariation_eq_of_coalesce hc e)

/-- Every family end is above the plus endpoint, independently of its root. -/
theorem plus_le_family {C : Canon} {J : Chart} {O : OneSided}
    {ω : Config} {ρ : Slope} (hE : GloballyCoalescent (C.G J.rStar ω))
    (hp : GloballyCoalescent (O.Gp ρ ω))
    (hpm : ∀ y, cutLE C J ω y (O.Gp ρ ω y) (O.Gm ρ ω y))
    {g : Ray} (hg : g ∈ varFamily C J O ω ρ) : cutLE C J ω 0 (O.Gp ρ ω 0) g := by
  have transport (y : Vertex) (hle : cutLE C J ω y (O.Gp ρ ω y) g) :
      cutLE C J ω 0 (O.Gp ρ ω 0) g :=
    (PartD.endsLE_congr (hE y 0) (hp y 0) ⟨0, 0, fun _ => rfl⟩).mp hle
  rcases hg.2 with ⟨y, rfl | rfl⟩ | ⟨y, p, -, -, -, hext⟩
  · exact transport y (Or.inl ⟨0, 0, fun _ => rfl⟩)
  · exact transport y (hpm y)
  · rcases hext with h | h
    · exact transport y h.1.2.2.1
    · exact transport y h.1.2.2.1

/-- Four-end comparison with arbitrary roots and specified Busemann cocycles. -/
theorem four_end_cocycle_min {ω : Config} (hω : IsMetricConfig ω)
    {p g h e : Ray} {Bp Bg Bh Be : Cocycle}
    (hp : p ∈ rays ω (p 0)) (hg : g ∈ rays ω (g 0))
    (hh : h ∈ rays ω (h 0)) (he : e ∈ rays ω (e 0))
    (hBp : IsBusemann ω p Bp) (hBg : IsBusemann ω g Bg)
    (hBh : IsBusemann ω h Bh) (hBe : IsBusemann ω e Be)
    (hpg : EndsCCW p g h) (hpe : EndsCCW p h e) (x z : Vertex)
    (hK : 0 ≤ Bp x z - Bh x z) :
    min (Bp x z - Bg x z) (Bp x z - Be x z) ≤ Bp x z - Bh x z := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  have h1 : Bg x z < Bh x z := by
    have := hlt.trans_le (min_le_left _ _)
    linarith only [this]
  have h3 : Be x z < Bh x z := by
    have := hlt.trans_le (min_le_right _ _)
    linarith only [this]
  have ht := PartE.limBusemann_lt_of_endsCCW_four hω hp hg hh he hpg hpe x z hK
  simp only [PartE.limBusemann_eq_of_isBusemann hBp,
    PartE.limBusemann_eq_of_isBusemann hBg, PartE.limBusemann_eq_of_isBusemann hBh,
    PartE.limBusemann_eq_of_isBusemann hBe] at ht
  have hh' := ht (by linarith only [h1]) (by linarith only [h3])
  linarith only [hh']

end VarParamCovarianceAux
end AhlbergHoffman.A2.PartF
