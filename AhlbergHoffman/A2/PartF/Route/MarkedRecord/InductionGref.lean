/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarDictionary
public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartE.Route.VertexKey

/-!
# The reference-line contradiction

On the positive record measure the forward trajectory is identified
with the reference ray. The liminf trajectory coalesces
with the side ray, contradicting the strict order of the reference end.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F867 (hF857 : Stmt.F857) (hF861 : Stmt.F861)
    (hF866 : Stmt.F866) (hF862 : Stmt.F862) (hF855 : Stmt.F855)
    (hF838 : Stmt.F838) (hF856 : Stmt.F856) : Stmt.F867 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ
  by_contra hne
  have hpos := pos_iff_ne_zero.mpr hne
  obtain ⟨R₀, hR₀⟩ := (hF857 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hpos).1
  have hs := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hpos
  have := hs.1
  have hrpos := (hF861 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hpos R₀ hR₀).2
  let ν := markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hrpos.ne'
  have hac : ν ≪ markedSideMeasure P μ C J O Ms Xb D G M ι σ := cond_absolutelyContinuous
  have hacM : ν ≪ markedMeasure P μ J O Ms Xb D M :=
    hac.trans (cond_absolutelyContinuous.trans cond_absolutelyContinuous)
  have hm := (hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hpos R₀ hR₀).1.1
  have he := (hF866 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hpos R₀ hR₀
    (hm.mk _) hm.measurable_mk hm.ae_eq_mk.symm).2.2.2
  have hw := (hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ).2.2
  have ho := hF838 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι
  have hsν : ∀ᵐ ξ ∂ν, ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ := hac.ae_le hs.2.1
  have hf : ∀ᵐ ξ ∂ν, False := by
    filter_upwards [hsν, he, hacM.ae_le hw, hacM.ae_le ho] with ξ hξ he hw ho
    have hg : ξ ∈ markedGood P μ C J O Ms Xb D G := by
      cases ι <;> exact hξ.1.1
    obtain ⟨hl, hu, hleft, hright, -⟩ := hg.2
    have hv := (hw hξ 0 0).1
    have hcoal : ∀ (h : markedSideDomain C J O D σ ξ),
        Coalesce (refRay O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0))
          (markedSideRay C J O D G σ ξ 0 h) := by
      intro h
      have hall : ∀ m n : ℤ, Coalesce (markedSideRay C J O D G σ ξ m h)
          (markedSideRay C J O D G σ ξ n h) := by
        cases σ
        · exact hleft
        · exact hright
      have ht := MarkedRecordAux.markedLimInf_coalesce σ ξ h hall hv 0
      have heq : markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h)
          (markedW C J O D G σ ξ 0) = refRay O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) :=
        funext (he h)
      rwa [heq] at ht
    have hρ := hg.1.1.2.1
    have href : Coalesce (refRay O ι ξ.ρ ξ.ω 0)
        (refRay O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0)) := by
      cases ι
      · exact hρ.2.2.2.2 0 _
      · exact hρ.2.2.2.1 0 _
    have hn := ho hξ.1 hl hu
    cases σ
    · exact hn.2.1 (PartA.coalesce_symmetric (PartA.coalesce_trans href (hcoal hu)))
    · exact hn.1 (PartA.coalesce_symmetric (PartA.coalesce_trans href (hcoal hl)))
  exact hf.exists.elim (fun _ h => h)

end AhlbergHoffman.A2.PartF
