/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicBins
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicLabels
public import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order

/-!
# The label characterization of a closed cut interval

All rays have circular labels by gap emptiness in `PartE`.
Interior labels are compared by their defining strict circular inequalities;
the countable endpoint slopes are handled by fixed-slope uniqueness.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartA

namespace OneSidedLimitsAux

theorem endsCCW_of_cut_interval {e a b g : Ray}
    (hbe : ¬ Coalesce b e) (hbg : ¬ Coalesce b g) (hga : ¬ Coalesce g a)
    (hlo : PartD.EndsLE e b g) (hhi : PartD.EndsLE e g a) : EndsCCW b g a := by
  have h1 : EndsCCW e b g := by
    rcases hlo with h | h | h
    · exact False.elim (hbg h)
    · exact False.elim (hbe h)
    · exact h
  have h2 : EndsCCW e g a := by
    rcases hhi with h | h | h
    · exact False.elim (hga h)
    · exact False.elim (PartB.B10.not_coalesce_outer h1 (coalesce_symmetric h))
    · exact h
  exact PartB.B10.inner h1 h2

end OneSidedLimitsAux

theorem Route.F211 (hF210 : Stmt.F210) (hF230 : Stmt.F230) (hF208 : Stmt.F208) : Stmt.F211 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hG : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  have hskel := OneSidedLimitsAux.slopeNet_isLabelSkeleton hQ hJ.1
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ
  have he := isSupporting_of_isCanonicalFamily P hP μ hμ (hG _ heQ)
  have hout := (OneSidedLimitsAux.reference_outside_chart he hsep).1
  have hbase := OneSidedLimitsAux.reference_chart_order hJ he hout
  have hlin : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x : Vertex, BusemannLinearTo ω (C.G q ω x) q :=
    (ae_ball_iff hQ.2.1).2 (fun q hq => ae_busemannLinearTo_all_roots (hG q hq))
  filter_upwards [hF210 P hP hμ hQ hC hJ,
    OneSidedLimitsAux.ae_all_rays_label_linear P hP hskel hC,
    fixed_slope_uniqueness P hP Q hQ.2.1 C.G hG, hlin]
    with ω hchain hlabels huniq hlinω x α hα β hβ hlt g hg
  have hc := hchain x α hα β hβ hlt
  have hbe : ¬ Coalesce (C.G β ω x) (C.G J.rStar ω x) := by
    intro hh
    exact hc.1.not_endsLE (PartD.EndsLE.trans hc.2.1 (Or.inl hh))
  have hba : EndsCCW (C.G J.rStar ω x) (C.G β ω x) (C.G α ω x) := by
    rcases hc.2.2.1 with ⟨hh, -⟩ | hh
    · exact False.elim (hbe hh)
    · exact hh
  obtain ⟨r, hr, hgr⟩ := hlabels x g hg
  have hrs := isSupporting_of_isCanonicalFamily P hP μ hμ (hC r hr.1).1
  have hbin := OneSidedLimitsAux.mem_closedBin_iff hF230 hJ hbase hα.2 hβ.2 hlt hrs
  have hroot : g 0 = x := hg.1
  constructor
  · intro hh
    refine ⟨r, ⟨hr.1, hbin.mpr ?_⟩, hgr⟩
    by_cases hra : r = α
    · exact Or.inl hra
    by_cases hrb : r = β
    · exact Or.inr (Or.inl hrb)
    apply Or.inr ∘ Or.inr
    have hαβ : β ≠ α := fun he => (ne_of_lt hlt) (congrArg Chart.r he.symm)
    rcases slopeCCW_or_slopeCCW_of_supporting hβ.2.1 hrs hα.2.1
      (fun he => hrb he.symm) hra hαβ with ho | ho
    · exact ho
    · have hrev := hr.2 α hα.1 β hβ.1 ho.rotate
      rw [hroot] at hrev
      have hbg : ¬ Coalesce (C.G β ω x) g := by
        intro hcoal
        exact hrb (slope_eq_of_busemannLinearTo_coalesce hgr (hlinω β hβ.1 x)
          (coalesce_symmetric hcoal))
      have hga : ¬ Coalesce g (C.G α ω x) := by
        intro hcoal
        exact hra (slope_eq_of_busemannLinearTo_coalesce hgr (hlinω α hα.1 x) hcoal)
      have hbetween := OneSidedLimitsAux.endsCCW_of_cut_interval hbe hbg hga hh.1 hh.2
      exact False.elim (hbetween.not_swap hrev.rotate.rotate)
  · rintro ⟨s, hs, hgs⟩
    have hrs' : r = s := busemannLinearTo_unique hgr hgs
    subst s
    rcases hbin.mp hs.2 with hra | hrb | ho
    · have hge := huniq α hα.1 x g hg (hra ▸ hgr)
      rw [hge]
      exact ⟨hc.2.2.1.endsLE, Or.inl (PartB.B07.coalesce_refl _)⟩
    · have hge := huniq β hβ.1 x g hg (hrb ▸ hgr)
      rw [hge]
      exact ⟨Or.inl (PartB.B07.coalesce_refl _), hc.2.2.1.endsLE⟩
    · have hbetween := hr.2 β hβ.1 α hα.1 ho
      rw [hroot] at hbetween
      exact ⟨Or.inr (Or.inr (PartB.B10.outer hba hbetween)),
        Or.inr (Or.inr ((endsCCW_trans hba.rotate.rotate hbetween.rotate.rotate).rotate))⟩

end AhlbergHoffman.A2.PartF
