/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicGeometry
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain
public import AhlbergHoffman.Bigeo.Core.Paths

/-!
# Bin intervals and separation of slopes

Smooth reduction excludes both bin endpoints;
the label characterizations then identify the two closed cut intervals with the open bin.
The separation of the reference slope keeps the reference end outside both chart arcs.
The separation of slopes by bins follows from coordinate injectivity and accumulation:
a surviving slope different from the target is excluded by a net endpoint
or a net point supplied by one-sided accumulation.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace QbiAux

theorem openBin_of_closedBin_of_not_mem_net {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hc : J.C1 μ) {α β ρ : Slope} (hα : α ∈ Q) (hβ : β ∈ Q)
    (hαJ : α ∈ J.arc μ) (hβJ : β ∈ J.arc μ)
    (hρ : ρ ∈ J.closedBin μ α β) (hn : ρ ∉ Q) : ρ ∈ J.openBin μ α β := by
  have inj {r s : Slope} (hr : r ∈ J.arc μ) (hs : s ∈ J.arc μ)
      (he : Chart.r r = Chart.r s) : r = s :=
    ConeConfinementAux.eq_of_chart_r_eq hr.1 hs.1
      (fun u hu => ConeConfinementAux.contact_vertical_pos hc hr hu)
      (fun u hu => ConeConfinementAux.contact_vertical_pos hc hs hu) he
  exact ⟨hρ.1, lt_of_le_of_ne hρ.2.1 (fun he => hn ((inj hαJ hρ.1 he) ▸ hα)),
    lt_of_le_of_ne hρ.2.2 (fun he => hn ((inj hρ.1 hβJ he).symm ▸ hβ))⟩

end QbiAux

theorem Route.F300 (hF138 : Stmt.F138) (hF211 : Stmt.F211) (hF212 : Stmt.F212)
    (hF208 : Stmt.F208) : Stmt.F300 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ
  obtain ⟨hα, hαJ, hβ, hβJ, hlt⟩ := hαβ
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ
  have he := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ (hC _ (hQ.1 heQ)).1
  obtain ⟨hout, hnout⟩ := OneSidedLimitsAux.reference_outside_chart he hsep
  have hbne : β ≠ J.rStar := fun hh => hout (hh ▸ hβJ)
  have hnbne : -β ≠ J.rStar := by
    intro hh
    exact hnout (show -J.rStar ∈ J.arc μ by simpa only [← hh, neg_neg] using hβJ)
  have hnbQ := ConeConfinementAux.neg_mem_slopeNet hQ hβ
  filter_upwards [hF138 P hP hμ hQ, hF211 P hP hμ hQ hC hJ,
    hF212 P hP hμ hQ hC hJ,
    PartA.ae_not_coalesce_of_slopes_ne (hC β (hQ.1 hβ)).1 (hC _ (hQ.1 heQ)).1 hbne,
    PartA.ae_not_coalesce_of_slopes_ne (hC (-β) (hQ.1 hnbQ)).1
      (hC _ (hQ.1 heQ)).1 hnbne] with ω hs hpos hneg hb hnb x
  refine ⟨hb x x, hnb x x, ?_⟩
  intro pfx hpfx q
  have arms (hq : IsBigeodesic ω q) (h0 : q 0 = x) :
      (fun n : ℕ => q n) ∈ rays ω x ∧ (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x := by
    subst x
    exact ⟨Bigeo.upperArm_mem_rays hq, Bigeo.lowerArm_mem_rays hq⟩
  constructor
  · rintro ⟨h0, hi, hbi, ⟨ρ, hρ, hl⟩, hpre⟩
    have hsm := hs q hi hbi ρ hl
    have hrays := arms hbi h0
    refine ⟨h0, hi, hbi, hpre, ?_, ?_⟩
    · exact (hpos x α ⟨hα, hαJ⟩ β ⟨hβ, hβJ⟩ hlt _ hrays.1).mpr
        ⟨ρ, ⟨hsm.1.1, hρ.1, hρ.2.1.le, hρ.2.2.le⟩, hl⟩
    · apply (hneg x α ⟨hα, hαJ⟩ β ⟨hβ, hβJ⟩ hlt _ hrays.2).mpr
      exact ⟨-ρ, hsm.2.2.1.1, by simpa only [neg_neg] using
        (show ρ ∈ J.closedBin μ α β from ⟨hρ.1, hρ.2.1.le, hρ.2.2.le⟩), hsm.2.1.1⟩
  · rintro ⟨h0, hi, hbi, hpre, hcut, hcutneg⟩
    obtain ⟨ρ, hρ, hl⟩ := (hpos x α ⟨hα, hαJ⟩ β ⟨hβ, hβJ⟩ hlt _
      (arms hbi h0).1).mp hcut
    have hsm := (hs q hi hbi ρ hl).1
    have hn : ρ ∉ Q := fun hh => hsm.2 (Or.inr hh)
    exact ⟨h0, hi, hbi, ⟨ρ, QbiAux.openBin_of_closedBin_of_not_mem_net
      hJ.2.2.2.2.2 hα hβ hαJ hβJ hρ.2 hn, hl⟩, hpre⟩

/-- Rational bins separate every slope of the slope set from any other interior point. -/
theorem Route.F304 (hF231 : Stmt.F231) (hF213 : Stmt.F213) : Stmt.F304 := by
  intro P _ hP μ hμ Q hQ J hJ ρ hρ
  have hρJ := J.int_subset_arc μ hρ
  have hlJ : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hrJ : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  obtain ⟨e, he⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2
  have inj {a b : Slope} (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ)
      (hh : Chart.r a = Chart.r b) : a = b := by
    have hab : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Subtype.ext (by rw [he, he, hh])
    exact congrArg Subtype.val (e.injective hab)
  have bounds (a : Slope) (ha : a ∈ J.arc μ) :
      Chart.r J.ρl ≤ Chart.r a ∧ Chart.r a ≤ Chart.r J.ρr := by
    simpa only [he, mem_Icc] using (e ⟨a, ha⟩).property
  have hρl : ρ ≠ J.ρl := by
    intro hh
    have hn := hρ.2
    rw [hh] at hn
    exact (PartA.slopeCCW_pairwise_ne hn).2.1 rfl
  have hρr : ρ ≠ J.ρr := by
    intro hh
    have hn := hρ.2
    rw [hh] at hn
    exact (PartA.slopeCCW_pairwise_ne hn).1 rfl
  have hlo : Chart.r J.ρl < Chart.r ρ :=
    lt_of_le_of_ne (bounds ρ hρJ).1 (fun hh => hρl (inj hlJ hρJ hh).symm)
  have hhi : Chart.r ρ < Chart.r J.ρr :=
    lt_of_le_of_ne (bounds ρ hρJ).2 (fun hh => hρr (inj hρJ hrJ hh))
  have unique (σ : Slope) (hσD : σ ∈ slopeSet P)
      (hall : ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ,
        Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ → σ ∈ J.openBin μ q₁ q₂) : σ = ρ := by
    have hσ := hall _ ⟨hJ.1, hlJ⟩ _ ⟨hJ.2.1, hrJ⟩ hlo hhi
    have hσint : σ ∈ J.int μ := by
      refine ⟨hσ.1.1, ?_⟩
      rcases hσ.1.2 with hh | hh | hh
      · exact False.elim ((ne_of_lt hσ.2.1) (congrArg Chart.r hh).symm)
      · exact False.elim ((ne_of_lt hσ.2.2) (congrArg Chart.r hh))
      · exact hh
    have hacc : σ ∉ Q → σ ∈ accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J := by
      intro hn
      have hf := hF213 P hP hμ hQ hJ
      by_contra hh
      rcases not_and_or.mp hh with hh | hh
      · exact hn (hf.2.1 ⟨⟨hσD, hσint⟩, hh⟩).1
      · exact hn (hf.2.2 ⟨⟨hσD, hσint⟩, hh⟩).1
    apply inj hσ.1 hρJ
    rcases lt_trichotomy (Chart.r σ) (Chart.r ρ) with hh | hh | hh
    · exfalso
      obtain ⟨a, ha, hsa, har⟩ : ∃ a ∈ Q ∩ J.arc μ, Chart.r σ ≤ Chart.r a ∧ Chart.r a < Chart.r ρ := by
        by_cases hn : σ ∈ Q
        · exact ⟨σ, ⟨hn, hσ.1⟩, le_rfl, hh⟩
        · obtain ⟨a, ha, hsa, har⟩ := (hacc hn).2.2.2
            (Chart.r ρ - Chart.r σ) (sub_pos.mpr hh)
          exact ⟨a, ha, hsa.le, by linarith⟩
      exact (not_lt_of_ge hsa) (hall a ha _ ⟨hJ.2.1, hrJ⟩ har hhi).2.1
    · exact hh
    · exfalso
      obtain ⟨b, hb, hrb, hbs⟩ : ∃ b ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r b ∧ Chart.r b ≤ Chart.r σ := by
        by_cases hn : σ ∈ Q
        · exact ⟨σ, ⟨hn, hσ.1⟩, hh, le_rfl⟩
        · obtain ⟨b, hb, hrb, hbs⟩ := (hacc hn).1.2.2
            (Chart.r σ - Chart.r ρ) (sub_pos.mpr hh)
          exact ⟨b, hb, by linarith, hbs.le⟩
      exact (not_lt_of_ge hbs) (hall _ ⟨hJ.1, hlJ⟩ b hb hlo hrb).2.2
  constructor
  · intro hρD
    ext σ
    constructor
    · intro hh
      exact mem_singleton_iff.mpr (unique σ hh.1 hh.2)
    · rintro rfl
      exact ⟨hρD, fun _ _ _ _ h₁ h₂ => ⟨hρJ, h₁, h₂⟩⟩
  · intro hn
    apply eq_empty_iff_forall_notMem.mpr
    intro σ hh
    exact hn ((unique σ hh.1 hh.2) ▸ hh.1)

end AhlbergHoffman.A2.PartF
