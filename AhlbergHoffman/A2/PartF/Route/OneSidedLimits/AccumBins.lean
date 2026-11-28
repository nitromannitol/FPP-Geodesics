/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Chart.DomainNet
public import AhlbergHoffman.A2.PartC.Barrier.CornerOrder

/-!
# Closed chart bins as circular intervals

Deterministic coordinate facts for the label characterization. The chart
coordinate increases clockwise, so its closed bins are counterclockwise
intervals with the endpoints reversed.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF.OneSidedLimitsAux

open PartA

theorem chart_angle_bounds {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (hr : IsSupporting μ J.ρr)
    {ρ : Slope} (hρ : ρ ∈ J.arc μ) :
    slopeAngle J.ρl J.ρr ≤ slopeAngle J.ρl ρ ∧ slopeAngle J.ρl ρ ≤ 2 * Real.pi := by
  have hself := (slopeAngle_eq_two_pi_iff hl hl).mpr rfl
  refine ⟨?_, (slopeAngle_mem (q := J.ρl) hρ.1).2⟩
  rcases hρ.2 with he | he | ho
  · rw [he, hself]
    exact (slopeAngle_mem (q := J.ρl) hr).2
  · rw [he]
  · have hc := (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hr hρ.1 hl).mp ho
    rw [hself] at hc
    have hrb := (slopeAngle_mem (q := J.ρl) hr).2
    rcases hc with hc | hc | hc
    · exact hc.1.le
    · linarith only [hc.2, hrb]
    · linarith only [hc.1, hrb]

theorem chart_r_lt_iff_angle (hF230 : Stmt.F230) {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (hc : J.C1 μ)
    {a b : Slope} (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ) :
    Chart.r a < Chart.r b ↔ slopeAngle J.ρl b < slopeAngle J.ρl a := by
  have hself := (slopeAngle_eq_two_pi_iff hl hl).mpr rfl
  have hdir : ∀ {a b : Slope}, a ∈ J.arc μ → b ∈ J.arc μ →
      slopeAngle J.ρl b < slopeAngle J.ρl a → Chart.r a < Chart.r b := by
    intro a b ha hb ho
    apply hF230 hc a ha b hb
    by_cases he : a = J.ρl
    · refine Or.inl ⟨he, ?_⟩
      intro hbL
      rw [hbL, he] at ho
      exact lt_irrefl _ ho
    · apply Or.inr
      apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hb.1 ha.1 hl).mpr
      rw [hself]
      exact Or.inl ⟨ho, slopeAngle_ne_two_pi hl ha.1 he⟩
  constructor
  · intro hr
    rcases lt_trichotomy (slopeAngle J.ρl b) (slopeAngle J.ρl a) with h | h | h
    · exact h
    · have he := slopeAngle_injective (q := J.ρl) hb.1 ha.1 h
      exact False.elim ((ne_of_lt hr) (congrArg Chart.r he.symm))
    · exact False.elim (not_lt_of_gt hr (hdir hb ha h))
  · exact hdir ha hb

theorem mem_closedBin_iff_cyclic (hF230 : Stmt.F230) {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (hr : IsSupporting μ J.ρr) (hc : J.C1 μ)
    {a b ρ : Slope} (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ)
    (hab : Chart.r a < Chart.r b) (hρ : IsSupporting μ ρ) :
    ρ ∈ J.closedBin μ a b ↔ ρ = b ∨ ρ = a ∨ SlopeCCW b ρ a := by
  have hba := (chart_r_lt_iff_angle hF230 hl hc ha hb).mp hab
  have hself := (slopeAngle_eq_two_pi_iff hl hl).mpr rfl
  constructor
  · rintro ⟨hρJ, har, hrb⟩
    by_cases hρb : ρ = b
    · exact Or.inl hρb
    by_cases hρa : ρ = a
    · exact Or.inr (Or.inl hρa)
    have hinj {s t : Slope} (hs : s ∈ J.arc μ) (ht : t ∈ J.arc μ)
        (he : Chart.r s = Chart.r t) : s = t := by
      apply slopeAngle_injective (q := J.ρl) hs.1 ht.1
      rcases lt_trichotomy (slopeAngle J.ρl s) (slopeAngle J.ρl t) with h | h | h
      · exact False.elim ((ne_of_lt ((chart_r_lt_iff_angle hF230 hl hc ht hs).mpr h)) he.symm)
      · exact h
      · exact False.elim ((ne_of_lt ((chart_r_lt_iff_angle hF230 hl hc hs ht).mpr h)) he)
    have haρ : Chart.r a < Chart.r ρ :=
      lt_of_le_of_ne har (fun he => hρa (hinj ha hρJ he).symm)
    have hρb' : Chart.r ρ < Chart.r b :=
      lt_of_le_of_ne hrb (fun he => hρb (hinj hρJ hb he))
    apply Or.inr ∘ Or.inr
    apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hb.1 hρ ha.1).mpr
    exact Or.inl ⟨(chart_r_lt_iff_angle hF230 hl hc hρJ hb).mp hρb',
      (chart_r_lt_iff_angle hF230 hl hc ha hρJ).mp haρ⟩
  · rintro (rfl | rfl | ho)
    · exact ⟨hb, hab.le, le_rfl⟩
    · exact ⟨ha, le_rfl, hab.le⟩
    have hbetween : slopeAngle J.ρl b < slopeAngle J.ρl ρ ∧
        slopeAngle J.ρl ρ < slopeAngle J.ρl a := by
      have h := (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hb.1 hρ ha.1).mp ho
      rcases h with h | h | h
      · exact h
      · linarith only [h.2, hba]
      · linarith only [h.1, hba]
    have hρJ : ρ ∈ J.arc μ := by
      refine ⟨hρ, Or.inr (Or.inr ?_)⟩
      apply (slopeCCW_iff_cyclic_slopeAngle (q := J.ρl) hr hρ hl).mpr
      rw [hself]
      exact Or.inl ⟨lt_of_le_of_lt (chart_angle_bounds hl hr hb).1 hbetween.1,
        lt_of_lt_of_le hbetween.2 (chart_angle_bounds hl hr ha).2⟩
    exact ⟨hρJ, ((chart_r_lt_iff_angle hF230 hl hc ha hρJ).mpr hbetween.2).le,
      ((chart_r_lt_iff_angle hF230 hl hc hρJ hb).mpr hbetween.1).le⟩

theorem slopeCCW_neg_iff {μ : PlaneNorm} {a b c : Slope}
    (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hc : IsSupporting μ c) :
    SlopeCCW (-a) (-b) (-c) ↔ SlopeCCW a b c := by
  change ArgCCW (slopeNormal (-a)) (slopeNormal (-b)) (slopeNormal (-c)) ↔
    ArgCCW (slopeNormal a) (slopeNormal b) (slopeNormal c)
  have hn (s : Slope) : slopeNormal (-s) = -slopeNormal s := by
    apply Complex.ext <;> simp [slopeNormal]
  rw [hn, hn, hn]
  simpa only [neg_one_mul] using PartC.Barrier.argCCW_mul_left_iff (c := (-1 : ℂ))
    (by norm_num) (slopeNormal_ne_zero_of_supporting ha)
    (slopeNormal_ne_zero_of_supporting hb) (slopeNormal_ne_zero_of_supporting hc)

theorem neg_mem_closedBin_iff_cyclic (hF230 : Stmt.F230) {μ : PlaneNorm} {J : Chart}
    (hl : IsSupporting μ J.ρl) (hr : IsSupporting μ J.ρr) (hc : J.C1 μ)
    {a b ρ : Slope} (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ)
    (hab : Chart.r a < Chart.r b) (hρ : IsSupporting μ ρ) :
    -ρ ∈ J.closedBin μ a b ↔ ρ = -b ∨ ρ = -a ∨ SlopeCCW (-b) ρ (-a) := by
  have h := mem_closedBin_iff_cyclic hF230 hl hr hc ha hb hab
    (PartC.Barrier.isSupporting_neg hρ)
  have hn := slopeCCW_neg_iff hb.1 (PartC.Barrier.isSupporting_neg hρ) ha.1
  simpa only [neg_neg, neg_eq_iff_eq_neg, ← hn] using h

end AhlbergHoffman.A2.PartF.OneSidedLimitsAux
