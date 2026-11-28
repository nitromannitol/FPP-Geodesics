/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement

/-!
# Finite cuts of a rational bin

Consecutive finite cuts give a unique containing bin.
Two-sided accumulation separates every other slope from the limit.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
namespace TwoSidedAux

/-- A finite list of cuts has a unique adjacent pair surrounding a point outside the cuts. -/
theorem exists_unique_adjacent_cuts {A : Type*} (r : A → ℝ) (s : ℕ → A)
    (n : ℕ) (t : ℝ) (hne : ∀ i < n, r (s i) ≠ t)
    (hl : ∃ i < n, r (s i) < t) (hr : ∃ i < n, t < r (s i))
    (hinj : ∀ i j, r (s i) = r (s j) → s i = s j) :
    ∃! p : A × A,
      (∃ a < n, ∃ b < n, s a = p.1 ∧ s b = p.2 ∧ r p.1 < r p.2 ∧
        ∀ i < n, ¬ (r p.1 < r (s i) ∧ r (s i) < r p.2)) ∧
      r p.1 < t ∧ t < r p.2 := by
  classical
  let L := (Finset.range n).filter (fun i => r (s i) < t)
  let R := (Finset.range n).filter (fun i => t < r (s i))
  have hL : L.Nonempty := by
    obtain ⟨i, hi, ht⟩ := hl
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ht⟩⟩
  have hR : R.Nonempty := by
    obtain ⟨i, hi, ht⟩ := hr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ht⟩⟩
  obtain ⟨a, ha, hmax⟩ := L.exists_max_image (fun i => r (s i)) hL
  obtain ⟨b, hb, hmin⟩ := R.exists_min_image (fun i => r (s i)) hR
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have han := Finset.mem_range.mp ha'.1
  have hbn := Finset.mem_range.mp hb'.1
  have hgap : ∀ i < n, ¬ (r (s a) < r (s i) ∧ r (s i) < r (s b)) := by
    intro i hi h
    rcases lt_or_gt_of_ne (hne i hi) with hi' | hi'
    · exact (not_lt_of_ge (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi'⟩))) h.1
    · exact (not_lt_of_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi'⟩))) h.2
  refine ⟨(s a, s b), ⟨⟨a, han, b, hbn, rfl, rfl, ha'.2.trans hb'.2, hgap⟩,
    ha'.2, hb'.2⟩, ?_⟩
  rintro p ⟨⟨c, hcn, d, hdn, hc, hd, _, hp⟩, hpt⟩
  have hcl : r (s c) < t := hc ▸ hpt.1
  have hdr : t < r (s d) := hd ▸ hpt.2
  have hca := hmax c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcn, hcl⟩)
  have hbd := hmin d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdn, hdr⟩)
  have hac : r (s a) ≤ r (s c) := by
    by_contra h
    apply hp a han
    exact ⟨by simpa only [← hc] using lt_of_not_ge h,
      by simpa only [← hd] using ha'.2.trans hdr⟩
  have hdb : r (s d) ≤ r (s b) := by
    by_contra h
    apply hp b hbn
    exact ⟨by simpa only [← hc] using hcl.trans hb'.2,
      by simpa only [← hd] using lt_of_not_ge h⟩
  exact Prod.ext (hc.symm.trans (hinj c a (le_antisymm hca hac)))
    (hd.symm.trans (hinj d b (le_antisymm hdb hbd)))

end TwoSidedAux

/-- The successive finite cuts isolate each realized smooth slope. -/
theorem Route.F435 (hF138 : Stmt.F138) (hF213 : Stmt.F213)
    (hF231 : Stmt.F231) : Stmt.F435 := by
  intro P _ hP μ hμ Q hQ J hJ α₀ β₀ hI qs hqs hq0 hq1
  obtain ⟨e, he⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hinj : ∀ a ∈ J.arc μ, ∀ b ∈ J.arc μ, Chart.r a = Chart.r b → a = b := by
    intro a ha b hb hab
    apply (show (⟨a, ha⟩ : J.arc μ) = ⟨b, hb⟩ → a = b from congrArg Subtype.val)
    apply e.injective
    apply Subtype.ext
    exact (he ⟨a, ha⟩).trans (hab.trans (he ⟨b, hb⟩).symm)
  have hbounds : ∀ a ∈ J.arc μ, Chart.r J.ρl ≤ Chart.r a ∧ Chart.r a ≤ Chart.r J.ρr := by
    intro a ha
    have h := (e ⟨a, ha⟩).property
    change Chart.r J.ρl ≤ (e ⟨a, ha⟩ : ℝ) ∧ (e ⟨a, ha⟩ : ℝ) ≤ Chart.r J.ρr at h
    rwa [he] at h
  have hqmem : ∀ i, qs i ∈ Q ∩ J.closedBin μ α₀ β₀ := by
    intro i
    rw [← hqs]
    exact mem_range_self i
  filter_upwards [hF138 P hP hμ hQ] with ω hω ρ₀ hρ₀ hρbin
  obtain ⟨x, q, hqi, hq, _, hlin⟩ := mem_iUnion.mp hρ₀
  have hsm := (hω q hqi hq ρ₀ hlin).1
  have hnQ : ρ₀ ∉ Q := fun h => hsm.2 (Or.inr h)
  have hρint : ρ₀ ∈ J.int μ := by
    refine ⟨hρbin.1.1, ?_⟩
    rcases hρbin.1.2 with hl | hr | hc
    · have h := (hbounds α₀ hI.2.1).1
      rw [hl] at hρbin
      exact False.elim ((not_lt_of_ge h) hρbin.2.1)
    · have h := (hbounds β₀ hI.2.2.2.1).2
      rw [hr] at hρbin
      exact False.elim ((not_lt_of_ge h) hρbin.2.2)
    · exact hc
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsm, hρint⟩
  constructor
  · intro j
    obtain ⟨p, ⟨⟨a, ha, b, hb, hpa, hpb, hp, hgap⟩, hpl, hpr⟩, huniq⟩ :=
      TwoSidedAux.exists_unique_adjacent_cuts Chart.r qs (j + 2) (Chart.r ρ₀)
        (fun i _ hi => hnQ ((hinj (qs i) (hqmem i).2.1 ρ₀ hρbin.1 hi) ▸ (hqmem i).1))
        ⟨0, by omega, by simpa only [hq0] using hρbin.2.1⟩
        ⟨1, by omega, by simpa only [hq1] using hρbin.2.2⟩
        (fun i k => hinj (qs i) (hqmem i).2.1 (qs k) (hqmem k).2.1)
    refine ⟨p, ⟨⟨a, ha, b, hb, hpa, hpb, hp, hgap⟩, hρbin.1, hpl, hpr⟩, ?_⟩
    intro p' hp'
    exact huniq p' ⟨hp'.1, hp'.2.2⟩
  · intro α' β' hc
    apply Set.ext
    intro ρ
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hall
      have hρ := (hall 0).1
      have hr_eq : Chart.r ρ = Chart.r ρ₀ := by
        rcases lt_trichotomy (Chart.r ρ) (Chart.r ρ₀) with hl | heq | hr
        · obtain ⟨q, hq, hlow, hhigh⟩ := hacc.1.2.2
            (Chart.r ρ₀ - max (Chart.r α₀) (Chart.r ρ))
            (sub_pos.mpr (max_lt hρbin.2.1 hl))
          have hlow' : max (Chart.r α₀) (Chart.r ρ) < Chart.r q := by linarith only [hlow]
          have hqclosed : q ∈ Q ∩ J.closedBin μ α₀ β₀ :=
            ⟨hq.1, hq.2, (le_max_left _ _).trans hlow'.le, (hhigh.trans hρbin.2.2).le⟩
          obtain ⟨i, hi⟩ := mem_range.mp (hqs.symm ▸ hqclosed)
          obtain ⟨_, _, _, _, _, _, _, hgap⟩ := (hc i).1
          apply False.elim
          apply hgap i (by omega)
          rw [hi]
          exact ⟨(hall i).2.1.trans ((le_max_right _ _).trans_lt hlow'),
            hhigh.trans (hc i).2.2.2⟩
        · exact heq
        · obtain ⟨q, hq, hlow, hhigh⟩ := hacc.2.2.2
            (min (Chart.r β₀) (Chart.r ρ) - Chart.r ρ₀)
            (sub_pos.mpr (lt_min hρbin.2.2 hr))
          have hhigh' : Chart.r q < min (Chart.r β₀) (Chart.r ρ) := by linarith only [hhigh]
          have hqclosed : q ∈ Q ∩ J.closedBin μ α₀ β₀ :=
            ⟨hq.1, hq.2, (hρbin.2.1.trans hlow).le, hhigh'.le.trans (min_le_left _ _)⟩
          obtain ⟨i, hi⟩ := mem_range.mp (hqs.symm ▸ hqclosed)
          obtain ⟨_, _, _, _, _, _, _, hgap⟩ := (hc i).1
          apply False.elim
          apply hgap i (by omega)
          rw [hi]
          exact ⟨(hc i).2.2.1.trans hlow,
            (hhigh'.trans_le (min_le_right _ _)).trans (hall i).2.2⟩
      exact hinj ρ hρ ρ₀ hρbin.1 hr_eq
    · rintro rfl j
      exact (hc j).2

end AhlbergHoffman.A2.PartF
