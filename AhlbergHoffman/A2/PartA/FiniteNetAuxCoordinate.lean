/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FiniteNetAuxAngle
public import AhlbergHoffman.A2.PartA.FiniteNetAuxCover
public import AhlbergHoffman.A2.PartA.FiniteNetAuxInterval
public import AhlbergHoffman.A2.PartA.LabelAuxOrder
public import Mathlib.Topology.Compactness.Compact

/-!
# Compact interval coordinates for supporting functionals
-/

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace AhlbergHoffman.A2.PartA

noncomputable def slopeAngleCover (q : Plane →L[ℝ] ℝ) (E : Set (Plane →L[ℝ] ℝ)) : Set ℝ :=
  slopeAngle q '' E ∪ {0}

theorem cyclicAngle_iff_coord_between {x y t : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2 * Real.pi)
    (hxy : x < y) (hnot : ¬ (x = 0 ∧ y = 2 * Real.pi))
    (ht : t ∈ Ioc 0 (2 * Real.pi)) :
    cyclicAngle (if x = 0 then 2 * Real.pi else x) t
      (if y = 2 * Real.pi then 2 * Real.pi else y) ↔ x < t ∧ t < y := by
  have ht0 := ht.1
  have ht2 := ht.2
  by_cases hx0 : x = 0
  · by_cases hy2 : y = 2 * Real.pi
    · exact (hnot ⟨hx0, hy2⟩).elim
    · have hylt : y < 2 * Real.pi := lt_of_le_of_ne hy hy2
      simp only [ite_eq_left hx0, ite_eq_right hy2]
      constructor
      · intro h
        rcases h with h | h | h
        · linarith
        · exact ⟨by simpa [hx0] using ht0, h.1⟩
        · linarith
      · rintro ⟨hxt, hty⟩
        exact Or.inr (Or.inl ⟨hty, hylt⟩)
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases hy2 : y = 2 * Real.pi
    · simp only [ite_eq_right hx0, ite_eq_left hy2]
      constructor
      · intro h
        rcases h with h | h | h
        · simpa [hy2] using h
        · linarith
        · linarith
      · rintro ⟨hxt, hty⟩
        exact Or.inl ⟨hxt, by simpa [hy2] using hty⟩
    · have hylt : y < 2 * Real.pi := lt_of_le_of_ne hy hy2
      simp only [ite_eq_right hx0, ite_eq_right hy2]
      constructor
      · intro h
        rcases h with h | h | h
        · exact h
        · linarith
        · linarith
      · rintro ⟨hxt, hty⟩
        exact Or.inl ⟨hxt, hty⟩

noncomputable def slopeArcStartCoord (q a : Plane →L[ℝ] ℝ) : ℝ := by
  classical
  exact if a = q then 0 else slopeAngle q a

noncomputable def slopeArcEndCoord (q b : Plane →L[ℝ] ℝ) : ℝ := by
  classical
  exact if b = q then 2 * Real.pi else slopeAngle q b

theorem slopeCCW_iff_slopeArcCoord {μ : PlaneNorm} {q a r b : Plane →L[ℝ] ℝ}
    (hq : IsSupporting μ q) (ha : IsSupporting μ a) (hr : IsSupporting μ r)
    (hb : IsSupporting μ b) (hab : a ≠ b)
    (hxy : slopeArcStartCoord q a < slopeArcEndCoord q b) :
    SlopeCCW a r b ↔ slopeArcStartCoord q a < slopeAngle q r ∧
      slopeAngle q r < slopeArcEndCoord q b := by
  classical
  have hA : slopeAngle q a =
      if slopeArcStartCoord q a = 0 then 2 * Real.pi else slopeArcStartCoord q a := by
    by_cases haq : a = q
    · subst a
      simp [slopeArcStartCoord, (slopeAngle_eq_two_pi_iff hq hq).2 rfl]
    · have hangle := slopeAngle_ne_two_pi hq ha haq
      simp [slopeArcStartCoord, haq, ne_of_gt (slopeAngle_mem (q := q) ha).1]
  have hB : slopeAngle q b =
      if slopeArcEndCoord q b = 2 * Real.pi then 2 * Real.pi else slopeArcEndCoord q b := by
    by_cases hbq : b = q
    · subst b
      simp [slopeArcEndCoord, (slopeAngle_eq_two_pi_iff hq hq).2 rfl]
    · have hangle := slopeAngle_ne_two_pi hq hb hbq
      simp [slopeArcEndCoord, hbq, hangle.ne]
  have hstart : 0 ≤ slopeArcStartCoord q a := by
    by_cases haq : a = q
    · simp [slopeArcStartCoord, haq]
    · simpa [slopeArcStartCoord, haq] using (slopeAngle_mem (q := q) ha).1.le
  have hend : slopeArcEndCoord q b ≤ 2 * Real.pi := by
    by_cases hbq : b = q
    · simp [slopeArcEndCoord, hbq]
    · simpa [slopeArcEndCoord, hbq] using (slopeAngle_mem (q := q) hb).2
  have hnot : ¬ (slopeArcStartCoord q a = 0 ∧ slopeArcEndCoord q b = 2 * Real.pi) := by
    rintro ⟨hs, he⟩
    have haq : a = q := by
      by_contra hne
      have : 0 < slopeAngle q a := (slopeAngle_mem (q := q) ha).1
      simp [slopeArcStartCoord, hne] at hs
      linarith
    have hbq : b = q := by
      by_contra hne
      have : slopeAngle q b < 2 * Real.pi := slopeAngle_ne_two_pi hq hb hne
      simp [slopeArcEndCoord, hne] at he
      linarith
    exact hab (haq.trans hbq.symm)
  rw [slopeCCW_iff_cyclic_slopeAngle (q := q) ha hr hb, hA, hB]
  exact cyclicAngle_iff_coord_between hstart hend hxy hnot (slopeAngle_mem (q := q) hr)

theorem slopeAngleCover_bounded {μ : PlaneNorm} {D : Set (Plane →L[ℝ] ℝ)}
    (hDs : D ⊆ {r | IsSupporting μ r}) {q : Plane →L[ℝ] ℝ}
    :
    slopeAngleCover q D ⊆ Icc 0 (2 * Real.pi) := by
  rintro t (⟨d, hd, rfl⟩ | ht0)
  · exact Ioc_subset_Icc_self (slopeAngle_mem (q := q) (hDs hd))
  · simp only [mem_singleton_iff] at ht0
    subst t
    simp only [mem_Icc]
    exact ⟨le_rfl, le_of_lt (by positivity)⟩

theorem isCompact_slopeAngleClosure {μ : PlaneNorm} {D : Set (Plane →L[ℝ] ℝ)}
    (hDs : D ⊆ {r | IsSupporting μ r}) {q : Plane →L[ℝ] ℝ}
    :
    IsCompact (closure (slopeAngleCover q D)) := by
  have hsubset := closure_minimal (slopeAngleCover_bounded (q := q) hDs) isClosed_Icc
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (fun _ ht => hsubset ht)

theorem slopeAngleCover_dense {μ : PlaneNorm} {D Q : Set (Plane →L[ℝ] ℝ)}
    (hDs : D ⊆ {r | IsSupporting μ r}) (hQsub : Q ⊆ D)
    (hDdense : D ⊆ closure Q) {q : Plane →L[ℝ] ℝ}
    (hqQ : q ∈ Q) : slopeAngleCover q D ⊆ closure (slopeAngleCover q Q) := by
  have hqD : q ∈ D := hQsub hqQ
  have hq : IsSupporting μ q := hDs hqD
  rintro t (⟨d, hdD, rfl⟩ | ht0)
  · by_cases hdq : d = q
    · subst d
      have hangle : slopeAngle q q = 2 * Real.pi :=
        (slopeAngle_eq_two_pi_iff hq hq).2 rfl
      rw [hangle]
      exact subset_closure (Or.inl ⟨q, hqQ, hangle⟩)
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      have hdS : IsSupporting μ d := hDs hdD
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
        (continuousAt_slopeAngle hq hdS hdq) ε hε
      have hdqdist : 0 < dist d q := dist_pos.mpr hdq
      let η := min δ (dist d q / 2)
      have hη : 0 < η := lt_min hδ (half_pos hdqdist)
      obtain ⟨y, hyQ, hdy⟩ := Metric.mem_closure_iff.mp (hDdense hdD) η hη
      have hyq : y ≠ q := by
        intro he
        have hlt : dist d q < η := by simpa [he] using hdy
        have hle : η ≤ dist d q / 2 := min_le_right _ _
        have hnonneg : 0 ≤ dist d q := dist_nonneg
        linarith
      have hydδ : dist y d < δ := by
        calc
          dist y d = dist d y := dist_comm y d
          _ < η := hdy
          _ ≤ δ := min_le_left _ _
      refine ⟨slopeAngle q y, Or.inl ⟨y, hyQ, rfl⟩, ?_⟩
      simpa only [dist_comm] using hcont hydδ
  · simp only [mem_singleton_iff] at ht0
    subst t
    exact subset_closure (Or.inr (mem_singleton 0))

theorem slopeAngle_closure_interior_mem {μ : PlaneNorm} {D : Set (Plane →L[ℝ] ℝ)}
    (hDc : IsCompact D) (hDs : D ⊆ {r | IsSupporting μ r})
    {q : Plane →L[ℝ] ℝ} (hqD : q ∈ D) (hq : IsSupporting μ q)
    {t : ℝ} (ht : t ∈ closure (slopeAngleCover q D))
    (ht0 : 0 < t) (ht2 : t < 2 * Real.pi) :
    ∃ d ∈ D, slopeAngle q d = t := by
  classical
  obtain ⟨ts, hts, htslim⟩ := mem_closure_iff_seq_limit.mp ht
  have hexists : ∀ n, ts n ≠ 0 → ∃ d ∈ D, slopeAngle q d = ts n := by
    intro n hn
    rcases hts n with ⟨d, hd, heq⟩ | hz
    · exact ⟨d, hd, heq⟩
    · simp only [mem_singleton_iff] at hz
      contradiction
  let ds : ℕ → Plane →L[ℝ] ℝ := fun n =>
    if hz : ts n = 0 then q else Classical.choose (hexists n hz)
  have hds : ∀ n, ds n ∈ D := by
    intro n
    dsimp [ds]
    split
    · exact hqD
    · exact (Classical.choose_spec (hexists n ‹ts n ≠ 0›)).1
  obtain ⟨d, hdD, ψ, hψ, hdsLim⟩ := hDc.tendsto_subseq (x := ds) hds
  have htsSub : Tendsto (fun n => ts (ψ n)) atTop (𝓝 t) :=
    htslim.comp hψ.tendsto_atTop
  have htsPos : ∀ᶠ n in atTop, 0 < ts (ψ n) :=
    htsSub.eventually (isOpen_Ioi.mem_nhds ht0)
  have hAngleEq : ∀ᶠ n in atTop, slopeAngle q (ds (ψ n)) = ts (ψ n) := by
    filter_upwards [htsPos] with n hn
    have hne : ts (ψ n) ≠ 0 := ne_of_gt hn
    dsimp [ds]
    rw [dite_eq_right hne]
    exact (Classical.choose_spec (hexists (ψ n) hne)).2
  by_cases hdq : d = q
  · subst d
    have hturnLim : Tendsto (fun n => slopeTurn q (ds (ψ n))) atTop (𝓝 (-1)) := by
      have hc := (continuousAt_slopeTurn (q := q) hq).tendsto.comp hdsLim
      simpa only [Function.comp_def, slopeTurn_self hq] using hc
    let e : ℝ → ℂ := fun x => Complex.exp ((x - Real.pi) * Complex.I)
    have heCont : Continuous e := by
      dsimp [e]
      fun_prop
    have hexpLim : Tendsto (fun n => e (ts (ψ n))) atTop (𝓝 (e t)) :=
      heCont.continuousAt.tendsto.comp htsSub
    have hturnEq : ∀ᶠ n in atTop, slopeTurn q (ds (ψ n)) = e (ts (ψ n)) := by
      filter_upwards [hAngleEq] with n hn
      rw [slopeTurn_eq_exp_angle (q := q) (r := ds (ψ n))
        (hDs (hds (ψ n))), hn]
    have hturnEq' : ∀ᶠ n in atTop, e (ts (ψ n)) = slopeTurn q (ds (ψ n)) :=
      hturnEq.mono fun n hn => hn.symm
    have hexpNeg : Tendsto (fun n => e (ts (ψ n))) atTop (𝓝 (-1)) :=
      hturnLim.congr' hturnEq
    have hexp_eq : e t = -1 := tendsto_nhds_unique hexpLim hexpNeg
    have harg := congrArg Complex.arg hexp_eq
    have htθ : t - Real.pi ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      constructor <;> nlinarith [Real.pi_pos]
    have hmod := (toIocMod_eq_self Real.two_pi_pos (a := -Real.pi)
      (b := t - Real.pi)).2 htθ
    dsimp [e] at harg
    rw [← Complex.ofReal_sub] at harg
    rw [Complex.arg_exp_mul_I, hmod, Complex.arg_neg_one] at harg
    exfalso
    linarith
  · have hangleLim : Tendsto (fun n => slopeAngle q (ds (ψ n))) atTop
        (𝓝 (slopeAngle q d)) :=
      (continuousAt_slopeAngle hq (hDs hdD) hdq).tendsto.comp hdsLim
    have hAngleEq' : ∀ᶠ n in atTop, ts (ψ n) = slopeAngle q (ds (ψ n)) :=
      hAngleEq.mono fun n hn => hn.symm
    have hangleToT : Tendsto (fun n => slopeAngle q (ds (ψ n))) atTop (𝓝 t) :=
      htsSub.congr' hAngleEq'
    have hEq := tendsto_nhds_unique hangleLim hangleToT
    exact ⟨d, hdD, hEq⟩

end AhlbergHoffman.A2.PartA
