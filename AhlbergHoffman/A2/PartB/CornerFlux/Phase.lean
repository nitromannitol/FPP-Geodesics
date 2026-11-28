/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation

/-!
# Phase rays of a variation path

The nearest closed-set parameters `leftParam`, `rightParam`, and the phase rays at a fixed
parameter. The hypothesis
`htight` is the conclusion of the tight-ray theorem at closure parameters.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- The nearest point of `K` at or below `t`. -/
noncomputable def leftParam (K : Set ℝ) (t : ℝ) : ℝ := sSup {r | r ∈ K ∧ r ≤ t}

/-- The nearest point of `K` at or above `t`. -/
noncomputable def rightParam (K : Set ℝ) (t : ℝ) : ℝ := sInf {r | r ∈ K ∧ t ≤ r}

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

/-- A tight edge at an interior parameter has zero profile increment. -/
theorem profile_eq_of_tight_edge (hp : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : t ∈ Ioo 0 L)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) {u v : Vertex}
    (htight : B t u v = (passageTime ω u v : ℝ)) :
    Profile (fun _ r => B r) ω t v = Profile (fun _ r => B r) ω t u := by
  have hnhds : Icc 0 L ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have heq : (fun r => B r u v) =ᶠ[𝓝 t] fun r => B r 0 v - B r 0 u := by
    filter_upwards [hnhds] with r hr
    exact hp.coordinate_eq_sub hr u v
  have hmax : IsLocalMax (fun r => B r u v) t := by
    filter_upwards [hnhds] with r hr
    rw [htight]
    exact (le_abs_self _).trans (hp.dominated r hr u v)
  have h0 := hmax.deriv_eq_zero
  rw [heq.deriv_eq, deriv_fun_sub (hdiff v) (hdiff u)] at h0
  simp only [Profile]
  linarith only [h0]

/-- Profile increments along a tight ray at an interior parameter vanish. -/
theorem profile_eq_along_tight (hp : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : t ∈ Ioo 0 L)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) {g : Ray}
    (hg : TightFor ω (B t) g) (n : ℕ) :
    Profile (fun _ r => B r) ω t (g n) = Profile (fun _ r => B r) ω t (g 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [profile_eq_of_tight_edge hp ht hdiff (hg.2 n), ih]

/-- Along a ray, a one-sided sign of the increments gives monotonicity. -/
theorem le_along_of_step {f : Vertex → ℝ} {g : Ray}
    (h : ∀ n, f (g n) ≤ f (g (n + 1))) (n : ℕ) : f (g 0) ≤ f (g n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (h n)

/-- The nearest closed-set parameters around a parameter outside the closed set. -/
theorem exists_gap_params (hp : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {t : ℝ} (ht : t ∈ Ioo 0 L) (htK : t ∉ closure (Set.range τ)) :
    let K := closure (Set.range τ)
    leftParam K t ∈ K ∧ rightParam K t ∈ K ∧ leftParam K t < t ∧ t < rightParam K t ∧
      0 < leftParam K t ∧ rightParam K t < L ∧ Ioo (leftParam K t) (rightParam K t) ∩ K = ∅ := by
  intro K
  have hKc : IsClosed K := isClosed_closure
  obtain ⟨i, hi⟩ := hp.exists_selected_lt ht.1
  obtain ⟨j, hj⟩ := hp.exists_lt_selected ht.2
  have hiK : τ i ∈ K := subset_closure ⟨i, rfl⟩
  have hjK : τ j ∈ K := subset_closure ⟨j, rfl⟩
  have hSc : IsClosed {r | r ∈ K ∧ r ≤ t} := hKc.inter isClosed_Iic
  have hTc : IsClosed {r | r ∈ K ∧ t ≤ r} := hKc.inter isClosed_Ici
  have hSne : {r | r ∈ K ∧ r ≤ t}.Nonempty := ⟨τ i, hiK, hi.le⟩
  have hTne : {r | r ∈ K ∧ t ≤ r}.Nonempty := ⟨τ j, hjK, hj.le⟩
  have hSb : BddAbove {r | r ∈ K ∧ r ≤ t} := ⟨t, fun r hr => hr.2⟩
  have hTb : BddBelow {r | r ∈ K ∧ t ≤ r} := ⟨t, fun r hr => hr.2⟩
  have hl := hSc.csSup_mem hSne hSb
  have hr := hTc.csInf_mem hTne hTb
  have hlt : leftParam K t < t := lt_of_le_of_ne hl.2 (fun h => htK (h ▸ hl.1))
  have hrt : t < rightParam K t := lt_of_le_of_ne hr.2 (fun h => htK (h ▸ hr.1))
  refine ⟨hl.1, hr.1, hlt, hrt, ?_, ?_, ?_⟩
  · exact (hp.selected_interior i).1.1.trans_le (le_csSup hSb ⟨hiK, hi.le⟩)
  · exact lt_of_le_of_lt (csInf_le hTb ⟨hjK, hj.le⟩) (hp.selected_interior j).1.2
  · refine eq_empty_iff_forall_notMem.2 fun ρ hρ => ?_
    rcases le_total ρ t with h | h
    · exact absurd (le_csSup hSb ⟨hρ.2, h⟩) (not_le.2 hρ.1.1)
    · exact absurd (csInf_le hTb ⟨hρ.2, h⟩) (not_le.2 hρ.1.2)

/-- On a complementary interval the profile is the chord slope. -/
theorem profile_eq_chord (hp : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {l r t : ℝ} (hl : l ∈ closure (Set.range τ)) (hr : r ∈ closure (Set.range τ))
    (hlt : l < t) (htr : t < r) (hempty : Ioo l r ∩ closure (Set.range τ) = ∅) (y : Vertex) :
    Profile (fun _ r => B r) ω t y = (B r 0 y - B l 0 y) / (r - l) := by
  have hlr : l < r := hlt.trans htr
  have hne : r - l ≠ 0 := (sub_pos.2 hlr).ne'
  have hnhds : Ioo l r ∈ 𝓝 t := Ioo_mem_nhds hlt htr
  have heq : (fun ρ => B ρ 0 y) =ᶠ[𝓝 t]
      fun ρ => B l 0 y + (ρ - l) * ((B r 0 y - B l 0 y) / (r - l)) := by
    filter_upwards [hnhds] with ρ hρ
    rw [hp.affine_on_parameter_gaps l r hl hr hlr hempty ρ ⟨hρ.1.le, hρ.2.le⟩ 0 y]
    field_simp
    ring
  have hd : HasDerivAt (fun ρ => B l 0 y + (ρ - l) * ((B r 0 y - B l 0 y) / (r - l)))
      ((B r 0 y - B l 0 y) / (r - l)) t := by
    have := (((hasDerivAt_id t).sub_const l).mul_const
      ((B r 0 y - B l 0 y) / (r - l))).const_add (B l 0 y)
    simpa using this
  simp only [Profile]
  rw [heq.deriv_eq]
  exact hd.deriv

/-- The chord slope increment across an edge. -/
theorem chord_step (hp : VariationPath ω Ga Gb L B τ σ Ba Bb)
    {l r : ℝ} (hl : l ∈ Icc 0 L) (hr : r ∈ Icc 0 L) (u v : Vertex) :
    (B r 0 v - B l 0 v) / (r - l) - (B r 0 u - B l 0 u) / (r - l) =
      (B r u v - B l u v) / (r - l) := by
  rw [hp.coordinate_eq_sub hr u v, hp.coordinate_eq_sub hl u v]
  ring

/-- The phase rays at a fixed parameter. -/
theorem phase_at_param (hp : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (htight : ∀ t ∈ closure (Set.range τ), t ∈ Ioo 0 L → ∀ x, ∃ g,
      Interior Ga Gb ω x g ∧ TightFor ω (B t) g)
    {t : ℝ} (ht : t ∈ Ioo 0 L)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) (s : ℝ) (x : Vertex) :
    (s < Profile (fun _ r => B r) ω t x →
        ∃ g, Interior Ga Gb ω x g ∧
          TightFor ω (B (rightParam (closure (Set.range τ)) t)) g ∧
          ∀ n, s < Profile (fun _ r => B r) ω t (g n)) ∧
      (Profile (fun _ r => B r) ω t x < s →
        ∃ g, Interior Ga Gb ω x g ∧
          TightFor ω (B (leftParam (closure (Set.range τ)) t)) g ∧
          ∀ n, Profile (fun _ r => B r) ω t (g n) < s) := by
  by_cases htK : t ∈ closure (Set.range τ)
  · have hl : leftParam (closure (Set.range τ)) t = t := by
      refine le_antisymm (csSup_le ⟨t, htK, le_rfl⟩ fun r hr => hr.2) (le_csSup ⟨t, fun r hr => hr.2⟩ ⟨htK, le_rfl⟩)
    have hr : rightParam (closure (Set.range τ)) t = t := by
      refine le_antisymm (csInf_le ⟨t, fun r hr => hr.2⟩ ⟨htK, le_rfl⟩) (le_csInf ⟨t, htK, le_rfl⟩ fun r hr => hr.2)
    obtain ⟨g, hgI, hgT⟩ := htight t htK ht x
    have hg0 : g 0 = x := hgI.1.1
    have hconst := profile_eq_along_tight hp ht hdiff hgT
    rw [hg0] at hconst
    rw [hl, hr]
    exact ⟨fun h => ⟨g, hgI, hgT, fun n => by rw [hconst n]; exact h⟩,
      fun h => ⟨g, hgI, hgT, fun n => by rw [hconst n]; exact h⟩⟩
  · obtain ⟨hlK, hrK, hlt, htr, hl0, hrL, hempty⟩ := exists_gap_params hp ht htK
    set K := closure (Set.range τ) with hK
    set l := leftParam K t with hldef
    set r := rightParam K t with hrdef
    have hlI : l ∈ Ioo 0 L := ⟨hl0, hlt.trans ht.2⟩
    have hrI : r ∈ Ioo 0 L := ⟨ht.1.trans htr, hrL⟩
    have hchord := profile_eq_chord hp hlK hrK hlt htr hempty
    have hpos : 0 < r - l := sub_pos.2 (hlt.trans htr)
    constructor
    · intro h
      obtain ⟨g, hgI, hgT⟩ := htight r hrK hrI x
      have hg0 : g 0 = x := hgI.1.1
      refine ⟨g, hgI, hgT, fun n => ?_⟩
      have hstep : ∀ n, Profile (fun _ r => B r) ω t (g n) ≤
          Profile (fun _ r => B r) ω t (g (n + 1)) := by
        intro n
        rw [hchord, hchord, ← sub_nonneg, chord_step hp ⟨hlI.1.le, hlI.2.le⟩ ⟨hrI.1.le, hrI.2.le⟩,
          hgT.2 n]
        apply div_nonneg _ hpos.le
        have := hp.dominated l ⟨hlI.1.le, hlI.2.le⟩ (g n) (g (n + 1))
        linarith only [le_abs_self (B l (g n) (g (n + 1))), this]
      have := le_along_of_step hstep n
      rw [hg0] at this
      exact lt_of_lt_of_le h this
    · intro h
      obtain ⟨g, hgI, hgT⟩ := htight l hlK hlI x
      have hg0 : g 0 = x := hgI.1.1
      refine ⟨g, hgI, hgT, fun n => ?_⟩
      have hstep : ∀ n, Profile (fun _ r => B r) ω t (g (n + 1)) ≤
          Profile (fun _ r => B r) ω t (g n) := by
        intro n
        rw [hchord, hchord, ← sub_nonneg]
        have e := chord_step hp ⟨hlI.1.le, hlI.2.le⟩ ⟨hrI.1.le, hrI.2.le⟩ (g n) (g (n + 1))
        have hnn : 0 ≤ (B l (g n) (g (n + 1)) - B r (g n) (g (n + 1))) / (r - l) := by
          rw [hgT.2 n]
          have := hp.dominated r ⟨hrI.1.le, hrI.2.le⟩ (g n) (g (n + 1))
          apply div_nonneg _ hpos.le
          linarith only [le_abs_self (B r (g n) (g (n + 1))), this]
        have e2 : (B l (g n) (g (n + 1)) - B r (g n) (g (n + 1))) / (r - l) =
            -((B r (g n) (g (n + 1)) - B l (g n) (g (n + 1))) / (r - l)) := by ring
        linarith only [e, hnn, e2]
      have hmono : ∀ n, Profile (fun _ r => B r) ω t (g n) ≤
          Profile (fun _ r => B r) ω t (g 0) := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (hstep n).trans ih
      have := hmono n
      rw [hg0] at this
      exact lt_of_le_of_lt this h

end AhlbergHoffman.A2.PartB.CornerFlux
