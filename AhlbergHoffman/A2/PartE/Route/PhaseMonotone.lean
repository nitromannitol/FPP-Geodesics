/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Phase

/-!
# The profile is monotone along every tight ray at the nearest parameters

For the closure `K` of the selected parameters and an interior parameter `t`, the profile at `t` is nondecreasing along every ray
tight for `B (rightParam K t)` and nonincreasing along every ray tight for `B (leftParam K t)`. The result `phase_at_param` proves this only for the ray it constructs; the proof here follows the same chord argument
for an arbitrary tight ray.
-/

@[expose] public section

open MeasureTheory Filter Set
open AhlbergHoffman.A2.PartB.CornerFlux

namespace AhlbergHoffman.A2.PartE

variable {ω : Config} {Ga Gb : Config → Vertex → Ray} {L : ℝ} {B : ℝ → Cocycle}
  {τ : ℕ → ℝ} {σ : ℕ → Ray} {Ba Bb : Cocycle}

theorem rightParam_eq_self_of_mem {K : Set ℝ} {t : ℝ} (ht : t ∈ K) : rightParam K t = t :=
  le_antisymm (csInf_le ⟨t, fun _r hr => hr.2⟩ ⟨ht, le_rfl⟩)
    (le_csInf ⟨t, ht, le_rfl⟩ fun _r hr => hr.2)

theorem leftParam_eq_self_of_mem {K : Set ℝ} {t : ℝ} (ht : t ∈ K) : leftParam K t = t :=
  le_antisymm (csSup_le ⟨t, ht, le_rfl⟩ fun _r hr => hr.2)
    (le_csSup ⟨t, fun _r hr => hr.2⟩ ⟨ht, le_rfl⟩)

theorem profile_le_along_tight_rightParam (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 L) (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) {g : Ray}
    (hg : TightFor ω (B (rightParam (closure (Set.range τ)) t)) g) (n : ℕ) :
    Profile (fun _ r => B r) ω t (g 0) ≤ Profile (fun _ r => B r) ω t (g n) := by
  by_cases htK : t ∈ closure (Set.range τ)
  · rw [rightParam_eq_self_of_mem htK] at hg
    exact (profile_eq_along_tight hp ht hdiff hg n).ge
  · obtain ⟨hlK, hrK, hlt, htr, hl0, hrL, hempty⟩ := exists_gap_params hp ht htK
    set K := closure (Set.range τ) with hK
    set l := leftParam K t with hldef
    set r := rightParam K t with hrdef
    have hlI : l ∈ Icc 0 L := ⟨hl0.le, (hlt.trans ht.2).le⟩
    have hrI : r ∈ Icc 0 L := ⟨(ht.1.trans htr).le, hrL.le⟩
    have hchord := profile_eq_chord hp hlK hrK hlt htr hempty
    have hpos : 0 < r - l := sub_pos.2 (hlt.trans htr)
    refine le_along_of_step (f := Profile (fun _ r => B r) ω t) (fun k => ?_) n
    show Profile (fun _ r => B r) ω t (g k) ≤ Profile (fun _ r => B r) ω t (g (k + 1))
    rw [hchord, hchord, ← sub_nonneg, chord_step hp hlI hrI, hg.2 k]
    apply div_nonneg _ hpos.le
    have := hp.dominated l hlI (g k) (g (k + 1))
    linarith only [le_abs_self (B l (g k) (g (k + 1))), this]

theorem profile_le_along_tight_leftParam (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 L) (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) {g : Ray}
    (hg : TightFor ω (B (leftParam (closure (Set.range τ)) t)) g) (n : ℕ) :
    Profile (fun _ r => B r) ω t (g n) ≤ Profile (fun _ r => B r) ω t (g 0) := by
  by_cases htK : t ∈ closure (Set.range τ)
  · rw [leftParam_eq_self_of_mem htK] at hg
    exact (profile_eq_along_tight hp ht hdiff hg n).le
  · obtain ⟨hlK, hrK, hlt, htr, hl0, hrL, hempty⟩ := exists_gap_params hp ht htK
    set K := closure (Set.range τ) with hK
    set l := leftParam K t with hldef
    set r := rightParam K t with hrdef
    have hlI : l ∈ Icc 0 L := ⟨hl0.le, (hlt.trans ht.2).le⟩
    have hrI : r ∈ Icc 0 L := ⟨(ht.1.trans htr).le, hrL.le⟩
    have hchord := profile_eq_chord hp hlK hrK hlt htr hempty
    have hpos : 0 < r - l := sub_pos.2 (hlt.trans htr)
    have hstep : ∀ k, Profile (fun _ r => B r) ω t (g (k + 1)) ≤
        Profile (fun _ r => B r) ω t (g k) := by
      intro k
      rw [hchord, hchord, ← sub_nonneg]
      have e := chord_step hp hlI hrI (g k) (g (k + 1))
      have hnn : 0 ≤ (B l (g k) (g (k + 1)) - B r (g k) (g (k + 1))) / (r - l) := by
        rw [hg.2 k]
        have := hp.dominated r hrI (g k) (g (k + 1))
        apply div_nonneg _ hpos.le
        linarith only [le_abs_self (B r (g k) (g (k + 1))), this]
      have e2 : (B l (g k) (g (k + 1)) - B r (g k) (g (k + 1))) / (r - l) =
          -((B r (g k) (g (k + 1)) - B l (g k) (g (k + 1))) / (r - l)) := by ring
      linarith only [e, hnn, e2]
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hstep n).trans ih

theorem lt_profile_along_tight_rightParam (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 L) (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) {s : ℝ} {g : Ray}
    (hg : TightFor ω (B (rightParam (closure (Set.range τ)) t)) g)
    (hs : s < Profile (fun _ r => B r) ω t (g 0)) (n : ℕ) :
    s < Profile (fun _ r => B r) ω t (g n) :=
  lt_of_lt_of_le hs (profile_le_along_tight_rightParam hp ht hdiff hg n)

theorem profile_lt_along_tight_leftParam (hp : VariationPath ω Ga Gb L B τ σ Ba Bb) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 L) (hdiff : ∀ y, DifferentiableAt ℝ (fun r => B r 0 y) t) {s : ℝ} {g : Ray}
    (hg : TightFor ω (B (leftParam (closure (Set.range τ)) t)) g)
    (hs : Profile (fun _ r => B r) ω t (g 0) < s) (n : ℕ) :
    Profile (fun _ r => B r) ω t (g n) < s :=
  lt_of_le_of_lt (profile_le_along_tight_leftParam hp ht hdiff hg n) hs

end AhlbergHoffman.A2.PartE
