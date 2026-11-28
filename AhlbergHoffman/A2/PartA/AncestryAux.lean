/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Infra.MassTransportAE
public import AhlbergHoffman.R418.Back.Main

/-!
# Infinite ancestry for a stationary arrow field

The infinite-ancestry predecessor argument for a stationary arrow field, using almost-everywhere
covariance and the finite degree of the square lattice.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartA

theorem ancestors_arrowPath_eq_anc (d : ℤ × ℤ → ℤ × ℤ) (y : ℤ × ℤ) :
    ancestors (arrowPath d) y = AhlbergHoffman.R418.Back.anc (fun x => x + d x) y := by
  ext x
  simp [ancestors, AhlbergHoffman.R418.Back.anc, arrowPath]

theorem finite_arrowPredecessors_of_rays {ω : Config} {d : ℤ × ℤ → ℤ × ℤ}
    (hgeo : ∀ x, arrowPath d x ∈ rays ω x) (y : ℤ × ℤ) :
    {x | x + d x = y}.Finite := by
  classical
  let N : Finset (ℤ × ℤ) := Finset.univ.image fun i : Fin 4 =>
    y - AhlbergHoffman.Planar.unitVec i
  refine N.finite_toSet.subset ?_
  intro x hx
  obtain ⟨-, ⟨hadj, -⟩⟩ := hgeo x
  have hstep : AhlbergHoffman.grid.Adj x (x + d x) := by
    simpa [arrowPath, Function.iterate_succ_apply'] using hadj 0
  have hxy : AhlbergHoffman.grid.Adj x y := by rw [← hx]; exact hstep
  have hxy' : AhlbergHoffman.Planar.squareLattice.Adj x y := by
    rw [← AhlbergHoffman.Glue.grid_eq_squareLattice]
    exact hxy
  obtain ⟨i, hi⟩ := AhlbergHoffman.Planar.adj_iff_exists_unitVec.mp hxy'
  have hx' : x = y - AhlbergHoffman.Planar.unitVec i := by
    calc
      x = (x + AhlbergHoffman.Planar.unitVec i) - AhlbergHoffman.Planar.unitVec i := by
        simp
      _ = y - AhlbergHoffman.Planar.unitVec i := by rw [hi]
  change x ∈ (Finset.univ.image fun i : Fin 4 =>
    y - AhlbergHoffman.Planar.unitVec i)
  rw [Finset.mem_image]
  exact ⟨i, Finset.mem_univ i, hx'.symm⟩

theorem ae_unique_infinite_arrowPredecessor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : AhlbergHoffman.R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) :
    ∀ᵐ w ∂Q, ∀ y x x',
      x ∈ AhlbergHoffman.R418.Back.infAnc (fun u => u + d w u) →
      x' ∈ AhlbergHoffman.R418.Back.infAnc (fun u => u + d w u) →
      x + d w x = y → x' + d w x' = y → x = x' := by
  classical
  let succ : Ω → ℤ × ℤ → ℤ × ℤ := fun w x => x + d w x
  let m : Ω → ℤ × ℤ → ℤ × ℤ → ℝ≥0∞ := fun w x y =>
    if x ∈ AhlbergHoffman.R418.Back.infAnc (succ w) ∧ succ w x = y then 1 else 0
  have hsm : ∀ x, Measurable fun w => succ w x := by
    intro x
    exact measurable_const.add (hd x)
  have hm : ∀ x y, Measurable fun w => m w x y := by
    intro x y
    exact Measurable.ite
      ((AhlbergHoffman.R418.Back.measurableSet_mem_infAnc hsm x).inter
        (hsm x (measurableSet_singleton y))) measurable_const measurable_const
  have hscov : ∀ᵐ w ∂Q, ∀ z x,
      succ (τ z w) x = succ w (x + z) - z := by
    filter_upwards [hcov] with w hw
    intro z x
    dsimp [succ]
    rw [hw z x]
    abel
  have hmcov : ∀ z x y, ∀ᵐ w ∂Q, m (τ z w) x y = m w (x + z) (y + z) := by
    intro z x y
    filter_upwards [hscov] with w hw
    have hshift : ∀ u, succ (τ z w) u = succ w (u + z) - z := fun u => hw z u
    simp only [m, AhlbergHoffman.R418.Back.mem_infAnc_shift hshift, hw z x,
      sub_eq_iff_eq_add]
  have htransport := AhlbergHoffman.MassTransport.lintegral_tsum_out_eq_in_ae
    (P := Q) (τ := τ) (m := m) (fun z => hE.measurePreserving_act z)
    (fun x y => (hm x y).aemeasurable) hmcov
  let f : Ω → ℝ≥0∞ := fun w => ∑' y, m w 0 y
  let g : Ω → ℝ≥0∞ := fun w => ∑' x, m w x 0
  have hfval : ∀ w, f w =
      if (0 : ℤ × ℤ) ∈ AhlbergHoffman.R418.Back.infAnc (succ w) then 1 else 0 := by
    intro w
    by_cases h : (0 : ℤ × ℤ) ∈ AhlbergHoffman.R418.Back.infAnc (succ w) <;>
      simp [f, m, h]
  have hfinite : ∀ᵐ w ∂Q, {x | succ w x = 0}.Finite := by
    filter_upwards [hgeo] with w hw
    have hfin := finite_arrowPredecessors_of_rays (ω := π w) (d := d w) hw 0
    simpa [succ] using hfin
  have hle : f ≤ᵐ[Q] g := by
    filter_upwards [hfinite] with w hw
    rw [hfval w]
    split_ifs with h
    · obtain ⟨u, hu, hui⟩ := AhlbergHoffman.R418.Back.exists_pred_mem_infAnc hw h
      calc
        (1 : ℝ≥0∞) = m w u 0 := by simp [m, hu, hui]
        _ ≤ g w := ENNReal.le_tsum (f := fun x => m w x 0) u
    · exact bot_le
  have hf1 : ∫⁻ w, f w ∂Q ≠ ∞ := by
    have hconst : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂Q = 1 := by
      rw [lintegral_const]
      simp [hE.isProbabilityMeasure.measure_univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂Q)
      (by rw [hconst]; simp) ?_
    apply lintegral_mono
    intro w
    rw [hfval w]
    split_ifs <;> simp
  have hfeq : f =ᵐ[Q] g :=
    ae_eq_of_ae_le_of_lintegral_le hle hf1
      (Measurable.tsum fun x => hm x 0).aemeasurable htransport.ge
  have hzero : ∀ᵐ w ∂Q, ∀ u u',
      u ∈ AhlbergHoffman.R418.Back.infAnc (succ w) →
      u' ∈ AhlbergHoffman.R418.Back.infAnc (succ w) →
      succ w u = 0 → succ w u' = 0 → u = u' := by
    filter_upwards [hfeq] with w hw u u' hu hu' hsu hsu'
    by_contra hne
    have h0 : (0 : ℤ × ℤ) ∈ AhlbergHoffman.R418.Back.infAnc (succ w) := by
      simpa [hsu] using AhlbergHoffman.R418.Back.succ_mem_infAnc hu
    have hf : f w = 1 := by rw [hfval w]; simp [h0]
    have hbound : ∑ x ∈ ({u, u'} : Finset (ℤ × ℤ)), m w x 0 ≤ g w :=
      ENNReal.sum_le_tsum _
    rw [Finset.sum_pair hne] at hbound
    simp only [m, hu, hu', hsu, hsu', and_self, ite_true] at hbound
    rw [← hw, hf] at hbound
    norm_num at hbound
  filter_upwards [hE.ae_forall_act hzero, hscov] with w hw hcw
  intro y x x' hx hx' hxy hxy'
  have hshift : ∀ u, succ (τ y w) u = succ w (u + y) - y := fun u => hcw y u
  have hxu : x - y ∈ AhlbergHoffman.R418.Back.infAnc (succ (τ y w)) := by
    rw [AhlbergHoffman.R418.Back.mem_infAnc_shift hshift]
    simpa using hx
  have hx'u : x' - y ∈ AhlbergHoffman.R418.Back.infAnc (succ (τ y w)) := by
    rw [AhlbergHoffman.R418.Back.mem_infAnc_shift hshift]
    simpa using hx'
  have hsu : succ (τ y w) (x - y) = 0 := by
    rw [hshift]
    simp [succ, sub_add_cancel, hxy]
  have hsu' : succ (τ y w) (x' - y) = 0 := by
    rw [hshift]
    simp [succ, sub_add_cancel, hxy']
  have heq := hw y (x - y) (x' - y) hxu hx'u hsu hsu'
  have := congrArg (fun z : ℤ × ℤ => z + y) heq
  simpa using this

theorem ae_existsUnique_infinite_predecessor_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P] {Q : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
    {π : Ω → Config} (hE : AhlbergHoffman.R418.IsStationaryExtension P Q τ π)
    {d : Ω → ℤ × ℤ → ℤ × ℤ} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x) :
    ∀ᵐ w ∂Q, ∀ y, (ancestors (arrowPath (d w)) y).Infinite →
      ∃! x, (ancestors (arrowPath (d w)) x).Infinite ∧ x + d w x = y := by
  let succ : Ω → ℤ × ℤ → ℤ × ℤ := fun w x => x + d w x
  filter_upwards [ae_unique_infinite_arrowPredecessor hE hd hcov hgeo, hgeo] with w huniq hgeo y hy
  have hy' : (AhlbergHoffman.R418.Back.anc (succ w) y).Infinite := by
    simpa [ancestors_arrowPath_eq_anc, succ] using hy
  have hpredfin : {x | succ w x = y}.Finite := by
    simpa [succ] using finite_arrowPredecessors_of_rays (hgeo := hgeo) y
  obtain ⟨x, hxy, hxinf⟩ := AhlbergHoffman.R418.Back.exists_pred_mem_infAnc hpredfin hy'
  change (AhlbergHoffman.R418.Back.anc (succ w) x).Infinite at hxinf
  refine ⟨x, ?_, ?_⟩
  · constructor
    · simpa [ancestors_arrowPath_eq_anc, succ, AhlbergHoffman.R418.Back.infAnc] using hxinf
    · simpa [succ] using hxy
  · intro x' hx'
    exact (huniq y x x'
      (by simpa [AhlbergHoffman.R418.Back.infAnc] using hxinf)
      (by simpa [ancestors_arrowPath_eq_anc, succ, AhlbergHoffman.R418.Back.infAnc] using hx'.1)
      (by simpa [succ] using hxy)
      (by simpa [succ] using hx'.2)).symm

end AhlbergHoffman.A2.PartA
