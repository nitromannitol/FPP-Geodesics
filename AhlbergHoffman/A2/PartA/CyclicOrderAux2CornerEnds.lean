/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2TestDirections
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Forward
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2FourEnds
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Chart

/-!
# A forward singleton pair compared with an exterior third direction set
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418 Planar

theorem endsCCW_of_shared_singleton_below {a b c : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a) (hb : Planar.IsRay squareLattice b)
    (hc : Planar.IsRay squareLattice c)
    (hab : (range a ∩ range b).Finite) (hbc : (range b ∩ range c).Finite)
    (hac : (range a ∩ range c).Finite)
    {p : Plane} (hp : 0 < p 0) (hda : dir a = {p}) (hdb : dir b = {p})
    (hdc : dir c ≠ {p})
    (hvertical : ¬(Convex.e1 ∈ dir c ∧ -Convex.e1 ∈ dir c))
    (hbelow : EventuallyBelow a b) : EndsCCW a b c := by
  obtain ⟨_, hKc, hKconn⟩ := dir_nonempty_isCompact_isConnected_of_planar_ray hc
  obtain ⟨q, hqn, hq0, hqp, hqK⟩ := exists_unit_fst_pos_outside_closed_set hKc.isClosed hvertical hp
  obtain ⟨e, he, _, hde⟩ := exists_ray_dir_singleton hqn
  have hqp' : q ∉ dir a := by simpa only [hda, mem_singleton_iff] using hqp
  have hqp'' : q ∉ dir b := by simpa only [hdb, mem_singleton_iff] using hqp
  have hAE := finite_range_inter_of_singleton_dir he hde hqp'
  have hBE := finite_range_inter_of_singleton_dir he hde hqp''
  have hCE := finite_range_inter_of_singleton_dir he hde hqK
  have hEA : (range e ∩ range a).Finite := by simpa only [inter_comm] using hAE
  have hEB : (range e ∩ range b).Finite := by simpa only [inter_comm] using hBE
  have hEC : (range e ∩ range c).Finite := by simpa only [inter_comm] using hCE
  have hpdir : p ∈ dir a := hda.symm ▸ mem_singleton p
  have hpdirb : p ∈ dir b := hdb.symm ▸ mem_singleton p
  have hqdir : q ∈ dir e := hde.symm ▸ mem_singleton q
  have hpn : ‖p‖ = 1 := hpdir.1
  have hpf : 0 < inner ℝ Frame.std.e₁ p := by simpa [Frame.std, Convex.inner_eq] using hp
  have hqf : 0 < inner ℝ Frame.std.e₁ q := by simpa [Frame.std, Convex.inner_eq] using hq0
  have hslne : Frame.std.slope p ≠ Frame.std.slope q := by
    intro heq
    have hpq : p = q := Convex.eq_of_chartSlope_eq Frame.std.orth hpn hqn hpf hqf heq
    exact hqp hpq.symm
  have hAEorder : EndsCCW a b e := by
    apply (endsCCW_iff_cyclic_eventuallyBelow_of_finite_intersections ha hb he hab hBE hAE
      (fst_tendsto_of_singleton_dir ha hda hp) (fst_tendsto_of_singleton_dir hb hdb hp)
      (fst_tendsto_of_singleton_dir he hde hq0)).mpr
    rcases lt_or_gt_of_ne hslne with hlt | hlt
    · exact Or.inl ⟨hbelow, eventuallyBelow_of_singleton_dirs hb he hdb hde hp hq0 hlt⟩
    · exact Or.inr (Or.inr ⟨eventuallyBelow_of_singleton_dirs he ha hde hda hq0 hp hlt, hbelow⟩)
  obtain ⟨w, hw, hwp⟩ : ∃ w ∈ dir c, w ≠ p := by
    by_contra h
    push Not at h
    apply hdc
    apply subset_antisymm (fun w hw => h w hw)
    obtain ⟨w, hw⟩ := hKconn.1
    exact singleton_subset_iff.mpr (h w hw ▸ hw)
  have hqw : q ≠ w := fun heq => hqK (heq.symm ▸ hw)
  have harg_ne {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
      (planeToComplex u).arg ≠ (planeToComplex v).arg := by
    intro heq
    apply hne
    apply slitAngle_injOn_sphere (φ := (-1 : ℂ)) (by norm_num)
      (mem_sphere_zero_iff_norm.mpr hu) (mem_sphere_zero_iff_norm.mpr hv)
    simpa only [slitAngle, neg_neg, star_one, mul_one] using heq
  have hCne (u : Plane) (hu : ‖u‖ = 1) : planeToComplex u ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_planeToComplex u).trans hu ▸ one_ne_zero)
  have hcross : (EndsCCW a e c ∧ EndsCCW b e c) ∨ (EndsCCW a c e ∧ EndsCCW b c e) := by
    rcases argCCW_or_argCCW_of_arg_ne (hCne p hpn) (hCne q hqn) (hCne w hw.1)
      (harg_ne hpn hqn hqp.symm) (harg_ne hqn hw.1 hqw) (harg_ne hpn hw.1 hwp.symm) with ho | ho
    · exact Or.inl
        ⟨endsCCW_of_selected_directions_of_finite_intersections ha he hc hAE hEC hac
          hpdir hqdir hw (Or.inl hda) (Or.inl hde) ho,
         endsCCW_of_selected_directions_of_finite_intersections hb he hc hBE hEC hbc
          hpdirb hqdir hw (Or.inl hdb) (Or.inl hde) ho⟩
    · exact Or.inr
        ⟨(endsCCW_of_selected_directions_of_finite_intersections he ha hc hEA hac hEC
          hqdir hpdir hw (Or.inl hde) (Or.inl hda) ho.rotate.rotate).rotate,
         (endsCCW_of_selected_directions_of_finite_intersections he hb hc hEB hbc hEC
          hqdir hpdirb hw (Or.inl hde) (Or.inl hdb) ho.rotate.rotate).rotate⟩
  exact endsCCW_replace_third hAEorder hcross

end AhlbergHoffman.A2.PartA
