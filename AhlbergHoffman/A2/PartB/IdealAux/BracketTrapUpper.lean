/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapSides

/-! # The upper witness bounds every point-to-ray prefix limit -/

@[expose] public section

open Set Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem bracket_upper_at_fork {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} (env : CompatEnv ω 𝒰 FL FU FE G)
    {x y : ℤ × ℤ} {b : ℕ → ℤ × ℤ} {i : ℕ}
    (hb : b ∈ rays ω (FU x i)) (hbsec : EndsIcc (FL x) (FU x) b)
    (hnbU : ¬ Coalesce b (FU x))
    (hrbetween : EndsCCW (FL x) (G y) (FU x))
    (hsplit : splitIndex (fun n => FU x (i + n)) b = 0)
    (hdE : Disjoint (range (fun n => FU x (i + n))) (range (FE x)))
    (hbE : Disjoint (range b) (range (FE x)))
    (hdr : Disjoint (range (fun n => FU x (i + n))) (range (G y)))
    (hbr : Coalesce (G y) b ∨ Disjoint (range (G y)) (range b))
    (p : grid.Walk x y)
    (hp : ∀ z ∈ p.support, z ∉ range (fun n => FU x (i + n)) ∪ range b)
    {k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x (G y) k)
    (hksec : EndsIcc (FL x) (FU x) k) :
    Coalesce k b ∨ EndsCCW (FE x) k b := by
  have hω := env.metric
  obtain ⟨hL, hU, hE⟩ := env.refs x
  have hr := (env.hG y).1
  have hkr := Transfer.mem_rays_of_prefixLimit hk
  let d := fun n => FU x (i + n)
  have hd : d ∈ rays ω (FU x i) := R418.Trap.mem_rays_suffix hU i
  have hcU : Coalesce (FU x) d := bracket_coalesce_suffix (FU x) i
  have hbCut : EndsCCW (FE x) b (FU x) := bracket_cut_below_upper (env.ext x) hbsec hnbU
  have hext : EndsCCW d (FE x) b :=
    (PartA.endsCCW_congr_coalesce_aux hcU).1 hbCut.rotate.rotate
  have hne : b ≠ d := hext.left_ne_right.symm
  have hsplit' : splitIndex b d = 0 := by
    rw [splitIndex_comm (hd.1.trans hb.1.symm) hne.symm]
    exact hsplit
  have hline' : range (lineOfRays b d) = range b ∪ range d :=
    bracket_line_range (hb.1.trans hd.1.symm) hne hsplit'
  have hline : range (lineOfRays b d) = range d ∪ range b := by
    rw [hline', union_comm]
  have hxside : ¬ IsRightOf (lineOfRays b d) x :=
    bracket_source_not_right hω hb hd hE hext hbE.symm hdE.symm
  have hp' : ∀ z ∈ p.support, z ∉ range (lineOfRays b d) := by
    simpa only [hline] using hp
  have hrside := bracket_target_not_right hr hline hxside p hp' hdr hbr
  have hrnot : ¬ EndsCCW b (G y) d :=
    bracket_not_between_of_eventually_not_right hω hb hd hr hrside
  have horder : Coalesce (G y) b ∨ EndsCCW (FE x) (G y) b := by
    by_cases hc : Coalesce (G y) b
    · exact Or.inl hc
    right
    have hnrd : ¬ Coalesce (G y) d := fun h =>
      PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hU.2)
        (Glue.isRay_planar hω.1 hr.2) hrbetween.rotate.rotate
        (PartA.coalesce_symmetric (PartA.coalesce_trans h (PartA.coalesce_symmetric hcU)))
    have hndb : ¬ Coalesce d b := fun h => hnbU
      (PartA.coalesce_trans (PartA.coalesce_symmetric h) (PartA.coalesce_symmetric hcU))
    have hdrb : EndsCCW d (G y) b :=
      (bracket_ends_total hω hd hr hb (fun h => hnrd (PartA.coalesce_symmetric h))
        hc hndb).resolve_right (fun ho => hrnot ho.rotate)
    have hUrb : EndsCCW (FU x) (G y) b :=
      (PartA.endsCCW_congr_coalesce_aux hcU).2 hdrb
    exact Transfer.endsCCW_trans_at_cut (cut_lt_FU (env.ext x) hrbetween).rotate.rotate hUrb
  have hEw := (env.refs (FU x i)).2.2
  have hEcoal := env.Ec x (FU x i)
  have hUEwb : EndsCCW (FU x) (FE (FU x i)) b :=
    bracket_ends_congr_second hEcoal hbCut.rotate.rotate
  have horderw : Coalesce (G y) b ∨ EndsCCW (FE (FU x i)) (G y) b :=
    horder.imp id ((PartA.endsCCW_congr_coalesce_aux hEcoal).1)
  have hkU : k ≠ FU x :=
    bracket_prefixLimit_ne_reference_reverse hω hU hb hEw hr hUEwb horderw hk
  have hkside : ∀ n, ¬ IsRightOf (lineOfRays b d) (k n) :=
    bracket_limit_not_right hω hU hb hline hxside hrside hk
  have hknot : ¬ EndsCCW b k (FU x) := by
    intro ho
    exact bracket_not_between_of_eventually_not_right hω hb hd hkr
      (Eventually.of_forall hkside) (bracket_ends_congr_third hcU ho)
  by_cases hcb : Coalesce k b
  · exact Or.inl hcb
  have hnkU : ¬ Coalesce k (FU x) := fun hc =>
    hkU (eq_of_coalesce_of_mem_rays hω hkr hU hc)
  have hkCut := bracket_cut_below_upper (env.ext x) hksec hnkU
  have hnEb : ¬ Coalesce (FE x) b := fun hc =>
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hb.2)
      (Glue.isRay_planar hω.1 hE.2) hbCut.rotate (PartA.coalesce_symmetric hc)
  have hnEk : ¬ Coalesce (FE x) k := fun hc =>
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hkr.2)
      (Glue.isRay_planar hω.1 hE.2) hkCut.rotate (PartA.coalesce_symmetric hc)
  rcases bracket_ends_total hω hE hkr hb hnEk hcb hnEb with ho | ho
  · exact Or.inr ho
  · exact (hknot (Transfer.endsCCW_trans_at_cut ho hkCut)).elim

end AhlbergHoffman.A2.PartB.Ideal
