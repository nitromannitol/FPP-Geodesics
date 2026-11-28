/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapSides

/-! # The lower witness bounds every point-to-ray prefix limit -/

@[expose] public section

open Set Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem bracket_lower_at_fork {ω : Config} {𝒰 : Set (ℕ → ℤ × ℤ)}
    {FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ} (env : CompatEnv ω 𝒰 FL FU FE G)
    {x y : ℤ × ℤ} {a : ℕ → ℤ × ℤ} {i : ℕ}
    (ha : a ∈ rays ω (FL x i)) (hasec : EndsIcc (FL x) (FU x) a)
    (hnaL : ¬ Coalesce a (FL x))
    (hrbetween : EndsCCW (FL x) (G y) (FU x))
    (hsplit : splitIndex (fun n => FL x (i + n)) a = 0)
    (hdE : Disjoint (range (fun n => FL x (i + n))) (range (FE x)))
    (haE : Disjoint (range a) (range (FE x)))
    (hdr : Disjoint (range (fun n => FL x (i + n))) (range (G y)))
    (har : Coalesce (G y) a ∨ Disjoint (range (G y)) (range a))
    (p : grid.Walk x y)
    (hp : ∀ z ∈ p.support, z ∉ range (fun n => FL x (i + n)) ∪ range a)
    {k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x (G y) k)
    (hksec : EndsIcc (FL x) (FU x) k) :
    Coalesce a k ∨ EndsCCW (FE x) a k := by
  have hω := env.metric
  obtain ⟨hL, hU, hE⟩ := env.refs x
  have hr := (env.hG y).1
  have hkr := Transfer.mem_rays_of_prefixLimit hk
  let d := fun n => FL x (i + n)
  have hd : d ∈ rays ω (FL x i) := R418.Trap.mem_rays_suffix hL i
  have hcL : Coalesce (FL x) d := bracket_coalesce_suffix (FL x) i
  have haCut : EndsCCW (FE x) (FL x) a := bracket_cut_above_lower (env.ext x) hasec hnaL
  have hext : EndsCCW a (FE x) d := bracket_ends_congr_third hcL haCut.rotate.rotate
  have hne : d ≠ a := hext.left_ne_right.symm
  have hline : range (lineOfRays d a) = range d ∪ range a :=
    bracket_line_range (hd.1.trans ha.1.symm) hne hsplit
  have hxside : ¬ IsRightOf (lineOfRays d a) x :=
    bracket_source_not_right hω hd ha hE hext hdE.symm haE.symm
  have hp' : ∀ z ∈ p.support, z ∉ range (lineOfRays d a) := by
    simpa only [hline] using hp
  have hrside := bracket_target_not_right hr hline hxside p hp' hdr har
  have hrnot : ¬ EndsCCW d (G y) a :=
    bracket_not_between_of_eventually_not_right hω hd ha hr hrside
  have horder : Coalesce (G y) a ∨ EndsCCW a (G y) (FE x) := by
    by_cases hc : Coalesce (G y) a
    · exact Or.inl hc
    right
    have hnrd : ¬ Coalesce (G y) d := fun h =>
      PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hr.2)
        (Glue.isRay_planar hω.1 hL.2) hrbetween.rotate
        (PartA.coalesce_trans h (PartA.coalesce_symmetric hcL))
    have hnda : ¬ Coalesce d a := fun h => hnaL
      (PartA.coalesce_trans (PartA.coalesce_symmetric h) (PartA.coalesce_symmetric hcL))
    have hdra : EndsCCW d a (G y) :=
      (bracket_ends_total hω hd ha hr hnda
        (fun h => hc (PartA.coalesce_symmetric h))
        (fun h => hnrd (PartA.coalesce_symmetric h))).resolve_right hrnot
    have hLra : EndsCCW (FL x) a (G y) :=
      (PartA.endsCCW_congr_coalesce_aux hcL).2 hdra
    exact Transfer.endsCCW_trans_at_cut hLra (cut_FL_lt (env.ext x) hrbetween).rotate
  have hEw := (env.refs (FL x i)).2.2
  have hEcoal := env.Ec x (FL x i)
  have hLEwa : EndsCCW (FL x) a (FE (FL x i)) :=
    bracket_ends_congr_third hEcoal haCut.rotate
  have horderw : Coalesce (G y) a ∨ EndsCCW a (G y) (FE (FL x i)) :=
    horder.imp id (bracket_ends_congr_third hEcoal)
  have hkL : k ≠ FL x :=
    bracket_prefixLimit_ne_reference hω hL ha hEw hr hLEwa horderw hk
  have hkside : ∀ n, ¬ IsRightOf (lineOfRays d a) (k n) :=
    bracket_limit_not_right hω hL ha hline hxside hrside hk
  have hknot : ¬ EndsCCW (FL x) k a := by
    intro ho
    exact bracket_not_between_of_eventually_not_right hω hd ha hkr
      (Eventually.of_forall hkside) ((PartA.endsCCW_congr_coalesce_aux hcL).1 ho)
  by_cases hca : Coalesce a k
  · exact Or.inl hca
  have hnkL : ¬ Coalesce k (FL x) := fun hc =>
    hkL (eq_of_coalesce_of_mem_rays hω hkr hL hc)
  have hkCut := bracket_cut_above_lower (env.ext x) hksec hnkL
  have hnEa : ¬ Coalesce (FE x) a :=
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hE.2)
      (Glue.isRay_planar hω.1 ha.2) haCut
  have hnEk : ¬ Coalesce (FE x) k :=
    PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hE.2)
      (Glue.isRay_planar hω.1 hkr.2) hkCut
  rcases bracket_ends_total hω hE ha hkr hnEa hca hnEk with ho | ho
  · exact Or.inr ho
  · exact (hknot (Transfer.endsCCW_trans_at_cut hkCut ho)).elim

end AhlbergHoffman.A2.PartB.Ideal
