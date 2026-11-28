/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketOrder
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides

/-! # Prefix suffixes and circular comparisons used by the geodesic trap -/

@[expose] public section

open Set Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem bracket_root_self {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) : g ∈ rays ω (g 0) := hg.1.symm ▸ hg

theorem bracket_coalesce_suffix (g : ℕ → ℤ × ℤ) (i : ℕ) :
    Coalesce g (fun n => g (i + n)) := ⟨i, 0, fun n => by rw [Nat.zero_add]⟩

theorem bracket_ends_total {ω : Config} (hω : IsMetricConfig ω)
    {x y z : ℤ × ℤ} {a b c : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω y) (hc : c ∈ rays ω z)
    (hab : ¬ Coalesce a b) (hbc : ¬ Coalesce b c) (hac : ¬ Coalesce a c) :
    EndsCCW a b c ∨ EndsCCW a c b :=
  PartA.endsCCW_or_endsCCW_of_finite_intersections
    (Glue.isRay_planar hω.1 ha.2) (Glue.isRay_planar hω.1 hb.2)
    (Glue.isRay_planar hω.1 hc.2)
    (PartA.finite_range_inter_of_not_coalesce hω (bracket_root_self ha) (bracket_root_self hb) hab)
    (PartA.finite_range_inter_of_not_coalesce hω (bracket_root_self hb) (bracket_root_self hc) hbc)
    (PartA.finite_range_inter_of_not_coalesce hω (bracket_root_self ha) (bracket_root_self hc) hac)

theorem bracket_coalesce_of_meet {G : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hcompat : ∀ x i n, G (G x i) n = G x (i + n))
    {x y : ℤ × ℤ} {i j : ℕ} (hij : G x i = G y j) : Coalesce (G x) (G y) := by
  refine ⟨i, j, fun n => ?_⟩
  rw [← hcompat x i n, ← hcompat y j n, hij]

theorem bracket_prefixLimit_suffix {ω : Config} {x : ℤ × ℤ}
    {r k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x r k) (i : ℕ) :
    IsGeodesicPrefixLimit ω (k i) r (fun n => k (i + n)) := by
  intro m
  refine (hk (i + m)).mono ?_
  rintro j ⟨p, hp, hlen, hagree⟩
  let q := (p.drop i).copy (hagree i (by omega)) rfl
  refine ⟨q, ?_, ?_, ?_⟩
  · change walkCost ω ((p.drop i).copy (hagree i (by omega)) rfl) = _
    rw [Glue.walkCost_copy, R418.Trap.isGeodesic_drop hp i, hagree i (by omega)]
  · simp only [q, Walk.length_copy, Walk.drop_length]
    omega
  · intro n hn
    simp only [q, Walk.getVert_copy, Walk.drop_getVert]
    exact hagree (i + n) (by omega)

/-- A limit equal to the reference is impossible once the target is strictly above
the witness, or coalesces with the witness. This closes the boundary case left
by exclusion of the open region between the two arms. -/
theorem bracket_prefixLimit_ne_reference {ω : Config} (hω : IsMetricConfig ω)
    {x y : ℤ × ℤ} {L E r a k : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) {i : ℕ} (ha : a ∈ rays ω (L i))
    (hE : E ∈ rays ω (L i)) (hr : r ∈ rays ω y)
    (haE : EndsCCW L a E)
    (horder : Coalesce r a ∨ EndsCCW a r E)
    (hk : IsGeodesicPrefixLimit ω x r k) : k ≠ L := by
  intro heq
  subst k
  have htail := bracket_prefixLimit_suffix hk i
  have hLs := R418.Trap.mem_rays_suffix hL i
  have hcL := bracket_coalesce_suffix L i
  have hsep : EndsCCW (fun n => L (i + n)) a E :=
    (PartA.endsCCW_congr_coalesce_aux hcL).1 haE
  rcases horder with hc | ho
  · have he := prefixLimit_eq_of_coalesce hω ha hc htail
    exact hsep.distinct.1 he
  · rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω ha hE hr ho htail with
      hc | hc | hs
    · have he := eq_of_coalesce_of_mem_rays hω hLs ha hc
      exact hsep.distinct.1 he
    · have he := eq_of_coalesce_of_mem_rays hω hLs hE hc
      exact hsep.distinct.2.2 he
    · exact hsep.rotate.not_swap hs

theorem bracket_prefixLimit_ne_reference_reverse {ω : Config} (hω : IsMetricConfig ω)
    {x y : ℤ × ℤ} {U E r b k : ℕ → ℤ × ℤ}
    (hU : U ∈ rays ω x) {i : ℕ} (hb : b ∈ rays ω (U i))
    (hE : E ∈ rays ω (U i)) (hr : r ∈ rays ω y)
    (hbE : EndsCCW U E b)
    (horder : Coalesce r b ∨ EndsCCW E r b)
    (hk : IsGeodesicPrefixLimit ω x r k) : k ≠ U := by
  intro heq
  subst k
  have htail := bracket_prefixLimit_suffix hk i
  have hUs := R418.Trap.mem_rays_suffix hU i
  have hcU := bracket_coalesce_suffix U i
  have hsep : EndsCCW (fun n => U (i + n)) E b :=
    (PartA.endsCCW_congr_coalesce_aux hcU).1 hbE
  rcases horder with hc | ho
  · have he := prefixLimit_eq_of_coalesce hω hb hc htail
    exact hsep.distinct.2.2 he
  · rcases Transfer.prefixLimit_in_endInterval_of_endsCCW hω hE hb hr ho htail with
      hc | hc | hs
    · exact hsep.distinct.1 (eq_of_coalesce_of_mem_rays hω hUs hE hc)
    · exact hsep.distinct.2.2 (eq_of_coalesce_of_mem_rays hω hUs hb hc)
    · exact hsep.rotate.not_swap hs

theorem bracket_cut_above_lower {L U E a : ℕ → ℤ × ℤ}
    (hext : EndsCCW U E L) (hsec : EndsIcc L U a) (hn : ¬ Coalesce a L) :
    EndsCCW E L a := by
  rcases hsec with hc | hc | ho
  · exact (hn hc).elim
  · exact ((PartA.endsCCW_congr_coalesce_aux hc).2 hext).rotate
  · exact cut_FL_lt hext ho

theorem bracket_cut_below_upper {L U E a : ℕ → ℤ × ℤ}
    (hext : EndsCCW U E L) (hsec : EndsIcc L U a) (hn : ¬ Coalesce a U) :
    EndsCCW E a U := by
  rcases hsec with hc | hc | ho
  · exact ((PartA.endsCCW_congr_coalesce_aux hc).2 hext.rotate.rotate).rotate.rotate
  · exact (hn hc).elim
  · exact cut_lt_FU hext ho

theorem bracket_ends_congr_second {E a b a' : ℕ → ℤ × ℤ}
    (hc : Coalesce a a') (ho : EndsCCW E a b) : EndsCCW E a' b :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 ho.rotate).rotate.rotate

theorem bracket_ends_congr_third {E a b b' : ℕ → ℤ × ℤ}
    (hc : Coalesce b b') (ho : EndsCCW E a b) : EndsCCW E a b' :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 ho.rotate.rotate).rotate

end AhlbergHoffman.A2.PartB.Ideal
