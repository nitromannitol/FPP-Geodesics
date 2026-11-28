/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.BracketTrapOrder
public import AhlbergHoffman.A2.PartB.LateAux.Sector

/-! # A box separating the sources from every confined late witness -/

@[expose] public section

open Set Filter SimpleGraph
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

theorem bracket_eventually_not_inSector {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {L U E : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW U E L) : ∀ᶠ n in atTop, ¬ Late.InSector L U (E n) := by
  have hLp := Glue.isRay_planar hω.1 hL.2
  have hUp := Glue.isRay_planar hω.1 hU.2
  have hEp := Glue.isRay_planar hω.1 hE.2
  have hnEL : ¬ Coalesce E L := fun hc =>
    PartA.not_coalesce_of_endsCCW hLp hEp hext.rotate.rotate (PartA.coalesce_symmetric hc)
  have hnEU : ¬ Coalesce E U := PartA.not_coalesce_of_endsCCW hEp hUp hext.rotate
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Transfer.eventually_notMem_range_of_not_coalesce hω hL hE hnEL).and
      (Transfer.eventually_notMem_range_of_not_coalesce hω hU hE hnEU))
  have hne : L ≠ U := hext.left_ne_right.symm
  have hno : ¬ IsRightOf (lineOfRays L U) (E N) := by
    intro hside
    have hall : ∀ᶠ n in atTop, IsRightOf (lineOfRays L U) (E n) := by
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      exact (isRightOf_iff_of_seq hEp.adj hn (fun j hj _ hline => by
        rcases range_lineOfRays_subset L U hline with hm | hm
        · exact (hN j hj).1 hm
        · exact (hN j hj).2 hm)).1 hside
    have ho := (Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays
      hω hL hU hne hE hnEL hnEU).2 hall
    exact hext.rotate.rotate.not_swap ho
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  rintro (h | h | h)
  · exact (hN n hn).1 h
  · exact (hN n hn).2 h
  · exact hno ((isRightOf_iff_of_seq hEp.adj hn (fun j hj _ hline => by
      rcases range_lineOfRays_subset L U hline with hm | hm
      · exact (hN j hj).1 hm
      · exact (hN j hj).2 hm)).2 h)

/-- The radius controls every witness, not just a selected pair. The finite
connector joins the source roots, the boundary tail misses it and the target,
and confinement makes the entire witness disjoint from the exterior ray. -/
theorem exists_bracket_trap_radius {ω : Config} (hω : IsMetricConfig ω)
    {x y : ℤ × ℤ} {L U E H r : ℕ → ℤ × ℤ}
    (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hE : E ∈ rays ω x)
    (hext : EndsCCW U E L) (hH : H ∈ rays ω x) (hr : r ∈ rays ω y)
    (hnHE : ¬ Coalesce H E) (hnHr : ¬ Coalesce H r)
    (p : grid.Walk x y) :
    ∃ R : ℕ,
      (∀ z ∈ p.support, max |z.1| |z.2| < (R : ℤ)) ∧
      (∀ a : ℕ → ℤ × ℤ, (∀ n, Late.InSector L U (a n)) →
        (∀ n, (R : ℤ) < max |(a n).1| |(a n).2|) → Disjoint (range a) (range E)) ∧
      ∀ i, (R : ℤ) < max |(H i).1| |(H i).2| →
        Disjoint (range (fun n => H (i + n))) (range E) ∧
        Disjoint (range (fun n => H (i + n))) (range r) ∧
        ∀ z ∈ p.support, z ∉ range (fun n => H (i + n)) := by
  obtain ⟨NE, hNE⟩ := eventually_atTop.mp (bracket_eventually_not_inSector hω hL hU hE hext)
  have hHp := Glue.isRay_planar hω.1 hH.2
  have hconn : ∀ᶠ n in atTop, H n ∉ (p.support.toFinset : Set (ℤ × ℤ)) :=
    hHp.tendsto_cofinite p.support.toFinset.finite_toSet.compl_mem_cofinite
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((Transfer.eventually_notMem_range_of_not_coalesce hω hE hH hnHE).and
      (Transfer.eventually_notMem_range_of_not_coalesce hω hr hH hnHr)).and hconn)
  let S : Set (ℤ × ℤ) := H '' {n | n ≤ N} ∪ E '' {n | n ≤ NE} ∪ p.support.toFinset
  have hS : S.Finite :=
    (((Set.finite_Iic N).image H).union ((Set.finite_Iic NE).image E)).union
      p.support.toFinset.finite_toSet
  obtain ⟨R, hR⟩ := PartA.exists_box_bound_of_finite hS
  refine ⟨R, fun z hz => hR z (Or.inr (by simpa using hz)), ?_, ?_⟩
  · intro a hsect haR
    refine disjoint_left.mpr ?_
    rintro z ⟨n, rfl⟩ ⟨j, hj⟩
    by_cases hjN : j ≤ NE
    · have hb := hR (E j) (Or.inl (Or.inr ⟨j, hjN, rfl⟩))
      rw [hj] at hb
      exact (not_lt_of_ge (haR n).le) hb
    · exact hNE j (by omega) (hj ▸ hsect n)
  · intro i hi
    have hNi : N < i := by
      by_contra h
      have hiN : i ≤ N := Nat.le_of_not_gt h
      have hb := hR (H i) (Or.inl (Or.inl ⟨i, hiN, rfl⟩))
      omega
    refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_⟩
    · rintro z ⟨n, rfl⟩ hm
      exact (hN (i + n) (by omega)).1.1 hm
    · rintro z ⟨n, rfl⟩ hm
      exact (hN (i + n) (by omega)).1.2 hm
    · rintro z hz ⟨n, hn⟩
      exact (hN (i + n) (by omega)).2 (by simpa only [hn, Finset.mem_coe,
        List.mem_toFinset] using hz)

/-- Moving to the common fork gives two arms whose separating line contains
their whole vertex sets; no minimizing property of an attachment at `x` is used. -/
theorem bracket_fork {ω : Config} {x : ℤ × ℤ}
    {L a : ℕ → ℤ × ℤ} (hL : L ∈ rays ω x) {i : ℕ}
    (ha : a ∈ rays ω (L i)) (hn : ¬ Coalesce a L) :
    ∃ (j s : ℕ), i ≤ j ∧ (fun n => a (s + n)) ∈ rays ω (L j) ∧
      splitIndex (fun n => L (j + n)) (fun n => a (s + n)) = 0 := by
  let d := fun n => L (i + n)
  have hd := R418.Trap.mem_rays_suffix hL i
  have hne : d ≠ a := by
    intro he
    have hc : Coalesce L d := bracket_coalesce_suffix L i
    rw [he] at hc
    exact hn (PartA.coalesce_symmetric hc)
  let s := splitIndex d a
  have hpre := (splitIndex_spec (hd.1.trans ha.1.symm) hne).1
  have hdiff := (splitIndex_spec (hd.1.trans ha.1.symm) hne).2
  refine ⟨i + s, s, by omega, ?_, ?_⟩
  · have hs := R418.Trap.mem_rays_suffix ha s
    have hroot : a s = L (i + s) := (hpre s le_rfl).symm
    rw [hroot] at hs
    exact hs
  · apply splitIndex_eq
    · intro n hn
      have hn0 : n = 0 := by omega
      subst n
      simpa only [Nat.add_zero] using hpre s le_rfl
    · simpa only [d, Nat.zero_add, Nat.add_assoc] using hdiff

theorem bracket_line_range {a b : ℕ → ℤ × ℤ} (hroot : a 0 = b 0)
    (hne : a ≠ b) (hsplit : splitIndex a b = 0) :
    range (lineOfRays a b) = range a ∪ range b := by
  apply subset_antisymm (range_lineOfRays_subset a b)
  rintro z (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact ⟨-(n : ℤ), by simpa only [hsplit, Nat.zero_add] using lineOfRays_neg' hroot hne n⟩
  · exact ⟨(n : ℤ), by simpa only [hsplit, Nat.zero_add] using lineOfRays_natCast a b n⟩

end AhlbergHoffman.A2.PartB.Ideal
