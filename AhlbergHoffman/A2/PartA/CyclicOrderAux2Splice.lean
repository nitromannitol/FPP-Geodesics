/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux2Codes
public import AhlbergHoffman.A2.PartA.NonAlternationAuxPaths

/-!
# Attaching a simple tail while retaining a prescribed prefix
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

open Planar

theorem exists_spliced_ray {a e : ℕ → ℤ × ℤ}
    (ha : Planar.IsRay squareLattice a)
    (he : Planar.IsRay squareLattice e) {n M : ℕ}
    (he0 : e 0 = a n)
    (hoff : ∀ i ≤ M, ∀ j, a i ≠ e j) :
    ∃ f : ℕ → ℤ × ℤ, Planar.IsRay squareLattice f ∧
      (∀ i ≤ M, f i = a i) ∧ Coalesce f e ∧
      (∀ i, (i ≤ n ∧ ∀ k ≤ i, f k = a k) ∨ ∃ j, f i = e j) := by
  classical
  let S : Set ℕ := {j | ∃ i ≤ n, e j = a i}
  have hfin : (e ⁻¹' (a '' Iic n)).Finite :=
    ((finite_Iic n).image a).preimage he.injective.injOn
  have hS : S.Finite := hfin.subset (by
    rintro j ⟨i, hi, hij⟩
    exact ⟨i, hi, hij.symm⟩)
  have hS0 : 0 ∈ S := ⟨n, le_rfl, he0⟩
  obtain ⟨J, hJS, hJ⟩ := hS.exists_maximal ⟨0, hS0⟩
  obtain ⟨I, hIn, hIe⟩ := hJS
  have hMI : M < I := by
    by_contra h
    exact hoff I (by omega) J hIe.symm
  let p := seqWalk a ha.adj 0 I
  let b : ℕ → ℤ × ℤ := fun j => e (J + j)
  have hb : Planar.IsRay squareLattice b := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · exact he.adj (J + j)
    · have := he.injective hij
      omega
  have hb0 : b 0 = a I := by simpa only [b, add_zero] using hIe
  have hb0' : b 0 = a (0 + I) := by simpa only [zero_add] using hb0
  have hp : p.IsPath := isPath_seqWalk a ha.adj 0 I (fun i _ j _ hij => by
    simpa only [zero_add] using ha.injective hij)
  have hplen : p.length = I := length_seqWalk a ha.adj 0 I
  have hpv (i : ℕ) (hi : i ≤ I) : p.getVert i = a i := by
    rw [p.getVert_eq_support_getElem (by omega : i ≤ p.length)]
    simp only [p, support_seqWalk, List.getElem_map, List.getElem_range, zero_add]
  have hboff : ∀ j, 0 < j → b j ∉ p.support := by
    intro j hj hz
    obtain ⟨i, hie, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    have hiI : i ≤ I := by rwa [hplen] at hi
    have hJi : J + j ∈ S := ⟨i, hiI.trans hIn, hie.symm.trans (hpv i hiI)⟩
    have := hJ hJi
    omega
  refine ⟨prependRay p b, isRay_prependRay hp hb hb0' hboff, ?_, ?_, ?_⟩
  · intro i hi
    rw [prependRay_prefix p b (by omega : i ≤ p.length), hpv i (by omega)]
  · refine ⟨p.length, J, fun k => ?_⟩
    exact prependRay_tail p hb0' k
  · intro i
    by_cases hi : i ≤ p.length
    · refine Or.inl ⟨?_, fun k hk => ?_⟩
      · rw [hplen] at hi
        exact hi.trans hIn
      · rw [prependRay_prefix p b (by omega), hpv k (by omega)]
    · exact Or.inr ⟨J + (i - p.length), ite_eq_right hi⟩

end AhlbergHoffman.A2.PartA
