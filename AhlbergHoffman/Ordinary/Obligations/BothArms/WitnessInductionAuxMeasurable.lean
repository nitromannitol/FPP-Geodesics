/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ClosedWordTestsForLines
public import AhlbergHoffman.Bigeo.Part1.KonigProjAux
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import Mathlib.Data.Set.Card

/-!
# Helpers for the induction step of Section 12: witness events and the bond sets `D n`

Source: Part I, Section 12.

* `Witness`: the line conditions of the induction step at the level `c`;
* `bonds`: the set `D n ω` of bonds among the first `n` steps of one of the two arms of every witness (empty when there is
  no witness);
* `measurableSet_exists_witness_avoiding`: the event of a witness avoiding a given set of bonds among the first steps of
  both arms is measurable (the closed word tests of `isFClosed_setOf_isWitness`, and a union over the cutoffs `i₁`);
* `measurableSet_mem_bonds`, `encard_bonds_le`: `{ω | e ∈ D n ω}` is measurable and `D n ω` has at most `2 n` bonds.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.WitnessInductionAux

/-- The line conditions of the induction step at level `c`: an injective bigeodesic `q` through `o` with (12.1), the excess
bound `δ` at the row sites indexed by `I`, and excess at least `c` at all far enough row sites. -/
def Witness (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ) (δ c : ℝ)
    (ω : Config) (q : ℤ → ℤ × ℤ) : Prop :=
  Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = o ∧
    (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
    (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
    (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ, c ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N))

/-- The set `D n ω`: when `ω` has a witness at level `c`, the bonds occurring among the first `n` steps of one of the two
arms of every such witness; the empty set otherwise. -/
def bonds (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ) (δ c : ℝ) (n : ℕ)
    (ω : Config) : Set Edge :=
  {e' : Edge | (∃ q, Witness μ J o n₀ I δ c ω q) ∧ ∀ q, Witness μ J o n₀ I δ c ω q →
    ∃ j < n, (e' : Sym2 (ℤ × ℤ)) = s(q (j : ℤ), q ((j : ℤ) + 1)) ∨
      (e' : Sym2 (ℤ × ℤ)) = s(q (-(j : ℤ)), q (-(j : ℤ) - 1))}

/-- The event that some witness at level `c` avoids the bonds of `Λ` among the first `nΛ` steps of both arms is
measurable. -/
theorem measurableSet_exists_witness_avoiding (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ)
    (I : Set ℤ) (δ c : ℝ) (Λ : Set Edge) (nΛ : ℕ) :
    MeasurableSet {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q ∧ ∀ e ∈ Λ, ∀ j : ℕ, j < nΛ →
      (e : Sym2 (ℤ × ℤ)) ≠ s(q (j : ℤ), q ((j : ℤ) + 1)) ∧
        (e : Sym2 (ℤ × ℤ)) ≠ s(q (-(j : ℤ)), q (-(j : ℤ) - 1))} := by
  classical
  let F := fun (i₁ : ℤ) (ω : Config) => {ξ : ℕ → Fin 4 × Fin 4 |
    Function.Injective (Bigeo.Part2.decode o ξ) ∧ IsBigeodesic ω (Bigeo.Part2.decode o ξ) ∧
    (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane ((Bigeo.Part2.decode o ξ) j - o)) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane ((Bigeo.Part2.decode o ξ) (-(j : ℤ)) - o)) ∈ J) ∧
    (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0))
      ((Bigeo.Part2.decode o ξ) (-(N : ℤ))) ((Bigeo.Part2.decode o ξ) N)) ∧
    (∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ, c ≤ passExcess ω (o + (i, 0))
      ((Bigeo.Part2.decode o ξ) (-(N : ℤ))) ((Bigeo.Part2.decode o ξ) N)) ∧
    (∀ e ∈ Λ, ∀ m : ℕ, m < nΛ →
      (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode o ξ) (m : ℤ), (Bigeo.Part2.decode o ξ) ((m : ℤ) + 1)) ∧
        (e : Sym2 (ℤ × ℤ)) ≠
          s((Bigeo.Part2.decode o ξ) (-(m : ℤ)), (Bigeo.Part2.decode o ξ) (-(m : ℤ) - 1)))}
  have hm : ∀ i₁, MeasurableSet {ω | (F i₁ ω).Nonempty} := by
    intro i₁
    obtain ⟨E, hE, he⟩ := isFClosed_setOf_isWitness μ J o n₀ I δ c i₁ Λ nΛ
    have he' : ∀ ω, F i₁ ω = {ξ | ∀ k, ω ∈ E k (fun i => ξ i)} := he
    simpa only [he'] using Bigeo.Part1.measurableSet_nonempty_aux hE
  have heq : {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q ∧ ∀ e ∈ Λ, ∀ j : ℕ, j < nΛ →
      (e : Sym2 (ℤ × ℤ)) ≠ s(q (j : ℤ), q ((j : ℤ) + 1)) ∧
        (e : Sym2 (ℤ × ℤ)) ≠ s(q (-(j : ℤ)), q (-(j : ℤ) - 1))} =
      ⋃ i₁ : ℤ, {ω | (F i₁ ω).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨q, ⟨hq, hb, h0, hg, hd, i₁, he⟩, hΛ⟩
      obtain ⟨ξ, hξ⟩ := Bigeo.Part2.exists_code ((Bigeo.Part2.isBigeodesic_iff ω q).1 hb).1
      rw [h0] at hξ
      subst q
      exact ⟨i₁, ξ, hq, hb, hg, hd, he, hΛ⟩
    · rintro ⟨i₁, ξ, hq, hb, hg, hd, he, hΛ⟩
      exact ⟨Bigeo.Part2.decode o ξ, ⟨hq, hb, Bigeo.Part2.decode_zero _ _, hg, hd, i₁, he⟩, hΛ⟩
  rw [heq]
  exact MeasurableSet.iUnion hm

/-- The event that a witness at level `c` exists is measurable. -/
theorem measurableSet_exists_witness (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ)
    (I : Set ℤ) (δ c : ℝ) : MeasurableSet {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q} := by
  have h := measurableSet_exists_witness_avoiding μ J o n₀ I δ c ∅ 0
  have heq : {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q} = {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q ∧
      ∀ e ∈ (∅ : Set Edge), ∀ j : ℕ, j < 0 →
        (e : Sym2 (ℤ × ℤ)) ≠ s(q (j : ℤ), q ((j : ℤ) + 1)) ∧
          (e : Sym2 (ℤ × ℤ)) ≠ s(q (-(j : ℤ)), q (-(j : ℤ) - 1))} := by
    ext ω
    simp
  rw [heq]
  exact h

/-- The membership of a fixed bond in `D n ω` is a measurable event: a witness exists, and none avoids the bond among
the first `n` steps of both arms. -/
theorem measurableSet_mem_bonds (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ)
    (δ c : ℝ) (n : ℕ) (e : Edge) : MeasurableSet {ω : Config | e ∈ bonds μ J o n₀ I δ c n ω} := by
  have h1 := measurableSet_exists_witness μ J o n₀ I δ c
  have h2 := measurableSet_exists_witness_avoiding μ J o n₀ I δ c {e} n
  have heq : {ω : Config | e ∈ bonds μ J o n₀ I δ c n ω} =
      {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q} ∩ {ω : Config | ∃ q, Witness μ J o n₀ I δ c ω q ∧
        ∀ e' ∈ ({e} : Set Edge), ∀ j : ℕ, j < n →
          (e' : Sym2 (ℤ × ℤ)) ≠ s(q (j : ℤ), q ((j : ℤ) + 1)) ∧
            (e' : Sym2 (ℤ × ℤ)) ≠ s(q (-(j : ℤ)), q (-(j : ℤ) - 1))}ᶜ := by
    ext ω
    simp only [bonds, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hex, hall⟩
      refine ⟨hex, ?_⟩
      rintro ⟨q, hq, hav⟩
      obtain ⟨j, hj, hj'⟩ := hall q hq
      have := hav e rfl j hj
      tauto
    · rintro ⟨hex, hno⟩
      refine ⟨hex, fun q hq => ?_⟩
      by_contra hcon
      push Not at hcon
      exact hno ⟨q, hq, fun e' he' j hj => by simpa [mem_singleton_iff.1 he'] using hcon j hj⟩
  rw [heq]
  exact h1.inter h2.compl

/-- `D n ω` has at most `2 n` bonds: it is empty without a witness, and otherwise contained in the bonds of the first
`n` steps of both arms of one witness. -/
theorem encard_bonds_le (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ)
    (δ c : ℝ) (n : ℕ) (ω : Config) : (bonds μ J o n₀ I δ c n ω).encard ≤ 2 * n := by
  by_cases h : ∃ q, Witness μ J o n₀ I δ c ω q
  · obtain ⟨q, hq⟩ := h
    let S : Finset (ℕ × Bool) := Finset.range n ×ˢ Finset.univ
    let T : Set (Sym2 (ℤ × ℤ)) := (fun p : ℕ × Bool => if p.2 then s(q (p.1 : ℤ), q ((p.1 : ℤ) + 1))
      else s(q (-(p.1 : ℤ)), q (-(p.1 : ℤ) - 1))) '' (S : Set (ℕ × Bool))
    have hsub : Subtype.val '' bonds μ J o n₀ I δ c n ω ⊆ T := by
      rintro _ ⟨e', ⟨-, hall⟩, rfl⟩
      obtain ⟨j, hj, hj'⟩ := hall q hq
      rcases hj' with h | h
      · exact ⟨(j, true), by simp [S, hj], by simp [h]⟩
      · exact ⟨(j, false), by simp [S, hj], by simp [h]⟩
    have hS : (S : Set (ℕ × Bool)).encard = 2 * n := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      simp [S, mul_comm]
    calc (bonds μ J o n₀ I δ c n ω).encard = (Subtype.val '' bonds μ J o n₀ I δ c n ω).encard :=
          (Subtype.val_injective.encard_image _).symm
      _ ≤ T.encard := Set.encard_le_encard hsub
      _ ≤ (S : Set (ℕ × Bool)).encard := Set.encard_image_le _ _
      _ = 2 * n := hS
  · have : bonds μ J o n₀ I δ c n ω = ∅ := by
      ext e'
      simp only [bonds, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h h'.1
    rw [this]
    simp

end AhlbergHoffman.Ordinary.WitnessInductionAux
