/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Core.Konig
public import AhlbergHoffman.Bigeo.Part1.KonigSelAux
public import AhlbergHoffman.Bigeo.Part1.KonigDenseAux
public import AhlbergHoffman.Ordinary.Obligations.BothArms.ClosedWordTestsForLines

/-!
# The measurable selection of the witness line

The sets of codes of witness lines with a given eventual cutoff `i₁` form an `𝓕`-closed family
(`isFClosed_setOf_isWitness`). Enumerating the cutoffs, the first one in the enumeration admitting a witness is a measurable index; on
each measurable piece the lexicographically least code of the corresponding closed family is a measurable selection
(`Bigeo.Part1.exists_measurable_lexLeast_sel`). The selected code is decoded to a bi-infinite path through the origin,
coordinatewise a finite sum of measurable steps.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.MeasurableWitnessSelectionAux

/-- A coordinatewise measurable selection of an element of the first nonempty member of a countable sequence of
`𝓕`-closed families, over a finite discrete alphabet. -/
theorem exists_measurable_sel_of_countable {X A : Type*} [MeasurableSpace X] [Finite A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (G : ℕ → X → Set (ℕ → A))
    (hG : ∀ k, Bigeo.IsFClosed (G k)) :
    ∃ ξ : X → ℕ → A, (∀ n, Measurable fun x => ξ x n) ∧
      ∀ x, (∃ k, (G k x).Nonempty) → ∃ k, ξ x ∈ G k x := by
  classical
  let _ : LinearOrder A := LinearOrder.lift' (Finite.equivFin A) (Finite.equivFin A).injective
  choose ζ hζm hζ using fun k => Bigeo.Part1.exists_measurable_lexLeast_sel (hG k)
  have hS : ∀ k, MeasurableSet {x | (G k x).Nonempty} := fun k =>
    Bigeo.Part1.measurableSet_nonempty_dense_aux (hG k)
  let p : ℕ → X → Prop := fun k x => (G k x).Nonempty ∨ ∀ j, ¬ (G j x).Nonempty
  have hnone : MeasurableSet {x : X | ∀ j, ¬ (G j x).Nonempty} := by
    have : {x : X | ∀ j, ¬ (G j x).Nonempty} = (⋃ j, {x | (G j x).Nonempty})ᶜ := by
      ext x
      simp
    rw [this]
    exact (MeasurableSet.iUnion hS).compl
  have hp : ∀ k, MeasurableSet {x | p k x} := fun k => (hS k).union hnone
  have hex : ∀ x, ∃ k, p k x := fun x => by
    by_cases h : ∃ k, (G k x).Nonempty
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr fun j hj => h ⟨j, hj⟩⟩
  refine ⟨fun x n => ζ (Nat.find (hex x)) x n, fun n => ?_, ?_⟩
  · exact Measurable.find (f := fun k x => ζ k x n) (fun k => hζm k n) hp hex
  · rintro x ⟨k, hk⟩
    rcases Nat.find_spec (hex x) with h | h
    · exact ⟨_, (hζ _ x h).1⟩
    · exact absurd hk (h k)

/-- The decoded path through `z` is measurable coordinatewise in a coordinatewise measurable code. -/
theorem measurable_decode {X : Type*} [MeasurableSpace X] {ξ : X → ℕ → Fin 4 × Fin 4}
    (hξ : ∀ n, Measurable fun x => ξ x n) (z : ℤ × ℤ) (i : ℤ) :
    Measurable fun x => Bigeo.Part2.decode z (ξ x) i := by
  unfold Bigeo.Part2.decode
  have h1 : ∀ n, Measurable fun x => Bigeo.Part2.stepVec (ξ x n).1 := fun n =>
    (measurable_of_finite Bigeo.Part2.stepVec).comp (measurable_fst.comp (hξ n))
  have h2 : ∀ n, Measurable fun x => Bigeo.Part2.stepVec (ξ x n).2 := fun n =>
    (measurable_of_finite Bigeo.Part2.stepVec).comp (measurable_snd.comp (hξ n))
  exact (measurable_const.add (Finset.measurable_sum _ fun n _ => h1 n)).add
    (Finset.measurable_sum _ fun n _ => h2 n)

/-- The codes of the witness lines through the origin with eventual cutoff `i₁` (and no avoided bonds). -/
def witnessFam (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (m : ℕ) (i₁ : ℤ)
    (ω : Config) : Set (ℕ → Fin 4 × Fin 4) :=
  {ξ : ℕ → Fin 4 × Fin 4 |
    Function.Injective (Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) ∧ IsBigeodesic ω (Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) ∧
    (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane ((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) j - (0 : ℤ × ℤ))) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane ((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ J) ∧
    (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0))
      ((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) (-(N : ℤ))) ((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) N)) ∧
    (∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ, (m : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0))
      ((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) (-(N : ℤ))) ((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) N)) ∧
    (∀ e ∈ (∅ : Set Edge), ∀ k : ℕ, k < 0 →
      (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) (k : ℤ),
        (Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) ((k : ℤ) + 1)) ∧
        (e : Sym2 (ℤ × ℤ)) ≠ s((Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) (-(k : ℤ)),
          (Bigeo.Part2.decode (0 : ℤ × ℤ) ξ) (-(k : ℤ) - 1)))}

theorem isFClosed_witnessFam (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (m : ℕ)
    (i₁ : ℤ) : Bigeo.IsFClosed (witnessFam μ J n₀ I δ m i₁) :=
  isFClosed_setOf_isWitness μ J 0 n₀ I δ ((m : ℝ) * δ) i₁ ∅ 0

/-- **A measurable selection of the witness line** (the statement of `exists_measurable_witness_selection`, in the helper namespace). -/
theorem witness_selection (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ)
    (m : ℕ) :
    ∃ qs : Config → ℤ → ℤ × ℤ, (∀ i : ℤ, Measurable fun ω => qs ω i) ∧
      ∀ ω : Config, (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))) →
        Function.Injective (qs ω) ∧ IsBigeodesic ω (qs ω) ∧ (qs ω) 0 = (0 : ℤ × ℤ) ∧
        (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane ((qs ω) j - (0 : ℤ × ℤ))) ∈ J ∧
          fderiv ℝ (⇑μ.1) (-toPlane ((qs ω) (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ J) ∧
        (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) ((qs ω) (-(N : ℤ))) ((qs ω) N)) ∧
        (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
          (m : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) ((qs ω) (-(N : ℤ))) ((qs ω) N)) := by
  obtain ⟨ξ, hξm, hξ⟩ := exists_measurable_sel_of_countable (X := Config) (A := Fin 4 × Fin 4)
    (fun k => witnessFam μ J n₀ I δ m (Equiv.intEquivNat.symm k))
    (fun k => isFClosed_witnessFam μ J n₀ I δ m _)
  refine ⟨fun ω => Bigeo.Part2.decode 0 (ξ ω), fun i => measurable_decode hξm 0 i, ?_⟩
  rintro ω ⟨q, hq, hb, h0, hg, hd, i₁, he⟩
  obtain ⟨η, hη⟩ := Bigeo.Part2.exists_code ((Bigeo.Part2.isBigeodesic_iff ω q).1 hb).1
  rw [h0] at hη
  subst hη
  obtain ⟨k, hk⟩ := hξ ω ⟨Equiv.intEquivNat i₁, η, by
    simp only [witnessFam, Equiv.symm_apply_apply, mem_ofPred_eq]
    exact ⟨hq, hb, hg, hd, he, by simp⟩⟩
  obtain ⟨hq', hb', hg', hd', he', -⟩ := hk
  exact ⟨hq', hb', Bigeo.Part2.decode_zero _ _, hg', hd', Equiv.intEquivNat.symm k, he'⟩

end AhlbergHoffman.Ordinary.MeasurableWitnessSelectionAux
