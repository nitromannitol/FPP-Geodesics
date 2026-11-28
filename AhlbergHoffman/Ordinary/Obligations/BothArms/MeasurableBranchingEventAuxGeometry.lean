/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Part1.KonigProjAux
public import AhlbergHoffman.Bigeo.Core.Konig

/-!
# Helpers: the branching event is Borel

A pair of bigeodesics through `x` with a common past is coded by one sequence over the alphabet
`Fin 4 × Fin 4 × Fin 4` (forward letters of `p`, forward letters of `q`, common backward letters). Injectivity
and minimality of the symmetric segments of both words, and `p 1 ≠ q 1` (a test on the first letters), give an
`𝓕`-closed family, hence a Borel projection.
-/

@[expose] public section

open Set
open AhlbergHoffman.Bigeo.Part2

namespace AhlbergHoffman.Ordinary.MeasurableBranchingEventAux

/-! ### The two words of a joint code -/

/-- The word of `p`: its forward letters and the common backward letters. -/
def wordP (ξ : ℕ → Fin 4 × Fin 4 × Fin 4) : ℕ → Fin 4 × Fin 4 :=
  fun n => ((ξ n).1, (ξ n).2.2)

/-- The word of `q`: its forward letters and the common backward letters. -/
def wordQ (ξ : ℕ → Fin 4 × Fin 4 × Fin 4) : ℕ → Fin 4 × Fin 4 :=
  fun n => ((ξ n).2.1, (ξ n).2.2)

theorem decode_congr_nonneg (z : ℤ × ℤ) {ξ η : ℕ → Fin 4 × Fin 4} (h : ∀ n, (ξ n).1 = (η n).1)
    {i : ℤ} (hi : 0 ≤ i) : decode z ξ i = decode z η i := by
  unfold decode
  have h1 : (-i).toNat = 0 := by omega
  have e : ∑ n ∈ Finset.range i.toNat, stepVec (ξ n).1 = ∑ n ∈ Finset.range i.toNat, stepVec (η n).1 :=
    Finset.sum_congr rfl fun n _ => by rw [h n]
  simp only [h1, Finset.range_zero, Finset.sum_empty, e]

theorem decode_congr_nonpos (z : ℤ × ℤ) {ξ η : ℕ → Fin 4 × Fin 4} (h : ∀ n, (ξ n).2 = (η n).2)
    {i : ℤ} (hi : i ≤ 0) : decode z ξ i = decode z η i := by
  unfold decode
  have h1 : i.toNat = 0 := by omega
  have e : ∑ n ∈ Finset.range (-i).toNat, stepVec (ξ n).2 =
      ∑ n ∈ Finset.range (-i).toNat, stepVec (η n).2 :=
    Finset.sum_congr rfl fun n _ => by rw [h n]
  simp only [h1, Finset.range_zero, Finset.sum_empty, e]

theorem decode_one (z : ℤ × ℤ) (ξ : ℕ → Fin 4 × Fin 4) : decode z ξ 1 = z + stepVec (ξ 0).1 := by
  have := decode_nat_succ z ξ 0
  simpa [decode_zero] using this

/-- Two bigeodesics through `x` with a common past are the two words of one joint code. -/
theorem exists_word {x : ℤ × ℤ} {p q : ℤ → ℤ × ℤ} (hp : ∀ i, grid.Adj (p i) (p (i + 1)))
    (hq : ∀ i, grid.Adj (q i) (q (i + 1))) (hp0 : p 0 = x) (hq0 : q 0 = x)
    (hpast : ∀ i : ℤ, i ≤ 0 → p i = q i) :
    ∃ ξ : ℕ → Fin 4 × Fin 4 × Fin 4, p = decode x (wordP ξ) ∧ q = decode x (wordQ ξ) := by
  obtain ⟨ξp, hξp⟩ := exists_code hp
  obtain ⟨ξq, hξq⟩ := exists_code hq
  rw [hp0] at hξp
  rw [hq0] at hξq
  refine ⟨fun n => ((ξp n).1, (ξq n).1, (ξp n).2), hξp, ?_⟩
  funext i
  rcases le_total 0 i with hi | hi
  · rw [congrFun hξq i]
    exact decode_congr_nonneg x (ξ := ξq) (η := wordQ _) (fun n => rfl) hi
  · rw [← hpast i hi, congrFun hξp i]
    exact decode_congr_nonpos x (ξ := ξp) (η := wordQ _) (fun n => rfl) hi

/-! ### The `𝓕`-closed family of joint codes -/

/-- The joint codes of pairs of injective bigeodesics of `ω` through `x` with a common past and different
first steps. -/
def branchSet (x : ℤ × ℤ) (ω : Config) : Set (ℕ → Fin 4 × Fin 4 × Fin 4) :=
  {ξ | Function.Injective (decode x (wordP ξ)) ∧ IsBigeodesic ω (decode x (wordP ξ)) ∧
    Function.Injective (decode x (wordQ ξ)) ∧ IsBigeodesic ω (decode x (wordQ ξ)) ∧
    decode x (wordP ξ) 1 ≠ decode x (wordQ ξ) 1}

/-- The finite condition of the joint word `u`: the symmetric segments of both words are self-avoiding
geodesics, and the first steps differ. -/
def branchE (x : ℤ × ℤ) (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4 × Fin 4) : Set Config :=
  codeE x k (fun i => ((u i).1, (u i).2.2)) ∩ codeE x k (fun i => ((u i).2.1, (u i).2.2)) ∩
    {_ω : Config | stepVec (u 0).1 ≠ stepVec (u 0).2.1}

theorem measurableSet_branchE (x : ℤ × ℤ) (k : ℕ) (u : Fin (k + 1) → Fin 4 × Fin 4 × Fin 4) :
    MeasurableSet (branchE x k u) :=
  ((measurableSet_codeE _ _ _).inter (measurableSet_codeE _ _ _)).inter (MeasurableSet.const _)

theorem mem_branchE_iff (x : ℤ × ℤ) (k : ℕ) (ξ : ℕ → Fin 4 × Fin 4 × Fin 4) (ω : Config) :
    ω ∈ branchE x k (fun i => ξ i) ↔ ω ∈ codeE x k (fun i => wordP ξ i) ∧
      ω ∈ codeE x k (fun i => wordQ ξ i) ∧ stepVec (ξ 0).1 ≠ stepVec (ξ 0).2.1 := by
  simp only [branchE, wordP, wordQ, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.val_zero, and_assoc]

theorem branchSet_eq (x : ℤ × ℤ) (ω : Config) :
    branchSet x ω = {ξ | ∀ k : ℕ, ω ∈ branchE x k (fun i => ξ i)} := by
  ext ξ
  have hp : (Function.Injective (decode x (wordP ξ)) ∧ IsBigeodesic ω (decode x (wordP ξ))) ↔
      ∀ k : ℕ, ω ∈ codeE x k (fun i => wordP ξ i) :=
    Set.ext_iff.1 (codeSet_eq x ω) (wordP ξ)
  have hq : (Function.Injective (decode x (wordQ ξ)) ∧ IsBigeodesic ω (decode x (wordQ ξ))) ↔
      ∀ k : ℕ, ω ∈ codeE x k (fun i => wordQ ξ i) :=
    Set.ext_iff.1 (codeSet_eq x ω) (wordQ ξ)
  have hne : decode x (wordP ξ) 1 ≠ decode x (wordQ ξ) 1 ↔ stepVec (ξ 0).1 ≠ stepVec (ξ 0).2.1 := by
    rw [decode_one, decode_one]
    simp [wordP, wordQ]
  simp only [Set.mem_ofPred_eq, mem_branchE_iff, forall_and, forall_const, ← hp, ← hq, ← hne, branchSet,
    and_assoc]

theorem isFClosed_branchSet (x : ℤ × ℤ) : Bigeo.IsFClosed (fun ω : Config => branchSet x ω) :=
  ⟨branchE x, measurableSet_branchE x, branchSet_eq x⟩

/-- The branching event is the projection of the family of joint codes. -/
theorem branchEvent_eq (x : ℤ × ℤ) :
    {ω : Config | ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1} = {ω | (branchSet x ω).Nonempty} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, q, hpi, hpb, hqi, hqb, hp0, hq0, hpast, hne⟩
    obtain ⟨ξ, hξp, hξq⟩ := exists_word ((isBigeodesic_iff ω p).1 hpb).1
      ((isBigeodesic_iff ω q).1 hqb).1 hp0 hq0 hpast
    subst hξp hξq
    exact ⟨ξ, hpi, hpb, hqi, hqb, hne⟩
  · rintro ⟨ξ, h1, h2, h3, h4, h5⟩
    exact ⟨decode x (wordP ξ), decode x (wordQ ξ), h1, h2, h3, h4, decode_zero _ _, decode_zero _ _,
      fun i hi => decode_congr_nonpos x (ξ := wordP ξ) (η := wordQ ξ) (fun n => rfl) hi, h5⟩

theorem measurableSet_branching (x : ℤ × ℤ) :
    MeasurableSet {ω : Config | ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1} := by
  rw [branchEvent_eq]
  simp only [branchSet_eq]
  exact Bigeo.Part1.measurableSet_nonempty_aux (measurableSet_branchE x)

end AhlbergHoffman.Ordinary.MeasurableBranchingEventAux
