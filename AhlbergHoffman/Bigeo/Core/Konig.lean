/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Basic

/-!
# `𝓕`-closed families of sequence sets

* `IsFClosed F`: a family `(F(x))_{x ∈ 𝒳}` of sets of sequences `ξ ∈ Σ^ℕ₀` over a
  measurable space `(𝒳, 𝓕)` is `𝓕`-closed if there are sets `E_{k,u} ∈ 𝓕` (`k ≥ 1`, `u ∈ Σ^k`) with
  `F(x) = {ξ : ∀ k ≥ 1, x ∈ E_{k, ξ|[0,k)}}`. Prefixes of length `k + 1` are indexed by `k : ℕ`.
* `LexLT ξ η`: `ξ` is strictly smaller than `η` in the lexicographic order of `Σ^ℕ₀`.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo

/-- **`𝓕`-closed families** (display `eq:F-closed`): there are measurable sets `E k u` (`u` a word of
length `k + 1`) with `F x = {ξ | ∀ k, x ∈ E k (ξ|[0, k+1))}`. -/
def IsFClosed {X A : Type*} [MeasurableSpace X] (F : X → Set (ℕ → A)) : Prop :=
  ∃ E : (k : ℕ) → (Fin (k + 1) → A) → Set X, (∀ k u, MeasurableSet (E k u)) ∧
    ∀ x, F x = {ξ | ∀ k : ℕ, x ∈ E k (fun i => ξ i)}

/-- **Strict lexicographic order** on sequences (line 326): `ξ < η` at the first index where they differ. -/
def LexLT {A : Type*} [LT A] (ξ η : ℕ → A) : Prop :=
  ∃ n : ℕ, (∀ m < n, ξ m = η m) ∧ ξ n < η n

end AhlbergHoffman.Bigeo
