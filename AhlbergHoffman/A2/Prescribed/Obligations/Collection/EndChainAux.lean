/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.Core.Metric

/-!
# Helpers for `exists_isRepresentedEnd_of_chain`

Combinatorics of a chain of prescription stages `L k` (lists of finite paths ending at `a k`):

* `endChain_extend`: a path of stage `k` continues, by one common walk `V` of length at least
  `k' - k`, to a path of every later stage `k'`;
* `endChain_long`: every start occurs at every late stage with a path of any prescribed length;
* `endChain_getVert_eq_of_mem`, `endChain_getVert_eq_of_le`: two paths with the same start at the
  same (or at comparable) stages agree on their common length, by uniqueness of finite geodesics
  and the feasibility of the stage.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

variable {ω : Config} {a : ℕ → ℤ × ℤ} {L : (k : ℕ) → List (Σ u : ℤ × ℤ, grid.Walk u (a k))}

/-- A path of stage `k` continues by one common walk `V` of length at least `k' - k` to a path of
every later stage `k'`. -/
theorem endChain_extend
    (hext : ∀ k, ∃ W : grid.Walk (a k) (a (k + 1)), 0 < W.length ∧
      ∀ (y : ℤ × ℤ) (q : grid.Walk y (a k)), (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k →
        (⟨y, q.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1))) ∈ L (k + 1))
    (k : ℕ) : ∀ k', k ≤ k' → ∃ V : grid.Walk (a k) (a k'), k' - k ≤ V.length ∧
      ∀ (y : ℤ × ℤ) (q : grid.Walk y (a k)), (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k →
        (⟨y, q.append V⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k')) ∈ L k' := by
  intro k' hk
  induction k', hk using Nat.le_induction with
  | base => exact ⟨SimpleGraph.Walk.nil, by simp, fun y q hq => by simpa using hq⟩
  | succ k' hk ih =>
    obtain ⟨V, hV, hVL⟩ := ih
    obtain ⟨W, hW, hWL⟩ := hext k'
    refine ⟨V.append W, ?_, fun y q hq => ?_⟩
    · rw [SimpleGraph.Walk.length_append]
      omega
    · rw [SimpleGraph.Walk.append_assoc]
      exact hWL y _ (hVL y q hq)

/-- Every start occurs at every late stage with a path of any prescribed length. -/
theorem endChain_long {site : ℕ → ℤ × ℤ}
    (hext : ∀ k, ∃ W : grid.Walk (a k) (a (k + 1)), 0 < W.length ∧
      ∀ (y : ℤ × ℤ) (q : grid.Walk y (a k)), (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k →
        (⟨y, q.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1))) ∈ L (k + 1))
    (hsite : ∀ k, ∃ ρ : grid.Walk (site k) (a (k + 1)),
      (⟨site k, ρ⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1))) ∈ L (k + 1))
    (hsurj : Function.Surjective site) (y : ℤ × ℤ) (m : ℕ) :
    ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∃ q : grid.Walk y (a k),
      (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k ∧ m ≤ q.length := by
  obtain ⟨j, rfl⟩ := hsurj y
  obtain ⟨ρ, hρ⟩ := hsite j
  refine ⟨j + 1 + m, fun k hk => ?_⟩
  obtain ⟨V, hV, hVL⟩ := endChain_extend hext (j + 1) k (by omega)
  refine ⟨ρ.append V, hVL _ ρ hρ, ?_⟩
  rw [SimpleGraph.Walk.length_append]
  omega

/-- Two paths of the same stage with the same start agree on their common length: both are
prefixes of the geodesics from the start to one terminal of the stage, which is unique. -/
theorem endChain_getVert_eq_of_mem (hω : IsMetricConfig ω) {F : Filter (ℤ × ℤ)}
    (hfeas : ∀ k, ∃ᶠ z in F, ∀ x ∈ L k, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧
      x.2.length < p.length ∧ ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l)
    {k : ℕ} {y : ℤ × ℤ} {q q' : grid.Walk y (a k)}
    (hq : (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k)
    (hq' : (⟨y, q'⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k) {l : ℕ} (hl : l ≤ q.length)
    (hl' : l ≤ q'.length) : q.getVert l = q'.getVert l := by
  obtain ⟨z, hz⟩ := (hfeas k).exists
  obtain ⟨p, hp, -, hpq⟩ := hz _ hq
  obtain ⟨p', hp', -, hpq'⟩ := hz _ hq'
  have hpp : p = p' := (hω.2.2 y z).unique hp hp'
  have h1 : p.getVert l = q.getVert l := hpq l hl
  have h2 : p'.getVert l = q'.getVert l := hpq' l hl'
  rw [← h1, ← h2, hpp]

/-- Two paths with the same start at stages `k ≤ k'` agree on their common length. -/
theorem endChain_getVert_eq_of_le (hω : IsMetricConfig ω) {F : Filter (ℤ × ℤ)}
    (hext : ∀ k, ∃ W : grid.Walk (a k) (a (k + 1)), 0 < W.length ∧
      ∀ (y : ℤ × ℤ) (q : grid.Walk y (a k)), (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k →
        (⟨y, q.append W⟩ : Σ u : ℤ × ℤ, grid.Walk u (a (k + 1))) ∈ L (k + 1))
    (hfeas : ∀ k, ∃ᶠ z in F, ∀ x ∈ L k, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧
      x.2.length < p.length ∧ ∀ l ≤ x.2.length, p.getVert l = x.2.getVert l)
    {k k' : ℕ} (hkk : k ≤ k') {y : ℤ × ℤ} {q : grid.Walk y (a k)} {q' : grid.Walk y (a k')}
    (hq : (⟨y, q⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k)) ∈ L k)
    (hq' : (⟨y, q'⟩ : Σ u : ℤ × ℤ, grid.Walk u (a k')) ∈ L k') {l : ℕ} (hl : l ≤ q.length)
    (hl' : l ≤ q'.length) : q.getVert l = q'.getVert l := by
  obtain ⟨V, -, hV⟩ := endChain_extend hext k k' hkk
  have h1 := endChain_getVert_eq_of_mem hω hfeas (hV y q hq) hq' (l := l)
    (by rw [SimpleGraph.Walk.length_append]; omega) hl'
  rw [← h1, SimpleGraph.Walk.getVert_append']
  simp [hl]

end AhlbergHoffman.A2.Prescribed
