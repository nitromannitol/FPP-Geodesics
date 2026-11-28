/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux

/-!
# Auxiliary lemmas for `exists_line_of_nestedLines`

The limit line `q j = Q |j| j` of nested lines `Q s` that agree on growing windows agrees with every
`Q s` on the window `|j| ≤ s`; adjacency, injectivity, the bigeodesic property and the block test
involve finitely many indices only, so they pass to the limit.
-/

public section

namespace AhlbergHoffman.A2.EndBoundary

/-- Agreement of all later stages with the stage `|j|` at the index `j`. -/
theorem oneblockLimit_agree (Q : ℕ → ℤ → ℤ × ℤ)
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j) (j : ℤ) (s : ℕ)
    (hs : j.natAbs ≤ s) : Q s j = Q j.natAbs j := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [hagree s j (by rw [Int.abs_eq_natAbs]; omega), ih]

/-- The limit line equals every stage `s` on the window `|j| ≤ s`. -/
theorem oneblockLimit_eq (Q : ℕ → ℤ → ℤ × ℤ)
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j)
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, q j = Q j.natAbs j) (j : ℤ) (s : ℕ) (hs : j.natAbs ≤ s) :
    q j = Q s j := by
  rw [hq j, oneblockLimit_agree Q hagree j s hs]

/-- The limit line is a nearest-neighbour path. -/
theorem oneblockLimit_adj (Q : ℕ → ℤ → ℤ × ℤ)
    (hadj : ∀ s j, grid.Adj (Q s j) (Q s (j + 1)))
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j)
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, q j = Q j.natAbs j) (j : ℤ) :
    grid.Adj (q j) (q (j + 1)) := by
  have h1 := oneblockLimit_eq Q hagree q hq j (j.natAbs + (j + 1).natAbs) (by omega)
  have h2 := oneblockLimit_eq Q hagree q hq (j + 1) (j.natAbs + (j + 1).natAbs) (by omega)
  rw [h1, h2]
  exact hadj _ j

/-- The limit line is injective. -/
theorem oneblockLimit_injective (Q : ℕ → ℤ → ℤ × ℤ) (hinj : ∀ s, Function.Injective (Q s))
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j)
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, q j = Q j.natAbs j) : Function.Injective q := by
  intro i j hij
  have h1 := oneblockLimit_eq Q hagree q hq i (i.natAbs + j.natAbs) (by omega)
  have h2 := oneblockLimit_eq Q hagree q hq j (i.natAbs + j.natAbs) (by omega)
  rw [h1, h2] at hij
  exact hinj _ hij

/-- The segment costs of the limit line are those of the stages on the window. -/
theorem oneblockLimit_lineSegmentCost_eq (ω : Config) (p q : ℤ → ℤ × ℤ)
    (hp : ∀ k, grid.Adj (p k) (p (k + 1))) (hq : ∀ k, grid.Adj (q k) (q (k + 1))) (i j : ℤ)
    (h : ∀ x, i ≤ x → x ≤ j → p x = q x) :
    lineSegmentCost ω p hp i j = lineSegmentCost ω q hq i j := by
  unfold lineSegmentCost
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  have h1 := h k hk.1 hk.2.le
  have h2 := h (k + 1) (by omega) (by omega)
  have e : (⟨s(p k, p (k + 1)), hp k⟩ : grid.edgeSet) = ⟨s(q k, q (k + 1)), hq k⟩ :=
    Subtype.ext (by simp only [h1, h2])
  rw [e]

/-- The limit line is a bigeodesic. -/
theorem oneblockLimit_isBigeodesic (ω : Config) (Q : ℕ → ℤ → ℤ × ℤ)
    (hbi : ∀ s, IsBigeodesic ω (Q s))
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j)
    (hadj : ∀ s j, grid.Adj (Q s j) (Q s (j + 1)))
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, q j = Q j.natAbs j) : IsBigeodesic ω q := by
  rw [AhlbergHoffman.Bigeo.Part2.isBigeodesic_iff]
  refine ⟨oneblockLimit_adj Q hadj hagree q hq, fun a n => ?_⟩
  set s := a.natAbs + (a + n).natAbs with hs
  have hw : ∀ x : ℤ, a ≤ x → x ≤ a + n → Q s x = q x := fun x h1 h2 =>
    (oneblockLimit_eq Q hagree q hq x s (by omega)).symm
  have h := ((AhlbergHoffman.Bigeo.Part2.isBigeodesic_iff ω (Q s)).1 (hbi s)).2 a n
  rw [AhlbergHoffman.Bigeo.Part2.segCost_congr ω (q := q) hw] at h
  rw [h, ← hw a le_rfl (by omega), ← hw (a + n) (by omega) le_rfl]

/-- A block test that holds for all late stages passes to the limit line. -/
theorem oneblockLimit_blockTest (ω : Config) (Q : ℕ → ℤ → ℤ × ℤ)
    (hadj : ∀ s j, grid.Adj (Q s j) (Q s (j + 1)))
    (hagree : ∀ (s : ℕ) (j : ℤ), |j| ≤ (s : ℤ) + 1 → Q (s + 1) j = Q s j)
    (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, q j = Q j.natAbs j) (S : ℕ) (a b : ℤ) (M : ℝ)
    (H : ∀ s', S ≤ s' → BlockTest ω (Q s') (hadj s') a b M) :
    BlockTest ω q (oneblockLimit_adj Q hadj hagree q hq) a b M := by
  intro i j hia hbj P hP
  set s := S + i.natAbs + j.natAbs + a.natAbs + b.natAbs with hs
  have hi : q i = Q s i := oneblockLimit_eq Q hagree q hq i s (by omega)
  have hj : q j = Q s j := oneblockLimit_eq Q hagree q hq j s (by omega)
  have himg : q '' Set.Icc a b = Q s '' Set.Icc a b := by
    refine Set.image_congr fun x hx => ?_
    exact oneblockLimit_eq Q hagree q hq x s (by obtain ⟨h1, h2⟩ := hx; omega)
  have key : ∀ (u v : ℤ × ℤ) (P : grid.Walk u v), u = Q s i → v = Q s j →
      (∀ w ∈ P.support, w ∉ Q s '' Set.Icc a b) →
      lineSegmentCost ω (Q s) (hadj s) i j + M ≤ (walkCost ω P : ℝ) := by
    rintro u v P rfl rfl hP'
    exact H s (by omega) i j hia hbj P hP'
  have hcost : lineSegmentCost ω (Q s) (hadj s) i j =
      lineSegmentCost ω q (oneblockLimit_adj Q hadj hagree q hq) i j :=
    oneblockLimit_lineSegmentCost_eq ω _ _ _ _ i j fun x h1 h2 =>
      (oneblockLimit_eq Q hagree q hq x s (by omega)).symm
  rw [← hcost]
  exact key _ _ P hi hj (by rw [← himg]; exact hP)

end AhlbergHoffman.A2.EndBoundary
