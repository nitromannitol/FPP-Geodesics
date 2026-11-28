/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.Infra.Planar.TreeAngle
/-!
# A simple lattice cycle from four paths

Four lattice paths `f₁, f₂, f₃, f₄` of lengths `l₁, …, l₄`, each joined to the next (and `f₄` to `f₁`),
that are injective and pairwise disjoint away from the junctions, form a simple lattice cycle.
-/
@[expose] public section
open SimpleGraph AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

/-- The concatenation of four paths, continued eastward after its end. -/
def cat4 (f₁ f₂ f₃ f₄ : ℕ → ℤ × ℤ) (l₁ l₂ l₃ l₄ : ℕ) (i : ℕ) : ℤ × ℤ :=
  if i ≤ l₁ then f₁ i
  else if i ≤ l₁ + l₂ then f₂ (i - l₁)
  else if i ≤ l₁ + l₂ + l₃ then f₃ (i - l₁ - l₂)
  else if i ≤ l₁ + l₂ + l₃ + l₄ then f₄ (i - l₁ - l₂ - l₃)
  else ((f₁ 0).1 + ((i - (l₁ + l₂ + l₃ + l₄) : ℕ) : ℤ), (f₁ 0).2)

section
variable {f₁ f₂ f₃ f₄ : ℕ → ℤ × ℤ} {l₁ l₂ l₃ l₄ : ℕ}

theorem cat4_1 {i : ℕ} (h : i ≤ l₁) : cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₁ i := by
  rw [cat4, ite_eq_left h]

theorem cat4_2 (j12 : f₁ l₁ = f₂ 0) {i : ℕ} (h : l₁ ≤ i) (h' : i ≤ l₁ + l₂) :
    cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₂ (i - l₁) := by
  by_cases hi : i ≤ l₁
  · have : i = l₁ := by omega
    subst this
    rw [cat4_1 le_rfl, j12]; simp
  · rw [cat4, ite_eq_right hi, ite_eq_left h']

theorem cat4_3 (j12 : f₁ l₁ = f₂ 0) (j23 : f₂ l₂ = f₃ 0) {i : ℕ} (h : l₁ + l₂ ≤ i)
    (h' : i ≤ l₁ + l₂ + l₃) :
    cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₃ (i - l₁ - l₂) := by
  by_cases hi : i ≤ l₁ + l₂
  · have : i = l₁ + l₂ := by omega
    subst this
    rw [cat4_2 j12 (by omega) le_rfl, show l₁ + l₂ - l₁ = l₂ by omega, j23]
    simp
  · rw [cat4, ite_eq_right (by omega), ite_eq_right hi, ite_eq_left h']

theorem cat4_4 (j12 : f₁ l₁ = f₂ 0) (j23 : f₂ l₂ = f₃ 0) (j34 : f₃ l₃ = f₄ 0) {i : ℕ}
    (h : l₁ + l₂ + l₃ ≤ i) (h' : i ≤ l₁ + l₂ + l₃ + l₄) :
    cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₄ (i - l₁ - l₂ - l₃) := by
  by_cases hi : i ≤ l₁ + l₂ + l₃
  · have : i = l₁ + l₂ + l₃ := by omega
    subst this
    rw [cat4_3 j12 j23 (by omega) le_rfl, show l₁ + l₂ + l₃ - l₁ - l₂ = l₃ by omega, j34]
    simp
  · rw [cat4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hi, ite_eq_left h']

theorem cat4_far (j12 : f₁ l₁ = f₂ 0) (j23 : f₂ l₂ = f₃ 0) (j34 : f₃ l₃ = f₄ 0)
    (j41 : f₄ l₄ = f₁ 0) {i : ℕ} (h : l₁ + l₂ + l₃ + l₄ ≤ i) :
    cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i =
      ((f₁ 0).1 + ((i - (l₁ + l₂ + l₃ + l₄) : ℕ) : ℤ), (f₁ 0).2) := by
  by_cases hi : i ≤ l₁ + l₂ + l₃ + l₄
  · have : i = l₁ + l₂ + l₃ + l₄ := by omega
    subst this
    rw [cat4_4 j12 j23 j34 (by omega) le_rfl, show l₁ + l₂ + l₃ + l₄ - l₁ - l₂ - l₃ = l₄ by omega,
      j41]
    simp
  · rw [cat4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hi]


theorem cat4_adj (a1 : ∀ n < l₁, squareLattice.Adj (f₁ n) (f₁ (n + 1)))
    (a2 : ∀ n < l₂, squareLattice.Adj (f₂ n) (f₂ (n + 1)))
    (a3 : ∀ n < l₃, squareLattice.Adj (f₃ n) (f₃ (n + 1)))
    (a4 : ∀ n < l₄, squareLattice.Adj (f₄ n) (f₄ (n + 1)))
    (j12 : f₁ l₁ = f₂ 0) (j23 : f₂ l₂ = f₃ 0) (j34 : f₃ l₃ = f₄ 0) (j41 : f₄ l₄ = f₁ 0) (n : ℕ) :
    squareLattice.Adj (cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ n) (cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ (n + 1)) := by
  rcases (by omega : n < l₁ ∨ (l₁ ≤ n ∧ n < l₁ + l₂) ∨ (l₁ + l₂ ≤ n ∧ n < l₁ + l₂ + l₃) ∨
    (l₁ + l₂ + l₃ ≤ n ∧ n < l₁ + l₂ + l₃ + l₄) ∨ l₁ + l₂ + l₃ + l₄ ≤ n) with h | h | h | h | h
  · rw [cat4_1 h.le, cat4_1 (by omega)]; exact a1 n h
  · rw [cat4_2 j12 h.1 (by omega), cat4_2 j12 (by omega) (by omega),
      show n + 1 - l₁ = n - l₁ + 1 by omega]
    exact a2 _ (by omega)
  · rw [cat4_3 j12 j23 h.1 (by omega), cat4_3 j12 j23 (by omega) (by omega),
      show n + 1 - l₁ - l₂ = n - l₁ - l₂ + 1 by omega]
    exact a3 _ (by omega)
  · rw [cat4_4 j12 j23 j34 h.1 (by omega), cat4_4 j12 j23 j34 (by omega) (by omega),
      show n + 1 - l₁ - l₂ - l₃ = n - l₁ - l₂ - l₃ + 1 by omega]
    exact a4 _ (by omega)
  · rw [cat4_far j12 j23 j34 j41 h, cat4_far j12 j23 j34 j41 (by omega), squareLattice_adj_iff]
    exact Or.inl ⟨by dsimp only; omega, rfl⟩

theorem cat4_inj
    (i1 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₁ → f₁ i = f₁ j → i = j)
    (i2 : ∀ i j, 1 ≤ i → i ≤ l₂ → 1 ≤ j → j ≤ l₂ → f₂ i = f₂ j → i = j)
    (i3 : ∀ i j, 1 ≤ i → i ≤ l₃ → 1 ≤ j → j ≤ l₃ → f₃ i = f₃ j → i = j)
    (i4 : ∀ i j, 1 ≤ i → i ≤ l₄ → 1 ≤ j → j ≤ l₄ → f₄ i = f₄ j → i = j)
    (d12 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₂ → f₁ i ≠ f₂ j)
    (d13 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₃ → f₁ i ≠ f₃ j)
    (d14 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₄ → f₁ i ≠ f₄ j)
    (d23 : ∀ i j, 1 ≤ i → i ≤ l₂ → 1 ≤ j → j ≤ l₃ → f₂ i ≠ f₃ j)
    (d24 : ∀ i j, 1 ≤ i → i ≤ l₂ → 1 ≤ j → j ≤ l₄ → f₂ i ≠ f₄ j)
    (d34 : ∀ i j, 1 ≤ i → i ≤ l₃ → 1 ≤ j → j ≤ l₄ → f₃ i ≠ f₄ j)
    (j12 : f₁ l₁ = f₂ 0) (j23 : f₂ l₂ = f₃ 0) (j34 : f₃ l₃ = f₄ 0) :
    ∀ i j, 1 ≤ i → i ≤ l₁ + l₂ + l₃ + l₄ → 1 ≤ j → j ≤ l₁ + l₂ + l₃ + l₄ →
      cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ j → i = j := by
  have cls : ∀ i, 1 ≤ i → i ≤ l₁ + l₂ + l₃ + l₄ →
      (i ≤ l₁ ∧ cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₁ i) ∨
      (l₁ < i ∧ i ≤ l₁ + l₂ ∧ cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₂ (i - l₁)) ∨
      (l₁ + l₂ < i ∧ i ≤ l₁ + l₂ + l₃ ∧
        cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₃ (i - l₁ - l₂)) ∨
      (l₁ + l₂ + l₃ < i ∧ cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = f₄ (i - l₁ - l₂ - l₃)) := by
    intro i hi hiL
    by_cases h1 : i ≤ l₁
    · exact Or.inl ⟨h1, cat4_1 h1⟩
    by_cases h2 : i ≤ l₁ + l₂
    · exact Or.inr (Or.inl ⟨by omega, h2, cat4_2 j12 (by omega) h2⟩)
    by_cases h3 : i ≤ l₁ + l₂ + l₃
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, cat4_3 j12 j23 (by omega) h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, cat4_4 j12 j23 j34 (by omega) hiL⟩))
  have key : ∀ i j, 1 ≤ i → i ≤ l₁ + l₂ + l₃ + l₄ → 1 ≤ j → j ≤ l₁ + l₂ + l₃ + l₄ → i ≤ j →
      cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ i = cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ j → i = j := by
    intro i j hi hiL hj hjL hij e
    rcases cls i hi hiL with ⟨a1, ei⟩ | ⟨a1, a2, ei⟩ | ⟨a1, a2, ei⟩ | ⟨a1, ei⟩ <;>
    rcases cls j hj hjL with ⟨b1, ej⟩ | ⟨b1, b2, ej⟩ | ⟨b1, b2, ej⟩ | ⟨b1, ej⟩ <;>
    rw [ei, ej] at e
    · exact i1 _ _ hi a1 hj b1 e
    · exact absurd e (d12 _ _ hi a1 (by omega) (by omega))
    · exact absurd e (d13 _ _ hi a1 (by omega) (by omega))
    · exact absurd e (d14 _ _ hi a1 (by omega) (by omega))
    · omega
    · have := i2 _ _ (by omega) (by omega) (by omega) (by omega) e; omega
    · exact absurd e (d23 _ _ (by omega) (by omega) (by omega) (by omega))
    · exact absurd e (d24 _ _ (by omega) (by omega) (by omega) (by omega))
    · omega
    · omega
    · have := i3 _ _ (by omega) (by omega) (by omega) (by omega) e; omega
    · exact absurd e (d34 _ _ (by omega) (by omega) (by omega) (by omega))
    · omega
    · omega
    · omega
    · have := i4 _ _ (by omega) (by omega) (by omega) (by omega) e; omega
  intro i j hi hiL hj hjL e
  rcases le_total i j with h | h
  · exact key i j hi hiL hj hjL h e
  · exact (key j i hj hjL hi hiL h e.symm).symm

/-- The simple cycle through four paths: its support lies on the four paths and each of its steps
along the paths is a dart. -/
theorem exists_cycle_cat4
    (a1 : ∀ n < l₁, squareLattice.Adj (f₁ n) (f₁ (n + 1)))
    (a2 : ∀ n < l₂, squareLattice.Adj (f₂ n) (f₂ (n + 1)))
    (a3 : ∀ n < l₃, squareLattice.Adj (f₃ n) (f₃ (n + 1)))
    (a4 : ∀ n < l₄, squareLattice.Adj (f₄ n) (f₄ (n + 1)))
    (i1 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₁ → f₁ i = f₁ j → i = j)
    (i2 : ∀ i j, 1 ≤ i → i ≤ l₂ → 1 ≤ j → j ≤ l₂ → f₂ i = f₂ j → i = j)
    (i3 : ∀ i j, 1 ≤ i → i ≤ l₃ → 1 ≤ j → j ≤ l₃ → f₃ i = f₃ j → i = j)
    (i4 : ∀ i j, 1 ≤ i → i ≤ l₄ → 1 ≤ j → j ≤ l₄ → f₄ i = f₄ j → i = j)
    (d12 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₂ → f₁ i ≠ f₂ j)
    (d13 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₃ → f₁ i ≠ f₃ j)
    (d14 : ∀ i j, 1 ≤ i → i ≤ l₁ → 1 ≤ j → j ≤ l₄ → f₁ i ≠ f₄ j)
    (d23 : ∀ i j, 1 ≤ i → i ≤ l₂ → 1 ≤ j → j ≤ l₃ → f₂ i ≠ f₃ j)
    (d24 : ∀ i j, 1 ≤ i → i ≤ l₂ → 1 ≤ j → j ≤ l₄ → f₂ i ≠ f₄ j)
    (d34 : ∀ i j, 1 ≤ i → i ≤ l₃ → 1 ≤ j → j ≤ l₄ → f₃ i ≠ f₄ j)
    (j12 : f₁ l₁ = f₂ 0) (j23 : f₂ l₂ = f₃ 0) (j34 : f₃ l₃ = f₄ 0) (j41 : f₄ l₄ = f₁ 0)
    (hL : 3 ≤ l₁ + l₂ + l₃ + l₄) :
    ∃ P : squareLattice.Walk (f₁ 0) (f₁ 0), P.IsCycle ∧
      (∀ j < l₁, (f₁ j, f₁ (j + 1)) ∈ P.darts.map (·.toProd)) ∧
      (∀ x ∈ P.support, (∃ i ≤ l₁, f₁ i = x) ∨ (∃ i ≤ l₂, f₂ i = x) ∨ (∃ i ≤ l₃, f₃ i = x) ∨
        (∃ i ≤ l₄, f₄ i = x)) := by
  have hadj := cat4_adj a1 a2 a3 a4 j12 j23 j34 j41
  have hinj := cat4_inj i1 i2 i3 i4 d12 d13 d14 d23 d24 d34 j12 j23 j34
  have hF0 : cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ 0 = f₁ 0 := cat4_1 (Nat.zero_le _)
  have hFL : cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ (0 + (l₁ + l₂ + l₃ + l₄)) =
      cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ 0 := by
    rw [zero_add, cat4_4 j12 j23 j34 (by omega) le_rfl,
      show l₁ + l₂ + l₃ + l₄ - l₁ - l₂ - l₃ = l₄ by omega, j41, hF0]
  generalize hF : cat4 f₁ f₂ f₃ f₄ l₁ l₂ l₃ l₄ = F at hadj hinj hF0 hFL
  refine ⟨((seqWalk F hadj 0 _).copy rfl hFL).copy hF0 hF0,
    (Walk.isCycle_copy _ hF0).2 (isCycle_seqWalk hadj hL hFL hinj), fun j hj => ?_, fun x hx => ?_⟩
  · rw [Walk.darts_copy, Walk.darts_copy, darts_seqWalk]
    refine List.mem_map.2 ⟨j, List.mem_range.2 (by omega), ?_⟩
    rw [zero_add, ← hF, cat4_1 hj.le, cat4_1 (by omega)]
  · rw [Walk.support_copy, Walk.support_copy, mem_support_seqWalk_iff] at hx
    obtain ⟨i, hi, hix⟩ := hx
    rw [zero_add, ← hF] at hix
    by_cases h1 : i ≤ l₁
    · rw [cat4_1 h1] at hix; exact Or.inl ⟨i, h1, hix⟩
    by_cases h2 : i ≤ l₁ + l₂
    · rw [cat4_2 j12 (by omega) h2] at hix; exact Or.inr (Or.inl ⟨_, by omega, hix⟩)
    by_cases h3 : i ≤ l₁ + l₂ + l₃
    · rw [cat4_3 j12 j23 (by omega) h3] at hix
      exact Or.inr (Or.inr (Or.inl ⟨_, by omega, hix⟩))
    · rw [cat4_4 j12 j23 j34 (by omega) hi] at hix
      exact Or.inr (Or.inr (Or.inr ⟨_, by omega, hix⟩))

end
end AhlbergHoffman.A2.PartB.Late
