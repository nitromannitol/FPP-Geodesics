/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.BondSwap

/-!
# Helpers for the closed column-walk integral

Helper for `loopIntegral_columnProj_squarePerimeter` (Part II, Section 5.2).

* A closed walk on a line `{m b}` whose steps are unit steps or stays has vanishing line integral
  (the integral of a step `m → m + 1` is `e m`, the reverse step contributes `- e m` by the bond swap,
  so every step is a difference `H m' - H m` and the sum around a closed list telescopes).
* The column projection of the perimeter of `Q_N` is such a closed walk when `|β| ≤ 1`: in the axes
  `(a, Rot a)` the `k`-th perimeter site has coordinates `columnWalkCoord N k`, the multiplier of its
  projection is `columnWalkMult β N k`, and consecutive multipliers differ by `0` or `±1`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-! ### The line integral of a closed walk on a line is a coboundary -/

/-- A two-sided sequence `e` on `ℤ` has a potential `H` with `H (m + 1) - H m = e m`. -/
theorem columnWalk_exists_potential (e : ℤ → ℝ) : ∃ H : ℤ → ℝ, ∀ m, H (m + 1) - H m = e m := by
  refine ⟨fun m => (∑ i ∈ Finset.Ico 0 m, e i) - ∑ i ∈ Finset.Ico m 0, e i, fun m => ?_⟩
  by_cases hm : 0 ≤ m
  · have h1 : Finset.Ico 0 (m + 1) = insert m (Finset.Ico 0 m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico (m + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have h3 : Finset.Ico m 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have h4 : m ∉ Finset.Ico 0 m := by simp
    simp only [h1, h2, h3, Finset.sum_insert h4, Finset.sum_empty]
    ring
  · have h1 : Finset.Ico 0 (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have h2 : Finset.Ico 0 m = ∅ := Finset.Ico_eq_empty (by omega)
    have h3 : Finset.Ico m 0 = insert m (Finset.Ico (m + 1) 0) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h4 : m ∉ Finset.Ico (m + 1) 0 := by simp
    simp only [h1, h2, h3, Finset.sum_insert h4, Finset.sum_empty]
    ring

/-- The sum of a difference over a list. -/
theorem columnWalk_sum_sub {α : Type*} (l : List α) (F G : α → ℝ) :
    (l.map fun p => F p - G p).sum = (l.map F).sum - (l.map G).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- On the line `{m b}` a unit step or a stay `m → m'` has line integral `H m' - H m`, where `H` is the
potential of the integrals `e m` of the steps `m → m + 1`. -/
theorem columnWalk_bondIntegral_line (ω : Config) (f g : ℤ × ℤ → ℝ) (b : ℤ × ℤ) (H : ℤ → ℝ)
    (hH : ∀ m : ℤ, H (m + 1) - H m = bondIntegral ω f g (m • b) ((m + 1) • b)) (m m' : ℤ)
    (h : m' = m + 1 ∨ m' = m ∨ m' = m - 1) :
    bondIntegral ω f g (m • b) (m' • b) = H m' - H m := by
  rcases h with rfl | rfl | rfl
  · exact (hH m).symm
  · simp [bondIntegral_self]
  · have h := hH (m - 1)
    rw [sub_add_cancel] at h
    rw [bondIntegral_swap, ← h]
    ring

/-- A closed walk on the line `{m b}` (the list of multipliers `L`, cyclically) with unit steps or
stays has vanishing closed line integral. -/
theorem columnWalk_loopIntegral_smul (ω : Config) (f g : ℤ × ℤ → ℝ) (b : ℤ × ℤ) (L : List ℤ)
    (hL : ∀ p ∈ L.zip (L.rotate 1), p.2 = p.1 + 1 ∨ p.2 = p.1 ∨ p.2 = p.1 - 1) :
    loopIntegral ω f g (L.map fun m => m • b) = 0 := by
  obtain ⟨H, hH⟩ := columnWalk_exists_potential fun m => bondIntegral ω f g (m • b) ((m + 1) • b)
  unfold loopIntegral
  rw [← List.map_rotate, List.zip_map, List.map_map]
  have hcongr : ((L.zip (L.rotate 1)).map
      ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => bondIntegral ω f g p.1 p.2) ∘
        Prod.map (fun m : ℤ => m • b) (fun m : ℤ => m • b))) =
      (L.zip (L.rotate 1)).map fun p => H p.2 - H p.1 := by
    refine List.map_congr_left fun p hp => ?_
    exact columnWalk_bondIntegral_line ω f g b H hH p.1 p.2 (hL p hp)
  rw [hcongr, columnWalk_sum_sub]
  have hlen : (L.rotate 1).length ≤ L.length := by simp
  have hlen' : L.length ≤ (L.rotate 1).length := by simp
  have e1 : ((L.zip (L.rotate 1)).map fun p => H p.2) = (L.rotate 1).map H := by
    have h := congrArg (List.map H) (List.map_snd_zip hlen)
    rw [List.map_map] at h
    exact h
  have e2 : ((L.zip (L.rotate 1)).map fun p => H p.1) = L.map H := by
    have h := congrArg (List.map H) (List.map_fst_zip hlen')
    rw [List.map_map] at h
    exact h
  rw [e1, e2]
  exact sub_eq_zero.mpr ((List.rotate_perm L 1).map H).sum_eq

/-! ### The perimeter of `Q_N` in the axes `(a, Rot a)` -/

/-- The coordinates `(j, l)` (of the site `j a + l (Rot a)`) of the `k`-th site of the counterclockwise
perimeter of `[0, N]²`. -/
def columnWalkCoord (N k : ℕ) : ℤ × ℤ :=
  if k < N then ((k : ℤ), 0)
  else if k < N + N then ((N : ℤ), ((k - N : ℕ) : ℤ))
  else if k < N + N + N then ((N : ℤ) - ((k - (N + N) : ℕ) : ℤ), (N : ℤ))
  else (0, (N : ℤ) - ((k - (N + N + N) : ℕ) : ℤ))

/-- The multiplier `l - ⌊β j⌋` of the column projection of the `k`-th perimeter site. -/
noncomputable def columnWalkMult (β : ℝ) (N k : ℕ) : ℤ :=
  (columnWalkCoord N k).2 - ⌊β * ((columnWalkCoord N k).1 : ℝ)⌋

/-- The `k`-th site of `squarePerimeter a N` in terms of `columnWalkCoord`. -/
theorem columnWalk_squarePerimeter_getElem? (a : ℤ × ℤ) (N k : ℕ) (hk : k < 4 * N) :
    (squarePerimeter a N)[k]? =
      some ((columnWalkCoord N k).1 • a + (columnWalkCoord N k).2 • rotZ a) := by
  unfold squarePerimeter columnWalkCoord
  simp only [List.getElem?_append, List.length_append, List.length_map, List.length_range,
    List.getElem?_map]
  by_cases h1 : k < N
  · have a1 : k < N + N := by omega
    have a2 : k < N + N + N := by omega
    simp [h1, a1, a2]
  · by_cases h2 : k < N + N
    · have a2 : k < N + N + N := by omega
      have a3 : k - N < N := by omega
      simp [h1, h2, a2, a3]
    · by_cases h3 : k < N + N + N
      · have a3 : k - (N + N) < N := by omega
        simp [h1, h2, h3, a3]
      · have a3 : k - (N + N + N) < N := by omega
        simp [h1, h2, h3, a3]

/-- Consecutive perimeter coordinates (cyclically) differ by a unit step. -/
theorem columnWalkCoord_step (N k : ℕ) (hk : k < 4 * N) :
    let c := columnWalkCoord N k
    let c' := columnWalkCoord N ((k + 1) % (4 * N))
    (c'.1 = c.1 + 1 ∧ c'.2 = c.2) ∨ (c'.1 = c.1 - 1 ∧ c'.2 = c.2) ∨
      (c'.1 = c.1 ∧ c'.2 = c.2 + 1) ∨ (c'.1 = c.1 ∧ c'.2 = c.2 - 1) := by
  intro c c'
  have hN : 0 < N := by omega
  simp only [c, c', columnWalkCoord]
  by_cases hw : k + 1 = 4 * N
  · rw [hw, Nat.mod_self]
    split_ifs <;> simp <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> simp <;> omega

/-- A unit step or stay in `j` moves `⌊β j⌋` by at most one when `|β| ≤ 1`. -/
theorem columnWalk_floor_step {β : ℝ} (hβ : |β| ≤ 1) {j j' : ℤ}
    (h : j' = j + 1 ∨ j' = j ∨ j' = j - 1) :
    ⌊β * (j : ℝ)⌋ - 1 ≤ ⌊β * (j' : ℝ)⌋ ∧ ⌊β * (j' : ℝ)⌋ ≤ ⌊β * (j : ℝ)⌋ + 1 := by
  have hb := abs_le.mp hβ
  have hup : β * (j' : ℝ) ≤ β * (j : ℝ) + 1 := by
    rcases h with rfl | rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]
  have hlo : β * (j : ℝ) - 1 ≤ β * (j' : ℝ) := by
    rcases h with rfl | rfl | rfl <;> push_cast <;> nlinarith [hb.1, hb.2]
  constructor
  · calc ⌊β * (j : ℝ)⌋ - 1 = ⌊β * (j : ℝ) - 1⌋ := (Int.floor_sub_one _).symm
      _ ≤ ⌊β * (j' : ℝ)⌋ := Int.floor_mono hlo
  · calc ⌊β * (j' : ℝ)⌋ ≤ ⌊β * (j : ℝ) + 1⌋ := Int.floor_mono hup
      _ = ⌊β * (j : ℝ)⌋ + 1 := Int.floor_add_one _

/-- Consecutive column multipliers of the perimeter (cyclically) differ by `0` or `±1` when `|β| ≤ 1`. -/
theorem columnWalkMult_step {β : ℝ} (hβ : |β| ≤ 1) (N k : ℕ) (hk : k < 4 * N) :
    columnWalkMult β N ((k + 1) % (4 * N)) = columnWalkMult β N k + 1 ∨
      columnWalkMult β N ((k + 1) % (4 * N)) = columnWalkMult β N k ∨
      columnWalkMult β N ((k + 1) % (4 * N)) = columnWalkMult β N k - 1 := by
  have hs := columnWalkCoord_step N k hk
  simp only at hs
  unfold columnWalkMult
  generalize columnWalkCoord N k = c at hs ⊢
  generalize columnWalkCoord N ((k + 1) % (4 * N)) = c' at hs ⊢
  obtain ⟨j, l⟩ := c
  obtain ⟨j', l'⟩ := c'
  simp only at hs ⊢
  have hf := columnWalk_floor_step hβ (j := j) (j' := j')
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hf (Or.inl h1); omega
  · have := hf (Or.inr (Or.inr h1)); omega
  · have := hf (Or.inr (Or.inl h1)); subst h1; omega
  · have := hf (Or.inr (Or.inl h1)); subst h1; omega

/-- The column projection of a site `j a + l (Rot a)` is `(l - ⌊β j⌋) (Rot a)`. -/
theorem columnWalk_columnProj_coord {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (j l : ℤ) :
    columnProj a β (j • a + l • rotZ a) = (l - ⌊β * (j : ℝ)⌋) • rotZ a := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp [columnProj, dotZ, rotZ]

/-- The column projection of the perimeter is the list of multiples `m (Rot a)` of the multipliers
`columnWalkMult β N k`. -/
theorem columnWalk_map_columnProj {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (N : ℕ) :
    (squarePerimeter a N).map (columnProj a β) =
      ((List.range (4 * N)).map (columnWalkMult β N)).map fun m => m • rotZ a := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < 4 * N
  · rw [List.getElem?_map, columnWalk_squarePerimeter_getElem? a N k hk,
      List.getElem?_map, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, columnWalk_columnProj_coord ha, columnWalkMult]
  · have h1 : (squarePerimeter a N)[k]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    have h2 : (List.range (4 * N))[k]? = none := by
      rw [List.getElem?_eq_none_iff]; simp; omega
    rw [List.getElem?_map, h1, List.getElem?_map, List.getElem?_map, h2]
    rfl

/-- The cyclic consecutive pairs of the multiplier list differ by `0` or `±1`. -/
theorem columnWalk_mult_steps {β : ℝ} (hβ : |β| ≤ 1) (N : ℕ) :
    ∀ p ∈ ((List.range (4 * N)).map (columnWalkMult β N)).zip
        (((List.range (4 * N)).map (columnWalkMult β N)).rotate 1),
      p.2 = p.1 + 1 ∨ p.2 = p.1 ∨ p.2 = p.1 - 1 := by
  intro p hp
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  have hk4 : k < 4 * N := by simpa using hk
  rw [List.getElem_zip, List.getElem_rotate] at hkp
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hkp
  subst hkp
  exact columnWalkMult_step hβ N k hk4

end AhlbergHoffman.A2.Faces
