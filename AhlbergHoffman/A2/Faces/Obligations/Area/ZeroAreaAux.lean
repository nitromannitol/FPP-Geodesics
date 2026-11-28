/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.ColumnWalkAux

/-!
# Geometry of the perimeter and of its column projection

Helper for `faceSup_eq_zero_of_strip` (Part II, Section 5.2). For a signed axis `a`,
`|β| ≤ 1` and `N ≥ 1`, every step of the counterclockwise perimeter of `Q_N` is a nearest-neighbour
edge between two sites of the box `K_N`, its column projection is a nearest-neighbour edge or a stay,
and the projected sites lie in the box `K_{3N}`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

/-- A pair of lattice points differing by one of the four unit vectors is a nearest-neighbour
edge. -/
theorem zeroAreaAux_adj_of_sub {x y : ℤ × ℤ}
    (h : y - x = (1, 0) ∨ y - x = (-1, 0) ∨ y - x = (0, 1) ∨ y - x = (0, -1)) :
    grid.Adj x y := by
  simp only [grid, SimpleGraph.fromRel_adj]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.mk_sub_mk, Prod.mk.injEq, Prod.mk_add_mk] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => by simp only [Prod.mk.injEq] at h; omega, Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
  · exact ⟨fun h => by simp only [Prod.mk.injEq] at h; omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
  · exact ⟨fun h => by simp only [Prod.mk.injEq] at h; omega, Or.inl (Or.inr ⟨by omega, by omega⟩)⟩
  · exact ⟨fun h => by simp only [Prod.mk.injEq] at h; omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- A quarter turn of a signed axis is a signed axis. -/
theorem zeroAreaAux_rotZ_axis {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) :
    rotZ a = (1, 0) ∨ rotZ a = (-1, 0) ∨ rotZ a = (0, 1) ∨ rotZ a = (0, -1) := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp [rotZ]

/-- A signed axis, its negative and the quarter turns are the four unit vectors. -/
theorem zeroAreaAux_unit_of_axis {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) :
    (a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) ∧
      (-a = (1, 0) ∨ -a = (-1, 0) ∨ -a = (0, 1) ∨ -a = (0, -1)) := by
  refine ⟨ha, ?_⟩
  rcases ha with rfl | rfl | rfl | rfl <;> simp

/-- The coordinates of `j a + l (Rot a)` are a signed permutation of `(j, l)`. -/
theorem zeroAreaAux_max_abs {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (j l : ℤ) :
    max |(j • a + l • rotZ a).1| |(j • a + l • rotZ a).2| = max |j| |l| := by
  rcases ha with rfl | rfl | rfl | rfl <;> simp [rotZ, max_comm]

/-- The coordinates of the `k`-th perimeter site are at most `N`. -/
theorem zeroAreaAux_coord_bounds (N k : ℕ) (hk : k < 4 * N) :
    0 ≤ (columnWalkCoord N k).1 ∧ (columnWalkCoord N k).1 ≤ N ∧
      0 ≤ (columnWalkCoord N k).2 ∧ (columnWalkCoord N k).2 ≤ N := by
  unfold columnWalkCoord
  split_ifs <;> simp <;> omega

/-- The `k`-th site of the perimeter in terms of `columnWalkCoord`. -/
theorem zeroAreaAux_perimeter_getElem (a : ℤ × ℤ) (N k : ℕ)
    (hk : k < (squarePerimeter a N).length) :
    (squarePerimeter a N)[k] =
      (columnWalkCoord N k).1 • a + (columnWalkCoord N k).2 • rotZ a := by
  have hk4 : k < 4 * N := by simpa using hk
  have h := columnWalk_squarePerimeter_getElem? a N k hk4
  rw [List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

/-- The difference of two perimeter sites reached by a unit step in the coordinates `(j, l)` is a
signed axis. -/
theorem zeroAreaAux_sub_axis {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {j l j' l' : ℤ}
    (h : (j' = j + 1 ∧ l' = l) ∨ (j' = j - 1 ∧ l' = l) ∨ (j' = j ∧ l' = l + 1) ∨
      (j' = j ∧ l' = l - 1)) :
    (j' • a + l' • rotZ a) - (j • a + l • rotZ a) = (1, 0) ∨
      (j' • a + l' • rotZ a) - (j • a + l • rotZ a) = (-1, 0) ∨
      (j' • a + l' • rotZ a) - (j • a + l • rotZ a) = (0, 1) ∨
      (j' • a + l' • rotZ a) - (j • a + l • rotZ a) = (0, -1) := by
  have e : (j' • a + l' • rotZ a) - (j • a + l • rotZ a) = (j' - j) • a + (l' - l) • rotZ a := by
    rw [sub_smul, sub_smul]; abel
  rw [e]
  have hr := zeroAreaAux_rotZ_axis ha
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : j' - j = 1 := by omega
    have e2 : l' - l = 0 := by omega
    rw [e1, e2]; simpa using ha
  · have e1 : j' - j = -1 := by omega
    have e2 : l' - l = 0 := by omega
    rw [e1, e2]; simpa using (zeroAreaAux_unit_of_axis ha).2
  · have e1 : j' - j = 0 := by omega
    have e2 : l' - l = 1 := by omega
    rw [e1, e2]; simpa using hr
  · have e1 : j' - j = 0 := by omega
    have e2 : l' - l = -1 := by omega
    rw [e1, e2]; simpa using (zeroAreaAux_unit_of_axis hr).2

/-- A difference of column multipliers `0` or `±1` gives a stay or a nearest-neighbour edge. -/
theorem zeroAreaAux_adj_or_eq_smul {b : ℤ × ℤ}
    (hb : b = (1, 0) ∨ b = (-1, 0) ∨ b = (0, 1) ∨ b = (0, -1)) {m m' : ℤ}
    (h : m' = m + 1 ∨ m' = m ∨ m' = m - 1) :
    m • b = m' • b ∨ grid.Adj (m • b) (m' • b) := by
  rcases h with rfl | rfl | rfl
  · right
    refine zeroAreaAux_adj_of_sub ?_
    have e : (m + 1) • b - m • b = b := by rw [add_smul]; simp
    rw [e]; exact hb
  · left; rfl
  · right
    refine zeroAreaAux_adj_of_sub ?_
    have e : (m - 1) • b - m • b = -b := by rw [sub_smul]; simp
    rw [e]; exact (zeroAreaAux_unit_of_axis hb).2

/-- The floor of `β j` for `0 ≤ j ≤ N` and `|β| ≤ 1` lies in `[-N, N]`. -/
theorem zeroAreaAux_floor_bounds {β : ℝ} (hβ : |β| ≤ 1) {j : ℤ} {N : ℕ} (h0 : 0 ≤ j)
    (hj : j ≤ N) : -(N : ℤ) ≤ ⌊β * (j : ℝ)⌋ ∧ ⌊β * (j : ℝ)⌋ ≤ N := by
  have hb := abs_le.mp hβ
  have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast h0
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  constructor
  · rw [Int.le_floor]
    push_cast
    nlinarith [hb.1, hb.2]
  · have : ⌊β * (j : ℝ)⌋ < (N : ℤ) + 1 := by
      rw [Int.floor_lt]
      push_cast
      nlinarith [hb.1, hb.2]
    omega

/-- Every step of the perimeter of `Q_N` is a nearest-neighbour edge between two sites of `K_N`;
its column projection is a nearest-neighbour edge or a stay between two sites of `K_{3N}`. -/
theorem zeroAreaAux_perimeter_step {a : ℤ × ℤ}
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) {β : ℝ} (hβ : |β| ≤ 1)
    {N : ℕ} (hN : 0 < N) {p : (ℤ × ℤ) × (ℤ × ℤ)}
    (hp : p ∈ (squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)) :
    grid.Adj p.1 p.2 ∧ max |p.1.1| |p.1.2| ≤ ((3 * N : ℕ) : ℤ) ∧
      max |p.2.1| |p.2.2| ≤ ((3 * N : ℕ) : ℤ) ∧
      (columnProj a β p.1 = columnProj a β p.2 ∨
        grid.Adj (columnProj a β p.1) (columnProj a β p.2)) ∧
      max |(columnProj a β p.1).1| |(columnProj a β p.1).2| ≤ ((3 * N : ℕ) : ℤ) ∧
      max |(columnProj a β p.2).1| |(columnProj a β p.2).2| ≤ ((3 * N : ℕ) : ℤ) := by
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  have hk4 : k < 4 * N := by simpa using hk
  have hmod : (k + 1) % (4 * N) < 4 * N := Nat.mod_lt _ (by omega)
  rw [List.getElem_zip, List.getElem_rotate, zeroAreaAux_perimeter_getElem,
    zeroAreaAux_perimeter_getElem] at hkp
  simp only [squarePerimeter_length] at hkp
  subst hkp
  have hc := zeroAreaAux_coord_bounds N k hk4
  have hc' := zeroAreaAux_coord_bounds N ((k + 1) % (4 * N)) hmod
  have hstep := columnWalkCoord_step N k hk4
  have hmult := columnWalkMult_step hβ N k hk4
  unfold columnWalkMult at hmult
  simp only at hstep ⊢
  generalize columnWalkCoord N k = c at hc hstep hmult ⊢
  generalize columnWalkCoord N ((k + 1) % (4 * N)) = c' at hc' hstep hmult ⊢
  have hr := zeroAreaAux_rotZ_axis ha
  have hbox : ∀ j l : ℤ, 0 ≤ j → j ≤ N → 0 ≤ l → l ≤ N →
      max |(j • a + l • rotZ a).1| |(j • a + l • rotZ a).2| ≤ ((3 * N : ℕ) : ℤ) ∧
      max |(columnProj a β (j • a + l • rotZ a)).1|
        |(columnProj a β (j • a + l • rotZ a)).2| ≤ ((3 * N : ℕ) : ℤ) := by
    intro j l hj0 hjN hl0 hlN
    rw [zeroAreaAux_max_abs ha, columnWalk_columnProj_coord ha β j l]
    have h0 : ∀ m : ℤ, max |(m • rotZ a).1| |(m • rotZ a).2| = |m| := by
      intro m
      have := zeroAreaAux_max_abs ha 0 m
      simp only [zero_smul, zero_add, abs_zero] at this
      rw [this]
      exact max_eq_right (abs_nonneg m)
    rw [h0]
    have hf := zeroAreaAux_floor_bounds hβ hj0 hjN
    push_cast
    constructor
    · rw [max_le_iff]; constructor <;> rw [abs_le] <;> constructor <;> omega
    · rw [abs_le]; constructor <;> omega
  obtain ⟨hb1, hb1'⟩ := hbox c.1 c.2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  obtain ⟨hb2, hb2'⟩ := hbox c'.1 c'.2 hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2
  refine ⟨zeroAreaAux_adj_of_sub (zeroAreaAux_sub_axis ha hstep), hb1, hb2, ?_, hb1', hb2'⟩
  rw [columnWalk_columnProj_coord ha β c.1 c.2, columnWalk_columnProj_coord ha β c'.1 c'.2]
  have hmult' : (c'.2 - ⌊β * (c'.1 : ℝ)⌋) = (c.2 - ⌊β * (c.1 : ℝ)⌋) + 1 ∨
      (c'.2 - ⌊β * (c'.1 : ℝ)⌋) = (c.2 - ⌊β * (c.1 : ℝ)⌋) ∨
      (c'.2 - ⌊β * (c'.1 : ℝ)⌋) = (c.2 - ⌊β * (c.1 : ℝ)⌋) - 1 := hmult
  exact zeroAreaAux_adj_or_eq_smul hr hmult'

end AhlbergHoffman.A2.Faces
