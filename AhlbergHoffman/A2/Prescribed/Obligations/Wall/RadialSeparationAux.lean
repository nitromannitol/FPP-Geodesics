/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane

/-!
# Quarter-turn reduction for the radial separation

The quarter turn of the plane acts on every datum of the radial separation statement: on the period
words, on the staircases, on the walks of the grid, on `toPlane`, `unitDir` and on the cone vector.
The conclusion for the turned data implies the conclusion for the original data
(`radialSep_of_rot`).
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- The quarter turn `(x, y) ↦ (-y, x)` of the plane. -/
@[expose] noncomputable def radialSepRotPlane (x : Plane) : Plane := !₂[-(x 1), x 0]

/-- The quarter turn applied to every letter of a word. -/
@[expose] def radialSepRotWord (w : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  w.map fun s => (-s.2, s.1)

/-- The conclusion of the radial separation statement, for given words and cone vector. -/
@[expose] def RadialSepConclusion (w₁ w₂ : List (ℤ × ℤ)) (u : Plane) : Prop :=
  ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ (c p z : ℤ × ℤ) (Γ : grid.Walk p z), R₀ ≤ ‖toPlane (z - c)‖ →
    ‖unitDir (z - c) - u‖ < ε → R₀ ≤ ‖toPlane (p - c)‖ → ‖unitDir (p - c) + u‖ < ε →
      ∃ v ∈ Γ.support, v ∈ staircaseLine c w₁ '' Set.Ici 0 ∨ v ∈ staircaseLine c w₂ '' Set.Ici 0

/-- The hypotheses of the radial separation statement, with the words and cone vector as data. -/
@[expose] def RadialSepHyp (w₁ w₂ : List (ℤ × ℤ)) (u : Plane) : Prop :=
  IsPeriodWord w₁ ∧ IsPeriodWord w₂ ∧ w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 ≠ 0 ∧ ‖u‖ = 1 ∧
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane w₁.sum + t • toPlane w₂.sum

/-! ### The turned plane -/

@[simp] theorem radialSepRotPlane_apply_zero (x : Plane) : radialSepRotPlane x 0 = -(x 1) := by
  simp [radialSepRotPlane]

@[simp] theorem radialSepRotPlane_apply_one (x : Plane) : radialSepRotPlane x 1 = x 0 := by
  simp [radialSepRotPlane]

theorem radialSepRotPlane_add (x y : Plane) :
    radialSepRotPlane (x + y) = radialSepRotPlane x + radialSepRotPlane y := by
  ext i
  fin_cases i
  · simp; ring
  · simp

theorem radialSepRotPlane_sub (x y : Plane) :
    radialSepRotPlane (x - y) = radialSepRotPlane x - radialSepRotPlane y := by
  ext i
  fin_cases i
  · simp; ring
  · simp

theorem radialSepRotPlane_neg (x : Plane) : radialSepRotPlane (-x) = -radialSepRotPlane x := by
  ext i
  fin_cases i <;> simp

theorem radialSepRotPlane_smul (a : ℝ) (x : Plane) :
    radialSepRotPlane (a • x) = a • radialSepRotPlane x := by
  ext i
  fin_cases i <;> simp

theorem norm_radialSepRotPlane (x : Plane) : ‖radialSepRotPlane x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, radialSepRotPlane_apply_zero, radialSepRotPlane_apply_one,
    norm_neg, add_comm]

theorem toPlane_rot90 (z : ℤ × ℤ) :
    toPlane (Planar.rot90 z) = radialSepRotPlane (toPlane z) := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem unitDir_rot90 (z : ℤ × ℤ) :
    unitDir (Planar.rot90 z) = radialSepRotPlane (unitDir z) := by
  rw [unitDir, unitDir, toPlane_rot90, norm_radialSepRotPlane, radialSepRotPlane_smul]

/-! ### The turned words -/

theorem radialSepRotWord_sum (w : List (ℤ × ℤ)) :
    (radialSepRotWord w).sum = (-w.sum.2, w.sum.1) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [radialSepRotWord, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ext
    · simp; ring
    · simp

theorem radialSepRotWord_length (w : List (ℤ × ℤ)) : (radialSepRotWord w).length = w.length := by
  simp [radialSepRotWord]

theorem radialSepRotWord_isPeriodWord {w : List (ℤ × ℤ)} (h : IsPeriodWord w) :
    IsPeriodWord (radialSepRotWord w) := by
  obtain ⟨hne, ⟨σ₁, σ₂, h1, h2, hs⟩, hp⟩ := h
  refine ⟨?_, ⟨-σ₂, σ₁, ?_, h1, ?_⟩, ?_⟩
  · simpa [radialSepRotWord] using hne
  · rcases h2 with rfl | rfl <;> simp
  · intro s hs'
    simp only [radialSepRotWord, List.mem_map] at hs'
    obtain ⟨s₀, hs₀, rfl⟩ := hs'
    rcases hs s₀ hs₀ with rfl | rfl
    · right; simp
    · left; simp
  · rw [radialSepRotWord_sum]
    unfold IsPrimitiveVec at hp ⊢
    simpa [Int.gcd_neg, Int.gcd_comm] using hp

theorem radialSepRotWord_det (w₁ w₂ : List (ℤ × ℤ)) :
    (radialSepRotWord w₁).sum.1 * (radialSepRotWord w₂).sum.2 -
        (radialSepRotWord w₁).sum.2 * (radialSepRotWord w₂).sum.1 =
      w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 := by
  rw [radialSepRotWord_sum, radialSepRotWord_sum]
  simp only
  ring

theorem toPlane_radialSepRotWord_sum (w : List (ℤ × ℤ)) :
    toPlane (radialSepRotWord w).sum = radialSepRotPlane (toPlane w.sum) := by
  rw [radialSepRotWord_sum, ← toPlane_rot90]
  rfl

theorem radialSepHyp_rot {w₁ w₂ : List (ℤ × ℤ)} {u : Plane} (h : RadialSepHyp w₁ w₂ u) :
    RadialSepHyp (radialSepRotWord w₁) (radialSepRotWord w₂) (radialSepRotPlane u) := by
  obtain ⟨h1, h2, hdet, hu, s, t, hs, ht, hbr⟩ := h
  refine ⟨radialSepRotWord_isPeriodWord h1, radialSepRotWord_isPeriodWord h2, ?_, ?_,
    s, t, hs, ht, ?_⟩
  · rwa [radialSepRotWord_det]
  · rw [norm_radialSepRotPlane, hu]
  · rw [toPlane_radialSepRotWord_sum, toPlane_radialSepRotWord_sum, hbr, radialSepRotPlane_add,
      radialSepRotPlane_smul, radialSepRotPlane_smul]

/-- The turned staircase is the turn of the staircase. -/
theorem radialSep_staircaseLine_rot (c : ℤ × ℤ) (w : List (ℤ × ℤ)) (n : ℤ) :
    staircaseLine (Planar.rot90 c) (radialSepRotWord w) n =
      Planar.rot90 (staircaseLine c w n) := by
  have htake : ∀ m : ℕ, (radialSepRotWord w).take m = radialSepRotWord (w.take m) := by
    intro m
    simp [radialSepRotWord, List.map_take]
  simp only [staircaseLine, radialSepRotWord_length, htake, radialSepRotWord_sum]
  ext
  · simp; ring
  · simp

/-! ### The turned walks -/

/-- The quarter turn as a graph homomorphism of the grid. -/
@[expose] def radialSepRotHom : grid →g grid where
  toFun := Planar.rot90
  map_rel' := fun {a b} h => by
    have h' : Planar.squareLattice.Adj a b := by
      rw [Planar.squareLattice_eq_fromRel]
      exact h
    have := Planar.rot90_adj_iff.2 h'
    rw [Planar.squareLattice_eq_fromRel] at this
    exact this

theorem radialSepRotHom_apply (x : ℤ × ℤ) : radialSepRotHom x = Planar.rot90 x := rfl

/-- The conclusion for the turned data implies the conclusion for the original data. -/
theorem radialSep_of_rot {w₁ w₂ : List (ℤ × ℤ)} {u : Plane}
    (h : RadialSepConclusion (radialSepRotWord w₁) (radialSepRotWord w₂) (radialSepRotPlane u)) :
    RadialSepConclusion w₁ w₂ u := by
  obtain ⟨ε, R₀, hε, H⟩ := h
  refine ⟨ε, R₀, hε, fun c p z Γ h1 h2 h3 h4 => ?_⟩
  have e1 : Planar.rot90 z - Planar.rot90 c = Planar.rot90 (z - c) := Planar.rot90_sub c z
  have e2 : Planar.rot90 p - Planar.rot90 c = Planar.rot90 (p - c) := Planar.rot90_sub c p
  obtain ⟨v, hv, hv'⟩ := H (Planar.rot90 c) (Planar.rot90 p) (Planar.rot90 z)
    ((Γ.map radialSepRotHom).copy (radialSepRotHom_apply p) (radialSepRotHom_apply z))
    (by rw [e1, toPlane_rot90, norm_radialSepRotPlane]; exact h1)
    (by rw [e1, unitDir_rot90, ← radialSepRotPlane_sub, norm_radialSepRotPlane]; exact h2)
    (by rw [e2, toPlane_rot90, norm_radialSepRotPlane]; exact h3)
    (by
      rw [e2, unitDir_rot90, ← radialSepRotPlane_add, norm_radialSepRotPlane]
      exact h4)
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  refine ⟨a, ha, ?_⟩
  have key : ∀ (w : List (ℤ × ℤ)),
      radialSepRotHom a ∈ staircaseLine (Planar.rot90 c) (radialSepRotWord w) '' Set.Ici 0 →
        a ∈ staircaseLine c w '' Set.Ici 0 := by
    rintro w ⟨n, hn, hna⟩
    rw [radialSep_staircaseLine_rot] at hna
    exact ⟨n, hn, Planar.rot90.injective hna⟩
  exact hv'.imp (key w₁) (key w₂)

end AhlbergHoffman.A2.Prescribed
