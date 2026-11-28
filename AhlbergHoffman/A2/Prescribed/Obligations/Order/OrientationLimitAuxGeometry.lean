/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Grid
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Faces.Core.Column

/-!
# The perimeter of `[0, N]²` and the affine functions on it

Helper for `det_nonneg_of_ae_endsCCW`: the sites and steps of the counterclockwise perimeter of the square
`[0, N]²` are in the box, consecutive sites differ by a unit step, a unit step is a nearest-neighbour
edge, and a linear functional is an affine function of the coordinates of a lattice point.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A unit lattice step. -/
def OrientUnitStep (x y : ℤ × ℤ) : Prop :=
  (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨
    (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1)

instance (x y : ℤ × ℤ) : Decidable (OrientUnitStep x y) := by
  unfold OrientUnitStep; infer_instance

/-- The lattice point lies in the box `[0, N]²`. -/
def OrientInBox (N : ℕ) (x : ℤ × ℤ) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ N ∧ 0 ≤ x.2 ∧ x.2 ≤ N

/-- A unit step is an edge of the grid. -/
theorem OrientUnitStep.adj {x y : ℤ × ℤ} (h : OrientUnitStep x y) : grid.Adj x y := by
  unfold grid
  rw [SimpleGraph.fromRel_adj]
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ := h
  · refine ⟨fun hxy => ?_, Or.inl (Or.inl (Prod.ext (by simpa using h1) (by simpa using h2)))⟩
    subst hxy; omega
  · refine ⟨fun hxy => ?_, Or.inr (Or.inl (Prod.ext (by simp; omega) (by simpa using h2.symm)))⟩
    subst hxy; omega
  · refine ⟨fun hxy => ?_, Or.inl (Or.inr (Prod.ext (by simpa using h1) (by simpa using h2)))⟩
    subst hxy; omega
  · refine ⟨fun hxy => ?_, Or.inr (Or.inr (Prod.ext (by simpa using h1.symm) (by simp; omega)))⟩
    subst hxy; omega

/-- The `k`-th site of the counterclockwise perimeter of `[0, N]²`. -/
def orientPerimPt (N k : ℕ) : ℤ × ℤ :=
  if k < N then ((k : ℤ), 0)
  else if k < 2 * N then ((N : ℤ), (k : ℤ) - N)
  else if k < 3 * N then (3 * (N : ℤ) - k, (N : ℤ))
  else (0, 4 * (N : ℤ) - k)

theorem squarePerimeter_getElem? (N k : ℕ) (hk : k < 4 * N) :
    (squarePerimeter (1, 0) N)[k]? = some (orientPerimPt N k) := by
  unfold squarePerimeter orientPerimPt
  simp only [List.getElem?_append, List.length_append, List.length_map, List.length_range,
    List.getElem?_map]
  by_cases h1 : k < N
  · have a1 : k < N + N := by omega
    have a2 : k < N + N + N := by omega
    simp [h1, a1, a2]
  · by_cases h2 : k < 2 * N
    · have a1 : k < N + N := by omega
      have a2 : k < N + N + N := by omega
      have a3 : k - N < N := by omega
      simp [h1, h2, a1, a2, a3, Prod.ext_iff, rotZ]
      omega
    · by_cases h3 : k < 3 * N
      · have a1 : ¬ k < N + N := by omega
        have a2 : k < N + N + N := by omega
        have a3 : k - (N + N) < N := by omega
        simp [h1, h2, h3, a1, a2, a3, Prod.ext_iff, rotZ]
        omega
      · have a1 : ¬ k < N + N := by omega
        have a2 : ¬ k < N + N + N := by omega
        have a3 : k - (N + N + N) < N := by omega
        simp [h1, h2, h3, a2, a3, Prod.ext_iff, rotZ]
        omega

theorem orientPerimPt_inBox (N k : ℕ) (hk : k < 4 * N) : OrientInBox N (orientPerimPt N k) := by
  unfold orientPerimPt OrientInBox
  split_ifs <;> simp <;> omega

theorem orientPerimPt_step (N k : ℕ) (hk : k < 4 * N) :
    OrientUnitStep (orientPerimPt N k) (orientPerimPt N ((k + 1) % (4 * N))) := by
  have hN : 0 < N := by omega
  unfold OrientUnitStep orientPerimPt
  by_cases hw : k + 1 = 4 * N
  · rw [hw, Nat.mod_self]
    split_ifs <;> simp <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> simp <;> omega

theorem squarePerimeter_getElem (N k : ℕ) (hk : k < (squarePerimeter (1, 0) N).length) :
    (squarePerimeter (1, 0) N)[k] = orientPerimPt N k := by
  have hk4 : k < 4 * N := by simpa using hk
  have h := squarePerimeter_getElem? N k hk4
  rw [List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

theorem squarePerimeter_mem_box {N : ℕ} {x : ℤ × ℤ} (hx : x ∈ squarePerimeter (1, 0) N) :
    OrientInBox N x := by
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  have hk4 : k < 4 * N := by simpa using hk
  rw [squarePerimeter_getElem N k hk] at hkx
  rw [← hkx]
  exact orientPerimPt_inBox N k hk4

theorem squarePerimeter_step {N : ℕ} {p : (ℤ × ℤ) × (ℤ × ℤ)}
    (hp : p ∈ (squarePerimeter (1, 0) N).zip ((squarePerimeter (1, 0) N).rotate 1)) :
    OrientInBox N p.1 ∧ OrientInBox N p.2 ∧ OrientUnitStep p.1 p.2 := by
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
  have hk4 : k < 4 * N := by simpa using hk
  have hmod : (k + 1) % (4 * N) < 4 * N := Nat.mod_lt _ (by omega)
  rw [List.getElem_zip, List.getElem_rotate, squarePerimeter_getElem, squarePerimeter_getElem] at hkp
  simp only [squarePerimeter_length] at hkp
  subst hkp
  exact ⟨orientPerimPt_inBox N k hk4, orientPerimPt_inBox N _ hmod, orientPerimPt_step N k hk4⟩

theorem toPlane_eq_smul (z : ℤ × ℤ) :
    toPlane z = (z.1 : ℝ) • toPlane (1, 0) + (z.2 : ℝ) • toPlane (0, 1) := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A linear functional is an affine function of the coordinates of a lattice point. -/
theorem map_toPlane_eq (ρ : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) :
    ρ (toPlane z) = 0 + ρ (toPlane (1, 0)) * (z.1 : ℝ) + ρ (toPlane (0, 1)) * (z.2 : ℝ) := by
  rw [toPlane_eq_smul, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- The increment of a linear functional along a unit step is bounded by the sum of its values on
the two coordinate vectors. -/
theorem abs_map_toPlane_sub_le (ρ : Plane →L[ℝ] ℝ) {x y : ℤ × ℤ} (h : OrientUnitStep x y) :
    |ρ (toPlane y) - ρ (toPlane x)| ≤ |ρ (toPlane (1, 0))| + |ρ (toPlane (0, 1))| := by
  have hdiff : ρ (toPlane y) - ρ (toPlane x) =
      ρ (toPlane (1, 0)) * ((y.1 : ℝ) - x.1) + ρ (toPlane (0, 1)) * ((y.2 : ℝ) - x.2) := by
    rw [map_toPlane_eq ρ y, map_toPlane_eq ρ x]; ring
  have hd : -1 ≤ y.1 - x.1 ∧ y.1 - x.1 ≤ 1 ∧ -1 ≤ y.2 - x.2 ∧ y.2 - x.2 ≤ 1 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have e1 : |((y.1 : ℝ) - x.1)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2.1⟩
  have e2 : |((y.2 : ℝ) - x.2)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hd.2.2.1, by exact_mod_cast hd.2.2.2⟩
  rw [hdiff]
  calc |ρ (toPlane (1, 0)) * ((y.1 : ℝ) - x.1) + ρ (toPlane (0, 1)) * ((y.2 : ℝ) - x.2)|
      ≤ |ρ (toPlane (1, 0)) * ((y.1 : ℝ) - x.1)| + |ρ (toPlane (0, 1)) * ((y.2 : ℝ) - x.2)| :=
        abs_add_le _ _
    _ = |ρ (toPlane (1, 0))| * |((y.1 : ℝ) - x.1)| + |ρ (toPlane (0, 1))| * |((y.2 : ℝ) - x.2)| := by
        rw [abs_mul, abs_mul]
    _ ≤ |ρ (toPlane (1, 0))| * 1 + |ρ (toPlane (0, 1))| * 1 := by gcongr
    _ = _ := by ring

/-- The norm of a lattice point in the plane is at most the sum of the absolute values of its
coordinates. -/
theorem norm_toPlane_le (z : ℤ × ℤ) : ‖toPlane z‖ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
  rw [toPlane_eq_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖toPlane (1, 0)‖ = 1 := by
    simp [toPlane, EuclideanSpace.norm_eq]
  have h2 : ‖toPlane (0, 1)‖ = 1 := by
    simp [toPlane, EuclideanSpace.norm_eq]
  rw [h1, h2]
  simp

end AhlbergHoffman.A2.Prescribed
