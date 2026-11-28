/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine.Boundary

/-! # Lattice staircase rays in one of eight directions -/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman
open Set

/-- A unit lattice step. -/
def IsUnitStep (s : ℤ × ℤ) : Prop := s = (1, 0) ∨ s = (-1, 0) ∨ s = (0, 1) ∨ s = (0, -1)

/-- The lattice path from `z` alternating the steps `s₀` and `s₁`. -/
def stairRay (z s₀ s₁ : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  z + (((k + 1) / 2 : ℕ) : ℤ) • s₀ + ((k / 2 : ℕ) : ℤ) • s₁

theorem IsUnitStep.sq {s : ℤ × ℤ} (h : IsUnitStep s) : s.1 * s.1 + s.2 * s.2 = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

theorem stairRay_zero (z s₀ s₁ : ℤ × ℤ) : stairRay z s₀ s₁ 0 = z := by
  simp [stairRay]

theorem stairRay_succ (z s₀ s₁ : ℤ × ℤ) (k : ℕ) :
    stairRay z s₀ s₁ (k + 1) = stairRay z s₀ s₁ k + (if k % 2 = 0 then s₀ else s₁) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have h3 : (2 * j) / 2 = j := by omega
    have h4 : (2 * j + 1) % 2 ≠ 0 := by omega
    have h5 : (2 * j) % 2 = 0 := by omega
    simp only [stairRay, h1, h2, h3, h5, ite_true]
    ext <;> simp <;> ring
  · have h1 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
    have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h3 : (2 * j + 1) / 2 = j := by omega
    have h4 : (2 * j + 1) % 2 ≠ 0 := by omega
    simp only [stairRay, h1, h2, h3, h4, ite_false]
    ext <;> simp <;> ring

theorem stairRay_adj {z s₀ s₁ : ℤ × ℤ} (h₀ : IsUnitStep s₀) (h₁ : IsUnitStep s₁) (k : ℕ) :
    Planar.squareLattice.Adj (stairRay z s₀ s₁ k) (stairRay z s₀ s₁ (k + 1)) := by
  rw [stairRay_succ, Planar.squareLattice_adj]
  have key : ∀ s : ℤ × ℤ, IsUnitStep s →
      |(stairRay z s₀ s₁ k).1 - ((stairRay z s₀ s₁ k) + s).1| +
        |(stairRay z s₀ s₁ k).2 - ((stairRay z s₀ s₁ k) + s).2| = 1 := by
    intro s hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  split_ifs
  · exact key _ h₀
  · exact key _ h₁

/-- The staircase is simple when the two steps do not point against each other. -/
theorem stairRay_injective {z s₀ s₁ : ℤ × ℤ} (h₀ : IsUnitStep s₀) (h₁ : IsUnitStep s₁)
    (hdot : 0 ≤ s₀.1 * s₁.1 + s₀.2 * s₁.2) : Function.Injective (stairRay z s₀ s₁) := by
  have hf : ∀ k : ℕ, ((stairRay z s₀ s₁ k).1 - z.1) * (s₀ + s₁).1 +
      ((stairRay z s₀ s₁ k).2 - z.2) * (s₀ + s₁).2 =
      (k : ℤ) * (1 + (s₀.1 * s₁.1 + s₀.2 * s₁.2)) := by
    intro k
    have hk : (((k + 1) / 2 : ℕ) : ℤ) + ((k / 2 : ℕ) : ℤ) = k := by omega
    have e0 := h₀.sq
    have e1 := h₁.sq
    simp only [stairRay, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← hk]
    linear_combination (((k + 1) / 2 : ℕ) : ℤ) * e0 + ((k / 2 : ℕ) : ℤ) * e1
  intro a b hab
  have := hf a
  rw [hab, hf b] at this
  have hpos : 0 < 1 + (s₀.1 * s₁.1 + s₀.2 * s₁.2) := by omega
  have := mul_right_cancel₀ hpos.ne' this
  exact_mod_cast this.symm

theorem isRay_stairRay {z s₀ s₁ : ℤ × ℤ} (h₀ : IsUnitStep s₀) (h₁ : IsUnitStep s₁)
    (hdot : 0 ≤ s₀.1 * s₁.1 + s₀.2 * s₁.2) :
    Planar.IsRay Planar.squareLattice (stairRay z s₀ s₁) :=
  ⟨stairRay_adj h₀ h₁, stairRay_injective h₀ h₁ hdot⟩

theorem norm_toPlane_of_unitStep {s : ℤ × ℤ} (h : IsUnitStep s) : ‖toPlane s‖ = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;>
  · rw [EuclideanSpace.norm_eq]
    simp [toPlane, Fin.sum_univ_two]

/-- The real position of the staircase. -/
theorem toPlane_stairRay (z s₀ s₁ : ℤ × ℤ) (k : ℕ) :
    toPlane (stairRay z s₀ s₁ k) = toPlane z +
      ((k : ℝ) / 2) • (toPlane s₀ + toPlane s₁) +
      ((((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) / 2) • (toPlane s₀ - toPlane s₁)) := by
  have hk : ((((k + 1) / 2 : ℕ) : ℝ) + ((k / 2 : ℕ) : ℝ)) = k := by
    exact_mod_cast (show (k + 1) / 2 + k / 2 = k by omega)
  have gen : ∀ a b : ℕ, toPlane (z + (a : ℤ) • s₀ + (b : ℤ) • s₁) =
      toPlane z + (a : ℝ) • toPlane s₀ + (b : ℝ) • toPlane s₁ := by
    intro a b
    ext i
    fin_cases i <;> simp [toPlane]
  have e := gen ((k + 1) / 2) (k / 2)
  rw [stairRay, e, ← hk]
  module

theorem stair_coeff_bounds (k : ℕ) :
    0 ≤ ((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) / 2 ∧
      ((((k + 1) / 2 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) / 2 ≤ 1 / 2 := by
  have h1 : k / 2 ≤ (k + 1) / 2 := by omega
  have h2 : (k + 1) / 2 ≤ k / 2 + 1 := by omega
  have h1' : ((k / 2 : ℕ) : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : (((k + 1) / 2 : ℕ) : ℝ) ≤ ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  constructor <;> linarith

end AhlbergHoffman.A2.PartB.Late
