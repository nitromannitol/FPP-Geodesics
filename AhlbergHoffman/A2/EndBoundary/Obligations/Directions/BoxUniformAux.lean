/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.R418.Basic.Plane
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Infra.Shape.Norm

/-!
# Helper for `ae_rays_busemann_box_uniform`

A uniform affine bound `|B(0, w) - ρ(w)| ≤ ε' |w| + C` for all lattice points `w`, over all roots,
rays, Busemann functions and asymptotes, from the clause of the A2 root valid for `|w| ≥ N₀`:
the finitely many small `w` are handled by the domination `|B(0, w)| ≤ T(0, w)`, and the slope `ρ` is
controlled on the finite box by its two values on the unit vectors.
-/

public section

open Filter

namespace AhlbergHoffman.A2.EndBoundary

/-- A linear functional is an affine function of the coordinates of a lattice point. -/
theorem boxUniformAux_map_toPlane (ρ : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) :
    ρ (toPlane z) = ρ (toPlane (1, 0)) * z.1 + ρ (toPlane (0, 1)) * z.2 := by
  have h : toPlane z = (z.1 : ℝ) • toPlane (1, 0) + (z.2 : ℝ) • toPlane (0, 1) := by
    ext i
    fin_cases i <;> simp [toPlane]
  rw [h, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- The clause of the root for `‖toPlane z‖ ≥ N₀`, for an arbitrary Busemann function. -/
theorem boxUniformAux_large (ω : Config) (N₀ ε' : ℝ)
    (h : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
      ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ → ∀ z : ℤ × ℤ, N₀ ≤ ‖toPlane z‖ →
        |B 0 (0 + z) - ρ (toPlane z)| ≤ ε' * ‖toPlane z‖)
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : IsBusemann ω g B) (ρ : Plane →L[ℝ] ℝ) (hρ : BusemannLinearTo ω g ρ)
    (z : ℤ × ℤ) (hz : N₀ ≤ ‖toPlane z‖) :
    |B 0 z - ρ (toPlane z)| ≤ ε' * ‖toPlane z‖ := by
  obtain ⟨B', hB', hρ'⟩ := h x g hg
  have := hρ' ρ hρ z hz
  rw [zero_add] at this
  rwa [R418.isBusemann_unique hB hB']

/-- A uniform affine bound `|B(0, w) - ρ(w)| ≤ ε' |w| + C`. -/
theorem boxUniformAux_bound (ω : Config) (N₀ ε' : ℝ) (hε' : 0 ≤ ε')
    (h : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧
      ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ → ∀ z : ℤ × ℤ, N₀ ≤ ‖toPlane z‖ →
        |B 0 (0 + z) - ρ (toPlane z)| ≤ ε' * ‖toPlane z‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
      ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ → ∀ w : ℤ × ℤ,
        |B 0 w - ρ (toPlane w)| ≤ ε' * ‖toPlane w‖ + C := by
  set m : ℕ := ⌈N₀⌉₊ + 1 with hm
  have hmN : N₀ ≤ (m : ℝ) := by
    have := Nat.le_ceil N₀
    rw [hm]
    push_cast
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < m := by
    rw [hm]
    positivity
  -- the two unit-direction points
  have hn1 : (m : ℝ) ≤ ‖toPlane ((m : ℤ), (0 : ℤ))‖ := by
    simpa using Shape.abs_fst_le_norm_toPlane ((m : ℤ), (0 : ℤ))
  have hn2 : (m : ℝ) ≤ ‖toPlane ((0 : ℤ), (m : ℤ))‖ := by
    simpa using Shape.abs_snd_le_norm_toPlane ((0 : ℤ), (m : ℤ))
  have hn1' : ‖toPlane ((m : ℤ), (0 : ℤ))‖ ≤ m := by
    simpa using R418.norm_toPlane_le_abs_add_abs ((m : ℤ), (0 : ℤ))
  have hn2' : ‖toPlane ((0 : ℤ), (m : ℤ))‖ ≤ m := by
    simpa using R418.norm_toPlane_le_abs_add_abs ((0 : ℤ), (m : ℤ))
  -- bound on `ρ` at a far lattice point
  have hrho : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
      ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ → ∀ v : ℤ × ℤ, N₀ ≤ ‖toPlane v‖ →
        |ρ (toPlane v)| ≤ (passageTime ω 0 v : ℝ) + ε' * ‖toPlane v‖ := by
    intro x g hg B hB ρ hρ v hv
    have h1 := boxUniformAux_large ω N₀ ε' h x g hg B hB ρ hρ v hv
    have h2 := R418.isBusemann_abs_le hB 0 v
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    obtain ⟨b1, b2⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set D1 : ℝ := (passageTime ω 0 ((m : ℤ), (0 : ℤ)) : ℝ) + ε' * m with hD1
  set D2 : ℝ := (passageTime ω 0 ((0 : ℤ), (m : ℤ)) : ℝ) + ε' * m with hD2
  have hD1nn : 0 ≤ D1 := by rw [hD1]; positivity
  have hD2nn : 0 ≤ D2 := by rw [hD2]; positivity
  have hrho1 : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
      ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ → (m : ℝ) * |ρ (toPlane (1, 0))| ≤ D1 := by
    intro x g hg B hB ρ hρ
    have h1 := hrho x g hg B hB ρ hρ ((m : ℤ), (0 : ℤ)) (hmN.trans hn1)
    have h3 : ρ (toPlane ((m : ℤ), (0 : ℤ))) = ρ (toPlane (1, 0)) * m := by
      rw [boxUniformAux_map_toPlane]
      simp
    rw [h3, abs_mul, abs_of_nonneg hm0] at h1
    have h4 : ε' * ‖toPlane ((m : ℤ), (0 : ℤ))‖ ≤ ε' * m := by gcongr
    rw [hD1]
    linarith
  have hrho2 : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
      ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ → (m : ℝ) * |ρ (toPlane (0, 1))| ≤ D2 := by
    intro x g hg B hB ρ hρ
    have h1 := hrho x g hg B hB ρ hρ ((0 : ℤ), (m : ℤ)) (hmN.trans hn2)
    have h3 : ρ (toPlane ((0 : ℤ), (m : ℤ))) = ρ (toPlane (0, 1)) * m := by
      rw [boxUniformAux_map_toPlane]
      simp
    rw [h3, abs_mul, abs_of_nonneg hm0] at h1
    have h4 : ε' * ‖toPlane ((0 : ℤ), (m : ℤ))‖ ≤ ε' * m := by gcongr
    rw [hD2]
    linarith
  -- the finite box
  set S : ℝ := ∑ u ∈ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m,
      (passageTime ω 0 u : ℝ) with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun u _ => NNReal.coe_nonneg _
  refine ⟨S + D1 + D2, by positivity, fun x g hg B hB ρ hρ w => ?_⟩
  have hnn : 0 ≤ ε' * ‖toPlane w‖ := by positivity
  by_cases hw : N₀ ≤ ‖toPlane w‖
  · have := boxUniformAux_large ω N₀ ε' h x g hg B hB ρ hρ w hw
    linarith
  · replace hw := not_le.mp hw
    have hw1 : |(w.1 : ℝ)| ≤ m := ((Shape.abs_fst_le_norm_toPlane w).trans hw.le).trans hmN
    have hw2 : |(w.2 : ℝ)| ≤ m := ((Shape.abs_snd_le_norm_toPlane w).trans hw.le).trans hmN
    have hw1' : |w.1| ≤ (m : ℤ) := by exact_mod_cast hw1
    have hw2' : |w.2| ≤ (m : ℤ) := by exact_mod_cast hw2
    have hmem : w ∈ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m := by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨abs_le.mp hw1', abs_le.mp hw2'⟩
    have hT : (passageTime ω 0 w : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun u : ℤ × ℤ => (passageTime ω 0 u : ℝ))
        (fun u _ => NNReal.coe_nonneg _) hmem
    have hBw := R418.isBusemann_abs_le hB 0 w
    have hρw : |ρ (toPlane w)| ≤ D1 + D2 := by
      have e1 := hrho1 x g hg B hB ρ hρ
      have e2 := hrho2 x g hg B hB ρ hρ
      rw [boxUniformAux_map_toPlane]
      calc |ρ (toPlane (1, 0)) * w.1 + ρ (toPlane (0, 1)) * w.2|
          ≤ |ρ (toPlane (1, 0)) * w.1| + |ρ (toPlane (0, 1)) * w.2| := abs_add_le _ _
        _ = |ρ (toPlane (1, 0))| * |(w.1 : ℝ)| + |ρ (toPlane (0, 1))| * |(w.2 : ℝ)| := by
          rw [abs_mul, abs_mul]
        _ ≤ |ρ (toPlane (1, 0))| * m + |ρ (toPlane (0, 1))| * m := by gcongr
        _ ≤ D1 + D2 := by linarith
    obtain ⟨a1, a2⟩ := abs_le.mp hBw
    obtain ⟨c1, c2⟩ := abs_le.mp hρw
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end AhlbergHoffman.A2.EndBoundary
