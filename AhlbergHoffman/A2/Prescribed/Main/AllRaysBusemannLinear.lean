/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.Uniform
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.Infra.Shape.Norm

/-!
# Proof of `AhlbergHoffman.A2.all_rays_busemann_linear`

The statement is the same as that of `AhlbergHoffman/A2/Extension/Surface/AllRaysBusemannLinear.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem 1.2 (ii), AH Theorem 2.5 under A2**. Under A2, almost surely:
every ray `g` from every root has a unique slope `ρ ∈ D` that is supporting, to which `B_g` is
asymptotically linear, and whose contact arc `S_ρ` contains `Dir(g)`; and for each test root `x`
and `ε > 0` there is `N` with `|B_g(x, x + z) − ρ(z)| ≤ ε |z|` for `|z| ≥ N`, for every ray `g`
from every root and every slope `ρ` to which `B_g` is asymptotically linear. -/
theorem all_rays_busemann_linear (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P,
      (∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃! ρ : Plane →L[ℝ] ℝ, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ) ∧
      ∀ x : ℤ × ℤ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y,
        ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B ∧ ∀ ρ : Plane →L[ℝ] ℝ,
          BusemannLinearTo ω g ρ → ∀ z : ℤ × ℤ, N ≤ ‖toPlane z‖ →
            |B x (x + z) - ρ (toPlane z)| ≤ ε * ‖toPlane z‖ :=
  by
  have hD := Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ
  have hadd : ∀ x z : ℤ × ℤ, toPlane (x + z) - toPlane x = toPlane z := by
    intro x z
    ext i
    fin_cases i <;> simp [toPlane]
  filter_upwards [Prescribed.ae_rays_busemannLinear_extreme P hP μ hμ,
    Prescribed.ae_rays_busemann_uniform P hP μ hμ] with ω hlin hunif
  refine ⟨fun y g hg => ?_, fun x ε hε => ?_⟩
  · obtain ⟨ρ, hρE, hρ, hsub⟩ := hlin y g hg
    refine ⟨ρ, ⟨hD ▸ hρE, Prescribed.isSupporting_of_mem_extremeSlopes μ ρ hρE, hρ, hsub⟩, ?_⟩
    rintro ρ' ⟨-, -, hρ', -⟩
    exact Prescribed.busemannLinearTo_unique ω g ρ' ρ hρ' hρ
  · obtain ⟨N₀, hN₀⟩ := (hunif 2 (ε / 2) (half_pos hε)).exists_forall_of_atTop
    let M : ℕ := (max |x.1| |x.2|).toNat
    refine ⟨max (N₀ : ℝ) (max (M : ℝ) 1), fun y g hg => ?_⟩
    obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
    refine ⟨B, hB, fun ρ hρ z hz => ?_⟩
    have hz1 : (1 : ℝ) ≤ ‖toPlane z‖ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hz)
    have hzM : (M : ℝ) ≤ ‖toPlane z‖ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hz)
    have hzN : (N₀ : ℝ) ≤ ‖toPlane z‖ := le_trans (le_max_left _ _) hz
    set N : ℕ := ⌈‖toPlane z‖⌉₊ with hNdef
    have hN : ‖toPlane z‖ ≤ N := Nat.le_ceil _
    have hNlt : (N : ℝ) < ‖toPlane z‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
    have hNN₀ : N₀ ≤ N := by exact_mod_cast hzN.trans hN
    have hMN : (M : ℝ) ≤ N := hzM.trans hN
    have hxM : max |x.1| |x.2| ≤ (M : ℤ) := Int.self_le_toNat _
    have hMNz : (M : ℤ) ≤ N := by exact_mod_cast hMN
    have hz1' : |(z.1 : ℝ)| ≤ N := (Shape.abs_fst_le_norm_toPlane z).trans hN
    have hz2' : |(z.2 : ℝ)| ≤ N := (Shape.abs_snd_le_norm_toPlane z).trans hN
    have hz1i : |z.1| ≤ (N : ℤ) := by exact_mod_cast hz1'
    have hz2i : |z.2| ≤ (N : ℤ) := by exact_mod_cast hz2'
    have hx : max |x.1| |x.2| ≤ ((2 * N : ℕ) : ℤ) := by push_cast; omega
    have hxz : max |(x + z).1| |(x + z).2| ≤ ((2 * N : ℕ) : ℤ) := by
      have h1 : |(x + z).1| ≤ |x.1| + |z.1| := by simpa using abs_add_le x.1 z.1
      have h2 : |(x + z).2| ≤ |x.2| + |z.2| := by simpa using abs_add_le x.2 z.2
      have := le_max_left |x.1| |x.2|
      have := le_max_right |x.1| |x.2|
      push_cast
      omega
    have key := hN₀ N hNN₀ y g hg B hB ρ hρ x (x + z) hx hxz
    rw [hadd] at key
    calc |B x (x + z) - ρ (toPlane z)| ≤ ε / 2 * N := key
      _ ≤ ε / 2 * (‖toPlane z‖ + 1) := by gcongr
      _ ≤ ε * ‖toPlane z‖ := by nlinarith

end AhlbergHoffman.A2.Prescribed.Main
