/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic
import all AhlbergHoffman.Infra.Convex.Chart

/-!
# Exterior points of a narrow double cone (for the `squeeze` lemma)

Fix a frame `F` with coordinates `(s, t) = F.R v`, a slope `m` and a half-width `δ`. The contact
arcs of a squeezing pair lie in the forward cone `{s > 0, |t - m s| < δ s}`. A lattice point `v`
is **exterior on the side `σ = ±1` with margin `κ`** (`Squeeze.Ext`) if
`σ (t - m s) ≥ δ |s| + κ (|s| + |t|)`. Exterior points of one side form an additive cone
(`Squeeze.Ext.add`), contain the vertical half-line `{(0, σ j) : j ≥ 0}` (`Squeeze.ext_vertical`),
are outside every slope cone inside `[m - δ, m + δ]` (`Squeeze.Ext.notMem_slopeCone`), and their
directions avoid the open cone `Squeeze.coneU` that contains the contact arcs
(`Squeeze.unitDir_notMem_coneU`, `Squeeze.mem_coneU`). These replace a finite net of rational
directions and the connectedness of the exterior of a cone and a disk.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Squeeze

/-- The `ℓ¹` size of a lattice point in the coordinates of a frame. -/
def fnorm (F : Frame) (v : ℤ × ℤ) : ℝ := |((F.R v).1 : ℝ)| + |((F.R v).2 : ℝ)|

theorem fnorm_nonneg (F : Frame) (v : ℤ × ℤ) : 0 ≤ fnorm F v := by unfold fnorm; positivity

theorem norm_le_fnorm (F : Frame) (v : ℤ × ℤ) : ‖toPlane v‖ ≤ fnorm F v := by
  have he := Convex.frame_expand F.orth (toPlane v)
  rw [← F.fst_eq, ← F.snd_eq] at he
  calc ‖toPlane v‖ = ‖((F.R v).1 : ℝ) • F.e₁ + ((F.R v).2 : ℝ) • F.e₂‖ := by rw [← he]
    _ ≤ ‖((F.R v).1 : ℝ) • F.e₁‖ + ‖((F.R v).2 : ℝ) • F.e₂‖ := norm_add_le _ _
    _ = fnorm F v := by rw [norm_smul, norm_smul, F.norm_e₁, F.norm_e₂]; simp [fnorm]

theorem fnorm_le (F : Frame) (v : ℤ × ℤ) : fnorm F v ≤ 2 * ‖toPlane v‖ := by
  have h1 : |((F.R v).1 : ℝ)| ≤ ‖toPlane v‖ := by
    rw [F.fst_eq]
    exact (abs_real_inner_le_norm _ _).trans (by rw [F.norm_e₁, one_mul])
  have h2 : |((F.R v).2 : ℝ)| ≤ ‖toPlane v‖ := by
    rw [F.snd_eq]
    exact (abs_real_inner_le_norm _ _).trans (by rw [F.norm_e₂, one_mul])
  unfold fnorm; linarith

theorem fnorm_add_le (F : Frame) (v w : ℤ × ℤ) : fnorm F (v + w) ≤ fnorm F v + fnorm F w := by
  unfold fnorm
  rw [map_add, Prod.fst_add, Prod.snd_add]
  push_cast
  have := abs_add_le ((F.R v).1 : ℝ) (F.R w).1
  have := abs_add_le ((F.R v).2 : ℝ) (F.R w).2
  linarith

theorem fnorm_neg (F : Frame) (v : ℤ × ℤ) : fnorm F (-v) = fnorm F v := by
  simp [fnorm, map_neg]

/-- **Exterior points** on the side `σ` of the double cone `|t - m s| ≤ δ |s|`, with margin `κ`. -/
def Ext (F : Frame) (m δ κ σ : ℝ) (v : ℤ × ℤ) : Prop :=
  δ * |((F.R v).1 : ℝ)| + κ * fnorm F v ≤ σ * (((F.R v).2 : ℝ) - m * (F.R v).1)

variable {F : Frame} {m δ κ σ : ℝ}

theorem Ext.add (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) {v w : ℤ × ℤ} (hv : Ext F m δ κ σ v)
    (hw : Ext F m δ κ σ w) : Ext F m δ κ σ (v + w) := by
  unfold Ext at *
  have h1 := fnorm_add_le F v w
  have e1 : ((F.R (v + w)).1 : ℝ) = (F.R v).1 + (F.R w).1 := by
    rw [map_add, Prod.fst_add]; push_cast; ring
  have e2 : ((F.R (v + w)).2 : ℝ) = (F.R v).2 + (F.R w).2 := by
    rw [map_add, Prod.snd_add]; push_cast; ring
  have h2 : |((F.R (v + w)).1 : ℝ)| ≤ |((F.R v).1 : ℝ)| + |((F.R w).1 : ℝ)| := by
    rw [e1]; exact abs_add_le _ _
  have k1 := mul_le_mul_of_nonneg_left h2 hδ
  have k2 := mul_le_mul_of_nonneg_left h1 hκ
  have : σ * (((F.R (v + w)).2 : ℝ) - m * (F.R (v + w)).1) =
      σ * (((F.R v).2 : ℝ) - m * (F.R v).1) + σ * (((F.R w).2 : ℝ) - m * (F.R w).1) := by
    rw [e1, e2]; ring
  linarith

theorem Ext.neg {v : ℤ × ℤ} (hv : Ext F m δ κ σ v) : Ext F m δ κ (-σ) (-v) := by
  unfold Ext at *
  rw [fnorm_neg, map_neg, Prod.fst_neg, Prod.snd_neg]
  push_cast
  rw [abs_neg]
  linarith

theorem ext_vertical (hκ : κ ≤ 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (j : ℕ) :
    Ext F m δ κ σ (F.R.symm (0, σ * j)) := by
  unfold Ext fnorm
  simp only [AddEquiv.apply_symm_apply]
  push_cast
  rcases hσ with rfl | rfl <;> simp <;> nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- A linear expression in frame coordinates is bounded by the `ℓ¹` size. -/
theorem lin_le_fnorm (hσ : |σ| = 1) (v : ℤ × ℤ) :
    σ * (((F.R v).2 : ℝ) - m * (F.R v).1) ≤ (1 + |m|) * fnorm F v := by
  calc σ * (((F.R v).2 : ℝ) - m * (F.R v).1) ≤ |σ * (((F.R v).2 : ℝ) - m * (F.R v).1)| :=
        le_abs_self _
    _ = |((F.R v).2 : ℝ) - m * (F.R v).1| := by rw [abs_mul, hσ, one_mul]
    _ ≤ |((F.R v).2 : ℝ)| + |m| * |((F.R v).1 : ℝ)| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (1 + |m|) * fnorm F v := by
        unfold fnorm
        have := abs_nonneg ((F.R v).1 : ℝ)
        have := abs_nonneg ((F.R v).2 : ℝ)
        have := abs_nonneg m
        nlinarith

/-- Exterior points are outside the slope cone `[m - δ, m + δ]`. -/
theorem Ext.notMem_slopeCone (hκ : 0 < κ) {v : ℤ × ℤ} (hv0 : 0 < fnorm F v)
    (hσ : |σ| = 1) (hv : Ext F m δ κ σ v) :
    F.R v ∉ Planar.slopeCone (m - δ) (m + δ) := by
  rintro ⟨h0, h1, h2⟩
  unfold Ext at hv
  have h0' : (0 : ℝ) < (F.R v).1 := by exact_mod_cast h0
  have habs : |((F.R v).2 : ℝ) - m * (F.R v).1| ≤ δ * |((F.R v).1 : ℝ)| := by
    rw [abs_of_pos h0', abs_le]; constructor <;> nlinarith
  have : σ * (((F.R v).2 : ℝ) - m * (F.R v).1) ≤ |((F.R v).2 : ℝ) - m * (F.R v).1| := by
    calc _ ≤ |σ * (((F.R v).2 : ℝ) - m * (F.R v).1)| := le_abs_self _
      _ = _ := by rw [abs_mul, hσ, one_mul]
  have : 0 < κ * fnorm F v := mul_pos hκ hv0
  linarith

/-- The open cone of directions within slope distance `δ` of `m`, with slack `κ`. -/
def coneU (F : Frame) (m δ κ : ℝ) : Set Plane :=
  {u | |inner ℝ F.e₂ u - m * inner ℝ F.e₁ u| <
    δ * |inner ℝ F.e₁ u| + κ * (|inner ℝ F.e₁ u| + |inner ℝ F.e₂ u|)}

theorem isOpen_coneU : IsOpen (coneU F m δ κ) := by
  have c1 : Continuous fun u : Plane => inner ℝ F.e₁ u := continuous_const.inner continuous_id
  have c2 : Continuous fun u : Plane => inner ℝ F.e₂ u := continuous_const.inner continuous_id
  exact isOpen_lt (c2.sub (continuous_const.mul c1)).abs
    ((continuous_const.mul c1.abs).add (continuous_const.mul (c1.abs.add c2.abs)))

theorem mem_coneU (hκ : 0 ≤ κ) {u : Plane} (hu₁ : 0 < inner ℝ F.e₁ u)
    (hu : |F.slope u - m| < δ) : u ∈ coneU F m δ κ := by
  unfold coneU
  rw [mem_ofPred_eq, abs_of_pos hu₁]
  have hs : F.slope u = inner ℝ F.e₂ u / inner ℝ F.e₁ u := by rw [Frame.slope, Convex.chartSlope]
  rw [hs, div_sub' hu₁.ne', abs_div, abs_of_pos hu₁, div_lt_iff₀ hu₁] at hu
  have : 0 ≤ κ * (inner ℝ F.e₁ u + |inner ℝ F.e₂ u|) := by positivity
  have e : |inner ℝ F.e₂ u - inner ℝ F.e₁ u * m| = |inner ℝ F.e₂ u - m * inner ℝ F.e₁ u| := by
    rw [mul_comm]
  linarith

theorem unitDir_notMem_coneU (hσ : |σ| = 1) {w : ℤ × ℤ} (hw : Ext F m δ κ σ w) :
    unitDir w ∉ coneU F m δ κ := by
  intro h
  unfold coneU at h
  rw [mem_ofPred_eq, unitDir, inner_smul_right, inner_smul_right, F.inner_e₁_toPlane,
    F.inner_e₂_toPlane] at h
  set c := ‖toPlane w‖⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 (norm_nonneg _)
  rw [show c * ((F.R w).2 : ℝ) - m * (c * (F.R w).1) = c * (((F.R w).2 : ℝ) - m * (F.R w).1) by
    ring, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc] at h
  unfold Ext fnorm at hw
  have : σ * (((F.R w).2 : ℝ) - m * (F.R w).1) ≤ |((F.R w).2 : ℝ) - m * (F.R w).1| := by
    calc _ ≤ |σ * (((F.R w).2 : ℝ) - m * (F.R w).1)| := le_abs_self _
      _ = _ := by rw [abs_mul, hσ, one_mul]
  have key : c * (δ * |((F.R w).1 : ℝ)| + κ * (|((F.R w).1 : ℝ)| + |((F.R w).2 : ℝ)|)) ≤
      c * |((F.R w).2 : ℝ) - m * (F.R w).1| := mul_le_mul_of_nonneg_left (by linarith) hc
  nlinarith

end AhlbergHoffman.R418.Squeeze
