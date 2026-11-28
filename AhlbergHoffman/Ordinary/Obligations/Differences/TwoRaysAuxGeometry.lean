/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# The excess between two rays from one root (7.7): the two pathwise bounds

Source: Part I, Section 7.

For rays `g, h` from a common site `w` with Busemann functions `B_g, B_h` and `L_w(b, z) = T(b, w) +
T(w, z) - T(b, z)`:

* lower bound: for every `y`, `L_w(g_n, h_m) ≥ Δ_{g_n}(w, y) + Δ_{h_m}(w, y)` with
  `Δ_b(x, y) = T(x, b) - T(y, b)` (the triangle inequality through `y`);
* upper bound: for every `n, m`, `L_w(g_n, h_m) ≤ (B_g + B_h)(w, g_n)`, from
  `T(g_n, h_m) ≥ B_h(g_n, h_m) = T(w, h_m) - B_h(w, g_n)` and `T(g_n, w) = B_g(w, g_n)`.
-/

public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.TwoRaysAux

/-- The passage-time difference `T(x, b) - T(y, b)`. -/
@[expose] noncomputable def passDiff (ω : Config) (b x y : ℤ × ℤ) : ℝ :=
  (passageTime ω x b : ℝ) - passageTime ω y b

/-- Lower bound (triangle inequality through `y`): the excess dominates the sum of the two passage-time
differences at `y`. -/
theorem passDiff_add_le_passExcess (ω : Config) (w b z y : ℤ × ℤ) :
    passDiff ω b w y + passDiff ω z w y ≤ passExcess ω w b z := by
  have htri : (passageTime ω b z : ℝ) ≤ passageTime ω b y + passageTime ω y z := by
    exact_mod_cast Shape.passageTime_triangle ω b y z
  have e1 : (passageTime ω w b : ℝ) = passageTime ω b w := by rw [Shape.passageTime_symm ω w b]
  have e2 : (passageTime ω y b : ℝ) = passageTime ω b y := by rw [Shape.passageTime_symm ω y b]
  unfold passDiff passExcess
  linarith

/-- Upper bound: for rays `g, h` from `w` with Busemann functions `Bg, Bh`, the excess `L_w(g_n, h_m)` is at
most `(Bg + Bh)(w, g_n)`. -/
theorem passExcess_le_busemann_sum {ω : Config} {w : ℤ × ℤ} {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω w)
    (hh : h ∈ rays ω w) {Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ} (hBg : IsBusemann ω g Bg)
    (hBh : IsBusemann ω h Bh) (n m : ℕ) :
    passExcess ω w (g n) (h m) ≤ Bg w (g n) + Bh w (g n) := by
  -- calibration of both rays from the root
  have hcg : Bg w (g n) = passageTime ω w (g n) := by
    have := R418.isBusemann_calibration hBg hg.2 (Nat.zero_le n)
    rwa [hg.1] at this
  have hch : Bh w (h m) = passageTime ω w (h m) := by
    have := R418.isBusemann_calibration hBh hh.2 (Nat.zero_le m)
    rwa [hh.1] at this
  -- additivity and antisymmetry of the Busemann function of `h`
  have hww : Bh w w = 0 := by
    have := R418.isBusemann_add hBh w w w
    linarith
  have hanti : Bh (g n) w = - Bh w (g n) := by
    have := R418.isBusemann_add hBh w (g n) w
    linarith
  have hsplit : Bh (g n) (h m) = Bh (g n) w + Bh w (h m) := R418.isBusemann_add hBh _ _ _
  -- domination by the passage time
  have hdom : Bh (g n) (h m) ≤ (passageTime ω (g n) (h m) : ℝ) :=
    (le_abs_self _).trans (R418.isBusemann_abs_le hBh _ _)
  have e1 : (passageTime ω (g n) w : ℝ) = passageTime ω w (g n) := by
    rw [Shape.passageTime_symm ω (g n) w]
  unfold passExcess
  rw [e1]
  linarith

end AhlbergHoffman.Ordinary.TwoRaysAux
