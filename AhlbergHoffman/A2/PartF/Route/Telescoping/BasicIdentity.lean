/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# The pathwise crossing identity

For a bigeodesic `q` through `x` and vertices `w⁺ ∈ G_α(y) ∩ q⁺`,
`w⁻ ∈ G_{-β}(y) ∩ q⁻` one has `B_α(y, x) + B_{-β}(y, x) = Δ(y; w⁻, w⁺) + d_{B_α}(x, w⁺) + d_{B_{-β}}(x, w⁻)`,
with `Δ ≥ 0` the triangle excess and both defects nonnegative. A Busemann function of a ray from `y` is tight at the
ray (`B(y, w) = T(y, w)`), additive and dominated by `T`; passage times add along the bigeodesic through `x`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

theorem busemann_swap {ω : Config} {g : ℕ → Vertex} {b : Vertex → Vertex → ℝ} (hb : IsBusemann ω g b)
    (x y : Vertex) : b y x = -b x y := by
  have h0 : b x x = 0 := by
    have := R418.isBusemann_add hb x x x
    linarith
  have := R418.isBusemann_add hb x y x
  linarith

/-- A Busemann function of a ray from `y`, at a vertex `w` of the ray: `b(y, x) = T(y, w) - b(x, w)`. -/
theorem busemann_apex_eq {ω : Config} {y : Vertex} {g : ℕ → Vertex} (hg : g ∈ rays ω y)
    {b : Vertex → Vertex → ℝ} (hb : IsBusemann ω g b) {w : Vertex} (hw : w ∈ range g) (x : Vertex) :
    b y x = (passageTime ω y w : ℝ) - b x w := by
  obtain ⟨n, rfl⟩ := hw
  have hcal := R418.isBusemann_calibration hb hg.2 (Nat.zero_le n)
  rw [hg.1] at hcal
  rw [R418.isBusemann_add hb y (g n) x, hcal, busemann_swap hb x (g n)]
  ring

theorem bDefect_nonneg {ω : Config} {g : ℕ → Vertex} {b : Vertex → Vertex → ℝ} (hb : IsBusemann ω g b)
    (x w : Vertex) : 0 ≤ bDefect ω b x w := by
  have := (abs_le.1 (R418.isBusemann_abs_le hb x w)).2
  unfold bDefect
  linarith

theorem triExcess_nonneg (ω : Config) (y wm wp : Vertex) : 0 ≤ triExcess ω y wm wp := by
  have h := R418.passageTime_tri ω wm y wp
  have h' := R418.passageTime_comm ω wm y
  unfold triExcess
  linarith

/-- Passage times add along a bigeodesic through `x = q 0`: `T(q(-m), q n) = T(q(-m), x) + T(x, q n)`. -/
theorem passageTime_bigeodesic_add {ω : Config} {q : ℤ → Vertex} (hq : IsBigeodesic ω q) (m n : ℕ) :
    (passageTime ω (q (-(m : ℤ))) (q (n : ℤ)) : ℝ) =
      passageTime ω (q (-(m : ℤ))) (q 0) + passageTime ω (q 0) (q (n : ℤ)) := by
  have hg : (fun k : ℕ => q (-(m : ℤ) + k)) ∈ rays ω (q (-(m : ℤ))) :=
    ⟨by simp, hq (-(m : ℤ))⟩
  have h := R418.passageTime_ray_add hg (i := 0) (j := m) (k := m + n) (Nat.zero_le m)
    (Nat.le_add_right m n)
  have e1 : -(m : ℤ) + ((0 : ℕ) : ℤ) = -(m : ℤ) := by simp
  have e2 : -(m : ℤ) + (m : ℤ) = 0 := by simp
  have e3 : -(m : ℤ) + ((m + n : ℕ) : ℤ) = n := by push_cast; ring
  simp only [e1, e2, e3] at h
  exact h

end TelescopingAux

theorem Route.F313 : Stmt.F313 := by
  intro P _ _ C hC α β hα hβ
  filter_upwards [(hC α hα).2, (hC (-β) hβ).2, (hC α hα).1.1.2.1, (hC (-β) hβ).1.1.2.1]
    with ω hBα hBβ hGα hGβ
  intro x y q hq0 hbi wp wm hwp hwpq hwm hwmq
  obtain ⟨n, rfl⟩ := hwpq
  obtain ⟨m, rfl⟩ := hwmq
  have hadd := TelescopingAux.passageTime_bigeodesic_add hbi m n
  rw [hq0] at hadd
  have hcomm := R418.passageTime_comm ω (q (-(m : ℤ))) x
  have e1 := TelescopingAux.busemann_apex_eq (hGα y) (hBα y) hwp x
  have e2 := TelescopingAux.busemann_apex_eq (hGβ y) (hBβ y) hwm x
  refine ⟨?_, TelescopingAux.triExcess_nonneg ω y _ _, TelescopingAux.bDefect_nonneg (hBα y) x _,
    TelescopingAux.bDefect_nonneg (hBβ y) x _⟩
  unfold crossingSum triExcess bDefect
  rw [e1, e2]
  linarith

end AhlbergHoffman.A2.PartF
