/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts
public import AhlbergHoffman.Bigeo.Part1.CalRayAeAux

/-!
# Busemann monotonicity in the chart order

A step of the proof of `exceptional_countable_cover`: Busemann functions of rays with smaller label
are smaller at separated confined pairs.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Bigeo.Part1

/-- Rays of a positive-weight configuration are self-avoiding. -/
theorem ray_injective_of_pos {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℕ → ℤ × ℤ}
    (hr : IsRay ω g) : Function.Injective g := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hpath := Glue.isPath_raySegment hpos hr hr.1 0 j
  have hnd := hpath.support_nodup
  rw [Glue.support_raySegment] at hnd
  simp only [Nat.zero_add] at hnd
  exact hne ((List.nodup_map_iff_inj_on List.nodup_range).1 hnd i
    (List.mem_range.2 (by omega)) j (List.mem_range.2 (by omega)) hij)

/-- **Busemann monotonicity in the chart order** (a step of the proof of `exceptional_countable_cover`). -/
theorem ae_busemann_le_of_r_lt (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ) (Hx Hy : ℝ), J.x1 x < J.x1 y → Confined J ω x Hx → Confined J ω y Hy →
      Hx + Hy + |((J.x2 x : ℤ) : ℝ) - J.x2 y| < J.s * (J.x1 y - J.x1 x) →
      ∀ (u v : ℤ × ℤ), ∀ p ∈ rays ω u, ∀ p' ∈ rays ω v, ∀ ρ ∈ J.arc, ∀ σ ∈ J.arc,
        BusemannLinearTo ω p ρ → BusemannLinearTo ω p' σ → J.r ρ < J.r σ →
        ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω p B → IsBusemann ω p' B' → B x y ≤ B' x y := by
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP, ae_exists_calibrated_ray P hP μ hμ,
    separated_crossing P hP μ hμ D₀ J] with ω h1 hcal hsep
  intro x y Hx Hy hxy hCx hCy hsepar u v p hp p' hp' ρ hρ σ hσ hlp hlp' hr B B' hB hB'
  obtain ⟨q, hq, hqcal, hqlab⟩ := hcal u p hp ρ hlp B hB y
  obtain ⟨q', hq', hq'cal, hq'lab⟩ := hcal v p' hp' σ hlp' B' hB' x
  have hcq := hCy.1 q hq ⟨ray_injective_of_pos h1.1 hq.2, hq.2, ρ, hρ, hqlab⟩
  have hcq' := hCx.1 q' hq' ⟨ray_injective_of_pos h1.1 hq'.2, hq'.2, σ, hσ, hq'lab⟩
  obtain ⟨i, j, hij⟩ := hsep.1 x y Hx Hy hxy q' hq' q hq σ hσ ρ hρ hq'lab hqlab hr hcq' hcq hsepar
  have e1 := R418.isBusemann_add hB x y (q j)
  have e2 := R418.isBusemann_add hB' x y (q j)
  have c1 := hqcal j
  have c2 := hq'cal i
  rw [hij] at c2
  have l1 := (abs_le.1 (R418.isBusemann_abs_le hB x (q j))).2
  have l2 := (abs_le.1 (R418.isBusemann_abs_le hB' y (q j))).2
  linarith
end AhlbergHoffman.Bigeo.Part1
