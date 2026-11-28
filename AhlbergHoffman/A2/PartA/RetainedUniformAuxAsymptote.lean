/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Canonical asymptotes at a fixed test root

The root of the ray and the test root of its Busemann function are independent.
Finite intersections of the resulting lattice estimates admit a common radius.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- Translating the test root preserves the asymptotic slope of a Busemann function. -/
theorem asympLinearTo_busemann_at_root {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} {r : Plane →L[ℝ] ℝ}
    (hB : IsBusemann ω g B) (hlin : R418.AsympLinearTo (B 0) r) (x : ℤ × ℤ) :
    R418.AsympLinearTo (fun z => B x (x + z)) r := by
  apply R418.asympLinearTo_of_bound
  intro ε hε
  obtain ⟨K, _, hK⟩ := R418.exists_bound_of_tendsto hlin hε
  refine ⟨ε * ‖toPlane x‖ + K + |B 0 x - r (toPlane x)|, fun z => ?_⟩
  have herr : |B x (x + z) - r (toPlane z)| ≤
      |B 0 (x + z) - r (toPlane (x + z))| + |B 0 x - r (toPlane x)| := by
    have he : B x (x + z) - r (toPlane z) =
        (B 0 (x + z) - r (toPlane (x + z))) - (B 0 x - r (toPlane x)) := by
      rw [R418.isBusemann_add hB 0 x (x + z), R418.toPlane_add, map_add]
      ring
    rw [he]
    exact abs_sub _ _
  have hn : ‖toPlane (x + z)‖ ≤ ‖toPlane x‖ + ‖toPlane z‖ := by
    rw [R418.toPlane_add]
    exact norm_add_le _ _
  have hm := mul_le_mul_of_nonneg_left hn hε.le
  have hk := hK (x + z)
  linarith only [herr, hm, hk]

/-- A sublinear lattice error is uniformly small outside a finite set. -/
theorem eventually_abs_le_mul_norm_of_tendsto {f : ℤ × ℤ → ℝ}
    (hf : Tendsto (fun z => |f z| / ‖toPlane z‖) cofinite (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℤ × ℤ in cofinite, |f z| ≤ ε * ‖toPlane z‖ := by
  filter_upwards [hf.eventually (gt_mem_nhds hε),
    R418.tendsto_norm_toPlane_cofinite.eventually (eventually_gt_atTop 0)] with z hz hn
  exact ((div_lt_iff₀ hn).mp hz).le

/-- The shape error and finitely many Busemann errors have a common radius.
The Busemann functions may belong to rays based at arbitrary roots. -/
theorem exists_radius_shape_and_finite_asymptotes {ω : Config} {μ : PlaneNorm}
    (hshape : ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (S : Finset (Plane →L[ℝ] ℝ))
    (B : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : ∀ s ∈ S, ∃ g, IsBusemann ω g (B s))
    (hlin : ∀ s ∈ S, R418.AsympLinearTo (B s 0) s)
    (x : ℤ × ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, ∀ z : ℤ × ℤ, N ≤ ‖toPlane z‖ →
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ ε * ‖toPlane z‖ ∧
      ∀ s ∈ S, |B s x (x + z) - s (toPlane z)| ≤ ε * ‖toPlane z‖ := by
  have hs : ∀ᶠ z : ℤ × ℤ in cofinite,
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| ≤ ε * ‖toPlane z‖ :=
    eventually_abs_le_mul_norm_of_tendsto (hshape x) hε
  have hb : ∀ᶠ z : ℤ × ℤ in cofinite,
      ∀ s ∈ S, |B s x (x + z) - s (toPlane z)| ≤ ε * ‖toPlane z‖ := by
    apply (S.eventually_all).mpr
    intro s hs
    obtain ⟨g, hg⟩ := hB s hs
    exact eventually_abs_le_mul_norm_of_tendsto
      (asympLinearTo_busemann_at_root hg (hlin s hs) x) hε
  exact exists_radius_of_eventually_cofinite (hs.and hb)

end AhlbergHoffman.A2.PartA
