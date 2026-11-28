/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Simultaneous realization: elementary geometry and filters

Source: Part I, Section 7 (simultaneous realization in 2.6).

* `exists_mem_contactArc`, `eq_fderiv_of_mem_contactArc`: a supporting form touches the unit sphere, and at a point of
  differentiability it is the derivative;
* `exists_seq_toContact`: terminals tending to a single direction;
* `passExcess_getVert_eq_zero`: the excess of passage through a site of a geodesic walk vanishes;
* `tendsto_norm_toPlane`, `one_le_norm_toPlane`, `tendsto_unitDir_sub`: lattice points escaping to infinity and the
  normalized directions of their translates;
* `exists_mem_dir`: an escaping path has an accumulation direction.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.RealizationAux

/-- The contact arc of a supporting form is nonempty. -/
theorem exists_mem_contactArc {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) :
    ∃ u, u ∈ contactArc μ ρ :=
  Convex.IsSupporting.contactArc_nonempty hρ

/-- At a nonzero point of differentiability of `μ`, a supporting form touching the unit sphere there is `Dμ`. -/
theorem eq_fderiv_of_mem_contactArc (μ : PlaneNorm) {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) {u : Plane}
    (hu : u ∈ contactArc μ ρ) (hd : DifferentiableAt ℝ μ.1 u) : ρ = fderiv ℝ (⇑μ.1) u :=
  (Convex.isSupportAt_of_mem_contactArc hρ hu).eq_fderiv μ.2 hd

/-- Terminals tending to a single unit direction `u` (the filter `toContact {u}`) exist as a sequence. -/
theorem exists_seq_toContact {u : Plane} (hu : ‖u‖ = 1) :
    ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (toContact {u}) := by
  have hne : (toContact {u}).NeBot := toContact_neBot (Set.mem_singleton u) hu
  have hcof : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated := by
    rw [← (Encodable.encode_injective (α := ℤ × ℤ)).comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  have hcg : (toContact {u}).IsCountablyGenerated := by
    unfold toContact
    rw [nhdsSet_singleton]
    infer_instance
  exact exists_seq_tendsto _

/-- The excess of passage through a site of a geodesic walk vanishes. -/
theorem passExcess_getVert_eq_zero {ω : Config} {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : IsGeodesic ω p) (k : ℕ) :
    passExcess ω (p.getVert k) u v = 0 := by
  have h1 := R418.Trap.isGeodesic_take hp k
  have h2 := R418.Trap.isGeodesic_drop hp k
  have h3 := R418.Trap.walkCost_take_add_drop ω p k
  rw [IsGeodesic] at h1 h2 hp
  rw [h1, h2, hp] at h3
  unfold passExcess
  rw [Shape.passageTime_symm ω u (p.getVert k)]
  have h4 : (passageTime ω (p.getVert k) u : ℝ) + passageTime ω (p.getVert k) v = passageTime ω u v := by
    rw [Shape.passageTime_symm ω (p.getVert k) u]
    exact_mod_cast h3
  linarith

/-- Escaping lattice points have unbounded norm. -/
theorem tendsto_norm_toPlane {ι : Type*} {l : Filter ι} {y : ι → ℤ × ℤ} (hy : Tendsto y l cofinite) :
    Tendsto (fun n => ‖toPlane (y n)‖) l atTop :=
  Shape.tendsto_norm_toPlane_cofinite.comp hy

/-- A nonzero lattice point has Euclidean norm at least one. -/
theorem one_le_norm_toPlane {z : ℤ × ℤ} (hz : z ≠ 0) : 1 ≤ ‖toPlane z‖ := by
  have hsq : ‖toPlane z‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    rw [Convex.norm_sq_eq, Shape.toPlane_apply_zero, Shape.toPlane_apply_one]
  have h : (1 : ℝ) ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    by_cases h1 : z.1 = 0
    · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
      have : (1 : ℤ) ≤ z.2 ^ 2 := by
        have := sq_pos_of_ne_zero h2
        omega
      have : (1 : ℝ) ≤ (z.2 : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (z.1 : ℝ)]
    · have : (1 : ℤ) ≤ z.1 ^ 2 := by
        have := sq_pos_of_ne_zero h1
        omega
      have : (1 : ℝ) ≤ (z.1 : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (z.2 : ℝ)]
  nlinarith [norm_nonneg (toPlane z)]

/-- Lattice points as plane points commute with subtraction. -/
theorem toPlane_sub (x y : ℤ × ℤ) : toPlane (x - y) = toPlane x - toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Translating an escaping sequence by a fixed lattice point keeps it escaping. -/
theorem tendsto_cofinite_sub {ι : Type*} {l : Filter ι} {y : ι → ℤ × ℤ} (hy : Tendsto y l cofinite)
    (x : ℤ × ℤ) : Tendsto (fun n => y n - x) l cofinite :=
  (sub_left_injective (b := x)).tendsto_cofinite.comp hy

/-- The normalized directions of an escaping sequence and of its translate by a fixed site are asymptotic. -/
theorem tendsto_unitDir_sub {ι : Type*} {l : Filter ι} {y : ι → ℤ × ℤ} (hy : Tendsto y l cofinite)
    (x : ℤ × ℤ) : Tendsto (fun n => unitDir (y n - x) - unitDir (y n)) l (𝓝 0) := by
  have hn := tendsto_norm_toPlane hy
  have hb : Tendsto (fun n => 2 * ‖toPlane x‖ / ‖toPlane (y n)‖) l (𝓝 0) := by
    simpa [mul_div_assoc] using (hn.const_div_atTop (2 * ‖toPlane x‖))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hn.eventually_gt_atTop 0] with n hn0
  have hne : toPlane (y n) ≠ 0 := norm_pos_iff.1 hn0
  have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (y n - x)) hne
  rw [toPlane_sub, sub_sub_cancel_left, norm_neg] at h
  simp only [unitDir, toPlane_sub]
  exact h

/-- An escaping path has an accumulation direction. -/
theorem exists_mem_dir {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) : ∃ v, v ∈ dir g := by
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hk)
    rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt (f := atTop)
    (u := fun k => unitDir (g k)) (tendsto_principal.2 hev)
  exact ⟨u, mem_sphere_zero_iff_norm.1 hu, hc⟩

end AhlbergHoffman.Ordinary.RealizationAux
