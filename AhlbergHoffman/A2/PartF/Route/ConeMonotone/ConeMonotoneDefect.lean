/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Route.ConeMonotone.ChartIiiAEast
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Defects along rays and first vertices (ingredients of the jump lower defect)

Deterministic ingredients of the jump lower defect.

* `bDefect_mono_along_ray`: along a geodesic ray `g` from `x` whose Busemann function
  `b₂` is calibrated, the defect `d_{b₁}(x, ·)` of a dominated cocycle `b₁` is nondecreasing: for `k ≤ m` the difference
  `d_{b₁}(x, g_m) - d_{b₁}(x, g_k) = T(g_k, g_m) - b₁(g_k, g_m) ≥ 0`.
* `exists_isFirstVertexAbove_of_cone`: a ray of a metric configuration inside `Q⁺(w, H)` has a first vertex above any height.
* `pair_defect_le`: for the common vertex `v` of `G_{q₁}(y)` and `G_{q₂}(x)` at height `≥ c` and the first vertices
  `z₁` of `G_{q₂}(x)` and `z₂` of `G_{q₁}(y)`, both defects at `z₁`, `z₂` are bounded by `b₂(x, y) - b₁(x, y)`.
* the approach filters contain the windows `r(ρ) < r(q) < r(ρ) + δ` and `r(ρ) - δ < r(q) < r(ρ)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeMonotoneAux

/-- **Defect monotonicity** (`lem:chart.iii.c#defect-monotone`): along a ray from `x` calibrated by `b₂`, the defect
`d_{b₁}(x, ·)` of a Busemann function `b₁` is nondecreasing. -/
theorem bDefect_mono_along_ray {ω : Config} {g g' : Ray} {x : Vertex} {b₂ b₁ : Vertex → Vertex → ℝ}
    (hg : g ∈ rays ω x) (hb₂ : IsBusemann ω g b₂) (hb₁ : IsBusemann ω g' b₁) {k m : ℕ} (hkm : k ≤ m) :
    bDefect ω b₁ x (g k) ≤ bDefect ω b₁ x (g m) := by
  have c1 := R418.isBusemann_calibration hb₂ hg.2 (Nat.zero_le k)
  have c2 := R418.isBusemann_calibration hb₂ hg.2 (Nat.zero_le m)
  have c3 := R418.isBusemann_calibration hb₂ hg.2 hkm
  rw [hg.1] at c1 c2
  have a2 := R418.isBusemann_add hb₂ x (g k) (g m)
  have a1 := R418.isBusemann_add hb₁ x (g k) (g m)
  have d := (abs_le.1 (R418.isBusemann_abs_le hb₁ (g k) (g m))).2
  unfold bDefect
  linarith

/-- The defect of a Busemann function is nonnegative. -/
theorem bDefect_nonneg_of_isBusemann {ω : Config} {g : Ray} {b : Vertex → Vertex → ℝ} (hb : IsBusemann ω g b)
    (x z : Vertex) : 0 ≤ bDefect ω b x z :=
  sub_nonneg.2 ((le_abs_self _).trans (R418.isBusemann_abs_le hb x z))

/-- A ray of a metric configuration inside the upper cone `Q⁺(w, H)` has a first vertex at any height above `w`. -/
theorem exists_isFirstVertexAbove_of_cone {ω : Config} (hω : IsMetricConfig ω) {w : Vertex} {g : Ray}
    (hg : g ∈ rays ω w) {H : ℝ} (hcone : ∀ k, g k ∈ Qplus w H) (c : ℝ) :
    ∃ z, IsFirstVertexAbove g w c z := by
  classical
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (eventually_depth_qplus (R418.isRay_injective_of_pos hω.1 hg.2) hcone c)
  have hex : ∃ k, c ≤ ((g k).2 : ℝ) - w.2 := ⟨N, hN N le_rfl⟩
  exact ⟨g (Nat.find hex), Nat.find hex, rfl, Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj)⟩

/-- The first vertex above a height has index at most that of any vertex above the height. -/
theorem exists_index_le_of_isFirstVertexAbove {g : Ray} {x z : Vertex} {c : ℝ}
    (hz : IsFirstVertexAbove g x c z) {m : ℕ} (hm : c ≤ ((g m).2 : ℝ) - x.2) : ∃ k ≤ m, g k = z := by
  obtain ⟨k, hk, -, hlt⟩ := hz
  refine ⟨k, ?_, hk⟩
  by_contra h
  exact absurd (hlt m (not_le.1 h)) (not_lt.2 hm)

/-- Both defects at the first vertices are bounded by the difference of the cocycles: `gx` is a ray from `x` calibrated by
`b₂`, `gy` a ray from `y` calibrated by `b₁`, `v` a common vertex at height `≥ c`, and `z₁`, `z₂` the first vertices at
height `≥ c` of `gx`, `gy`. -/
theorem pair_defect_le {ω : Config} {gx gy : Ray} {x y z₁ z₂ v : Vertex} {b₂ b₁ : Vertex → Vertex → ℝ} {c : ℝ}
    (hgx : gx ∈ rays ω x) (hgy : gy ∈ rays ω y) (hb₂ : IsBusemann ω gx b₂) (hb₁ : IsBusemann ω gy b₁)
    (hvy : v ∈ range gy) (hvx : v ∈ range gx) (hvc : c ≤ (v.2 : ℝ) - x.2) (hy : y.2 = x.2)
    (hid : b₂ x y - b₁ x y = bDefect ω b₁ x v + bDefect ω b₂ y v)
    (hz₁ : IsFirstVertexAbove gx x c z₁) (hz₂ : IsFirstVertexAbove gy y c z₂) :
    bDefect ω b₁ x z₁ ≤ b₂ x y - b₁ x y ∧ bDefect ω b₂ y z₂ ≤ b₂ x y - b₁ x y := by
  have hyr : (y.2 : ℝ) = x.2 := by rw [hy]
  have n1 := bDefect_nonneg_of_isBusemann hb₁ x v
  have n2 := bDefect_nonneg_of_isBusemann hb₂ y v
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := hvx
    obtain ⟨k, hkm, hk⟩ := exists_index_le_of_isFirstVertexAbove hz₁ (m := m) (by rw [hm]; exact hvc)
    have := bDefect_mono_along_ray hgx hb₂ hb₁ hkm
    rw [hk, hm] at this
    linarith
  · obtain ⟨m, hm⟩ := hvy
    obtain ⟨k, hkm, hk⟩ := exists_index_le_of_isFirstVertexAbove hz₂ (m := m) (by rw [hm, hyr]; exact hvc)
    have := bDefect_mono_along_ray hgy hb₁ hb₂ hkm
    rw [hk, hm] at this
    linarith

/-- The defect of a convergent family of cocycles converges. -/
theorem tendsto_bDefect {ι : Type*} {F : Filter ι} {ω : Config} {b : ι → Vertex → Vertex → ℝ}
    {b' : Vertex → Vertex → ℝ} {x z : Vertex} (h : Tendsto (fun i => b i x z) F (𝓝 (b' x z))) :
    Tendsto (fun i => bDefect ω (b i) x z) F (𝓝 (bDefect ω b' x z)) :=
  tendsto_const_nhds.sub h

/-- The right approach filter contains the window `r(ρ) < r(q) < r(ρ) + δ`. -/
theorem eventually_right_window {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (ρ : Slope) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in rightFilter μ Q J ρ, q ∈ Q ∩ J.arc μ ∧ Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + δ := by
  have hp : ∀ᶠ q in comap Chart.r (𝓝[>] (Chart.r ρ)), Chart.r q ∈ Ioo (Chart.r ρ) (Chart.r ρ + δ) :=
    preimage_mem_comap (Ioo_mem_nhdsGT (by linarith))
  filter_upwards [mem_inf_of_right (mem_principal_self (Q ∩ J.arc μ)), mem_inf_of_left hp] with q hq hqr
  exact ⟨hq, hqr.1, hqr.2⟩

/-- The left approach filter contains the window `r(ρ) - δ < r(q) < r(ρ)`. -/
theorem eventually_left_window {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (ρ : Slope) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in leftFilter μ Q J ρ, q ∈ Q ∩ J.arc μ ∧ Chart.r ρ - δ < Chart.r q ∧ Chart.r q < Chart.r ρ := by
  have hp : ∀ᶠ q in comap Chart.r (𝓝[<] (Chart.r ρ)), Chart.r q ∈ Ioo (Chart.r ρ - δ) (Chart.r ρ) :=
    preimage_mem_comap (Ioo_mem_nhdsLT (by linarith))
  filter_upwards [mem_inf_of_right (mem_principal_self (Q ∩ J.arc μ)), mem_inf_of_left hp] with q hq hqr
  exact ⟨hq, hqr.1, hqr.2⟩

end ConeMonotoneAux

end AhlbergHoffman.A2.PartF
