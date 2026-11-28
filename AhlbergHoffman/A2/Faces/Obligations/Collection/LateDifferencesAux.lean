/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Helpers for the late differences

Cancellation at a merger: two geodesics passing through a common vertex `v` have the same
difference of passage times as the vertex itself, and the Busemann function of an end at a pair
of roots is the difference of passage times to a vertex shared by the two representatives.
-/

public section

namespace AhlbergHoffman.A2.Faces

/-- Two geodesics to the same endpoint, passing through a common vertex `v`, have the same
passage-time difference as the pair of their starting points seen from `v`. -/
theorem lateDifferences_sub_eq_of_getVert {ω : Config} {x y z v : ℤ × ℤ}
    (p : grid.Walk x z) (q : grid.Walk y z) (hp : IsGeodesic ω p) (hq : IsGeodesic ω q)
    {i j : ℕ} (hi : p.getVert i = v) (hj : q.getVert j = v) :
    (passageTime ω x z : ℝ) - passageTime ω y z =
      (passageTime ω x v : ℝ) - passageTime ω y v := by
  have h1 := PartA.passageTime_add_of_mem_support p hp (hi ▸ SimpleGraph.Walk.getVert_mem_support p i)
  have h2 := PartA.passageTime_add_of_mem_support q hq (hj ▸ SimpleGraph.Walk.getVert_mem_support q j)
  linarith only [h1, h2]

/-- If one path of a coalescing pair has a Busemann function, it is the Busemann function of the
other (a copy of `R418.IsBusemann.of_coalesce` for `A2.Coalesce`, avoiding its heavy import). -/
theorem lateDifferences_isBusemann_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (hc : Coalesce g h) : IsBusemann ω h B := by
  obtain ⟨a, c, hac⟩ := hc
  intro x y
  have h1 := (hB x y).comp (Filter.tendsto_add_atTop_nat a)
  rw [← Filter.tendsto_add_atTop_iff_nat c]
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]

/-- The Busemann function of an end at a pair of roots is the difference of passage times to a
vertex shared by the two representatives. -/
theorem lateDifferences_busemann_eq {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : IsRepresentedEnd ω H) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    {x y : ℤ × ℤ} {i j : ℕ} (hij : ∀ k : ℕ, H x (i + k) = H y (j + k)) :
    B x y = (passageTime ω x (H x i) : ℝ) - passageTime ω y (H x i) := by
  have hBx : IsBusemann ω (H x) B := lateDifferences_isBusemann_of_coalesce hB (hH.coalesce 0 x)
  refine tendsto_nhds_unique (hBx x y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop i] with k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hx := R418.passageTime_ray_add (hH.mem_rays x) (Nat.zero_le i) (Nat.le_add_right i n)
  have hy := R418.passageTime_ray_add (hH.mem_rays y) (Nat.zero_le j) (Nat.le_add_right j n)
  rw [(hH.mem_rays x).1] at hx
  rw [(hH.mem_rays y).1] at hy
  have hv : H y j = H x i := by simpa using (hij 0).symm
  have he : H y (j + n) = H x (i + n) := (hij n).symm
  rw [hv, he] at hy
  linarith only [hx, hy]

end AhlbergHoffman.A2.Faces
