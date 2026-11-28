/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Wedge
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Obligations.Area.NoTriple
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Corner endpoint families: deterministic helpers for `exclusion_corner`

Pathwise statements used in the corner case of `thm:exclusion` (Part III, Section 4.3):
coalescence is symmetric and transitive, coalescing rays have the same linear asymptote, three pairwise
non-coalescing ends are excluded once one of them has finite ancestor sets and the face supremum
vanishes, a representative of an end at the origin is determined by the end, and the two inclusions
between a two-element list of rays and a prefix-limit set.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Coalescence is symmetric. -/
theorem cornerAux_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

/-- Coalescence is transitive. -/
theorem cornerAux_coalesce_trans {g h k : ℕ → ℤ × ℤ} (h₁ : Coalesce g h) (h₂ : Coalesce h k) :
    Coalesce g k := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, d + b, fun n => ?_⟩
  have e1 := hab (c + n)
  have e2 := hcd (b + n)
  have e3 : b + (c + n) = c + (b + n) := by omega
  rw [e3] at e1
  rw [show a + c + n = a + (c + n) by omega, e1, e2, show d + b + n = d + (b + n) by omega]

/-- Coalescing rays whose Busemann functions are linear to `ρ` and `ρ'` have equal asymptotes. -/
theorem cornerAux_slope_eq_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ} {ρ ρ' : Plane →L[ℝ] ℝ}
    (hc : Coalesce g h) (hg : BusemannLinearTo ω g ρ) (hh : BusemannLinearTo ω h ρ') : ρ = ρ' := by
  obtain ⟨B, hB, hBρ⟩ := hg
  exact busemannLinearTo_unique ω h ρ ρ' ⟨B, R418.IsBusemann.of_coalesce hB hc, hBρ⟩ hh

/-- Rays with different linear asymptotes do not coalesce. -/
theorem cornerAux_not_coalesce_of_slope_ne {ω : Config} {g h : ℕ → ℤ × ℤ} {ρ ρ' : Plane →L[ℝ] ℝ}
    (hne : ρ ≠ ρ') (hg : BusemannLinearTo ω g ρ) (hh : BusemannLinearTo ω h ρ') :
    ¬ Coalesce g h :=
  fun hc => hne (cornerAux_slope_eq_of_coalesce hc hg hh)

/-- On the shape event, if the face supremum of a collection vanishes, `H a` and `H b` are
non-coalescing ends and `H a` has finite ancestor sets, then every member of the collection
coalesces with `H a` or with `H b`. -/
theorem cornerAux_coalesce_or_of_zeroArea {μ : PlaneNorm} {ω : Config} (hω : IsShapeConfig μ ω)
    {ι : Type*} (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (hzero : ∀ c : ℤ × ℤ, faceSup ω H B (unitFace c) = 0) (a b c : ι)
    (hab : ¬ Coalesce (H a 0) (H b 0)) (hfin : ∀ y : ℤ × ℤ, (ancestors (H a) y).Finite) :
    Coalesce (H c 0) (H a 0) ∨ Coalesce (H c 0) (H b 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hcb⟩ := hcon
  exact (Faces.false_of_faceSup_eq_zero_of_three_ends μ ω hω H B hH hB hzero b c a
    (fun h => hcb (cornerAux_coalesce_symm h)) hca
    (fun h => hab (cornerAux_coalesce_symm h))).1 hfin

/-- On the metric event, a represented end whose representative at the origin coalesces with the
ray `G 0` of a coalescing family `G` of rays coincides with `G` at every root. -/
theorem cornerAux_eq_of_coalesce_zero {ω : Config} (hω : IsMetricConfig ω)
    {H G : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsRepresentedEnd ω H) (hGr : ∀ x, G x ∈ rays ω x)
    (hGc : ∀ x y, Coalesce (G x) (G y)) (h0 : Coalesce (H 0) (G 0)) (x : ℤ × ℤ) :
    H x = G x := by
  refine eq_of_coalesce_of_mem_rays hω (hH.mem_rays x) (hGr x) ?_
  exact cornerAux_coalesce_trans (hH.coalesce x 0) (cornerAux_coalesce_trans h0 (hGc 0 x))

/-- A path which agrees to every depth with one of two paths is one of them. -/
theorem cornerAux_eq_or_of_prefix {α : Type*} {a b g : ℕ → α}
    (h : ∀ m : ℕ, (∀ l ≤ m, a l = g l) ∨ ∀ l ≤ m, b l = g l) : g = a ∨ g = b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  obtain ⟨m₁, hm₁⟩ := Function.ne_iff.mp ha
  obtain ⟨m₂, hm₂⟩ := Function.ne_iff.mp hb
  rcases h (max m₁ m₂) with h1 | h2
  · exact hm₁ (h1 m₁ (le_max_left _ _)).symm
  · exact hm₂ (h2 m₂ (le_max_right _ _)).symm

/-- Prefixes of geodesics to a sequence of terminals tending to `U` put the limit path in the
prefix-limit set `D_x(U)`. -/
theorem cornerAux_mem_prefixLimitSet {ω : Config} {x : ℤ × ℤ} {U : Set Plane} {ζ : ℕ → ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hζ : Tendsto ζ atTop (terminalFilter U))
    (h : ∀ m : ℕ, ∀ᶠ n in atTop, ∃ p : grid.Walk x (ζ n), IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = g l) :
    g ∈ prefixLimitSet ω x U :=
  fun m => hζ.frequently (h m).frequently

end AhlbergHoffman.A2.Prescribed
