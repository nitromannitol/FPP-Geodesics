/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxGeometry
public import Mathlib.Analysis.Convex.Exposed

/-!
# Helpers for the endpoints of a corner

A compact convex set `A` on which a continuous linear functional `f` is injective has at most two
extreme points, the minimiser and the maximiser of `f` on `A` (and exactly these two if `A` has more
than one point). This is applied to `I_p = supportSet μ p` with `f = (· q)` for a vector `q`
independent of `p`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.Prescribed

/-- A nontrivial compact convex set on which a continuous linear functional is injective has exactly
two extreme points. -/
theorem cornerEndpoints_extremePoints_of_injOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A : Set E} (hc : IsCompact A) (hA : Convex ℝ A) (hnt : A.Nontrivial)
    (f : StrongDual ℝ E) (hinj : Set.InjOn f A) :
    ∃ r₁ r₂ : E, r₁ ≠ r₂ ∧ A.extremePoints ℝ = {r₁, r₂} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  obtain ⟨r₁, h₁, hmin⟩ := hc.exists_isMinOn ⟨x, hx⟩ f.continuous.continuousOn
  obtain ⟨r₂, h₂, hmax⟩ := hc.exists_isMaxOn ⟨x, hx⟩ f.continuous.continuousOn
  have hmin' : ∀ z ∈ A, f r₁ ≤ f z := fun z hz => hmin hz
  have hmax' : ∀ z ∈ A, f z ≤ f r₂ := fun z hz => hmax hz
  have hlt : f r₁ < f r₂ := by
    by_contra hge
    push Not at hge
    have hx' : f x = f y := by
      have := hmin' x hx
      have := hmax' x hx
      have := hmin' y hy
      have := hmax' y hy
      linarith
    exact hxy (hinj hx hy hx')
  have hne : r₁ ≠ r₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  refine ⟨r₁, r₂, hne, Set.Subset.antisymm (fun e he => ?_) ?_⟩
  · have heA : e ∈ A := he.1
    have hd : 0 < f r₂ - f r₁ := sub_pos.2 hlt
    set α : ℝ := (f r₂ - f e) / (f r₂ - f r₁) with hαdef
    set β : ℝ := (f e - f r₁) / (f r₂ - f r₁) with hβdef
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.2 (hmax' e heA)) hd.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.2 (hmin' e heA)) hd.le
    have hαβ : α + β = 1 := by
      rw [hαdef, hβdef, ← add_div, show f r₂ - f e + (f e - f r₁) = f r₂ - f r₁ by ring]
      exact div_self hd.ne'
    have heA' : α • r₁ + β • r₂ ∈ A := hA h₁ h₂ hα hβ hαβ
    have hfe : f (α • r₁ + β • r₂) = f e := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [hαdef, hβdef]
      field_simp
      ring
    have hee : e = α • r₁ + β • r₂ := hinj heA heA' hfe.symm
    rcases hα.eq_or_lt with hα0 | hα0
    · right
      have hβ1 : β = 1 := by linarith
      rw [hee, ← hα0, hβ1]
      simp
    rcases hβ.eq_or_lt with hβ0 | hβ0
    · left
      have hα1 : α = 1 := by linarith
      rw [hee, ← hβ0, hα1]
      simp
    · left
      have hseg : e ∈ openSegment ℝ r₁ r₂ := ⟨α, β, hα0, hβ0, hαβ, hee.symm⟩
      exact ((mem_extremePoints_iff_left.1 he).2 r₁ h₁ r₂ h₂ hseg).symm
  · rintro e (rfl | rfl)
    · refine exposedPoints_subset_extremePoints (𝕜 := ℝ) ?_
      refine ⟨h₁, -f, fun z hz => ⟨by simpa using hmin' z hz, fun hle => ?_⟩⟩
      have : f z ≤ f e := by simpa using hle
      exact hinj hz h₁ (le_antisymm this (hmin' z hz))
    · refine exposedPoints_subset_extremePoints (𝕜 := ℝ) ?_
      refine ⟨h₂, f, fun z hz => ⟨hmax' z hz, fun hle => ?_⟩⟩
      exact hinj hz h₂ (le_antisymm (hmax' z hz) hle)

/-- On a boundary point `p`, `I_p` consists of the functionals with `r p = 1` bounded by `1` on the
unit ball. -/
theorem cornerEndpoints_mem_supportSet_iff {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1)
    {r : Plane →L[ℝ] ℝ} :
    r ∈ supportSet μ p ↔ r p = 1 ∧ ∀ q, μ.1 q ≤ 1 → r q ≤ 1 :=
  ⟨fun h => ⟨h.2, h.1.choose_spec.2.2⟩, fun h => ⟨⟨p, hp, h.1, h.2⟩, h.1⟩⟩

/-- `I_p` is convex. -/
theorem cornerEndpoints_convex_supportSet {μ : PlaneNorm} {p : Plane} (hp : μ.1 p = 1) :
    Convex ℝ (supportSet μ p) := by
  intro s hs t ht α β hα hβ hαβ
  rw [cornerEndpoints_mem_supportSet_iff hp] at hs ht ⊢
  refine ⟨by simp [hs.1, ht.1, hαβ], fun q hq => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hs.2 q hq) hα
  have h2 := mul_le_mul_of_nonneg_left (ht.2 q hq) hβ
  linarith

/-- For `p ≠ 0` there is a vector `q` such that a linear functional on the plane is determined by its
values at `p` and `q`. -/
theorem cornerEndpoints_exists_pair {p : Plane} (hp : p ≠ 0) :
    ∃ q : Plane, ∀ r s : Plane →L[ℝ] ℝ, r p = s p → r q = s q → r = s := by
  have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    have h := AhlbergHoffman.Convex.norm_sq_eq p
    have : 0 < ‖p‖ := norm_pos_iff.mpr hp
    nlinarith
  refine ⟨!₂[-(p 1), p 0], fun r s hrp hrq => ?_⟩
  have hq0 : (!₂[-(p 1), p 0] : Plane) 0 = -(p 1) := by simp
  have hq1 : (!₂[-(p 1), p 0] : Plane) 1 = p 0 := by simp
  have hexp (x : Plane) : (r - s) x = x 0 * (r - s) AhlbergHoffman.Convex.e0 +
      x 1 * (r - s) AhlbergHoffman.Convex.e1 := by
    conv_lhs => rw [AhlbergHoffman.Convex.decomp x]
    simp only [map_add, map_smul, smul_eq_mul]
  have hdp : (r - s) p = 0 := by simp [hrp]
  have hdq : (r - s) !₂[-(p 1), p 0] = 0 := by simp [hrq]
  rw [hexp] at hdp hdq
  rw [hq0, hq1] at hdq
  set a := (r - s) AhlbergHoffman.Convex.e0
  set b := (r - s) AhlbergHoffman.Convex.e1
  have ha : a = 0 := by
    have : (p 0 ^ 2 + p 1 ^ 2) * a = 0 := by linear_combination (p 0) * hdp - (p 1) * hdq
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  have hb : b = 0 := by
    have : (p 0 ^ 2 + p 1 ^ 2) * b = 0 := by linear_combination (p 1) * hdp + (p 0) * hdq
    exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  ext x
  have := hexp x
  rw [ha, hb] at this
  have h2 : r x - s x = 0 := by simpa using this
  linarith

end AhlbergHoffman.A2.Prescribed
