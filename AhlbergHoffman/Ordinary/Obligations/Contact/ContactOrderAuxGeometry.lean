/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Contacts of a form with positive second coefficient, and their order: geometry

Source: Part I, Section 8 (signed frame: contacts lie in the open upper
semicircle; contact parameters of `f_r` are below those of `f_s` for `r < s`).

For a norm `μ` invariant under the swap and the reflection of the first coordinate, differentiable off `0`:

* `norm_mirror`: `μ` is invariant under the reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the second coordinate;
* `apply_eq`: a linear form is determined by its values on the two axes;
* `eq_of_mem_contactArc`: two supporting forms with a common contact are equal (uniqueness of the support at a
  point of differentiability);
* `pos_snd_of_mem_contactArc`: a contact of a supporting form with positive second coefficient lies in the open
  upper half plane (domination for `u₂ < 0`, uniqueness of the support for `u₂ = 0`);
* `mul_lt_of_firstCoeff_lt`: for two such forms with `f e₁ < g e₁`, every contact `u` of `f` and `v` of `g` satisfy
  `u₀ v₁ < v₀ u₁`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Ordinary.ContactOrderAux

/-- The reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the second coordinate preserves a norm invariant under the swap and
the reflection of the first coordinate. -/
theorem norm_mirror (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x) (x : Plane) : μ.1 (!₂[x 0, -x 1]) = μ.1 x := by
  have h1 := hswap !₂[-x 1, x 0]
  have h2 := hrefl !₂[x 1, x 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [h1, h2, hswap]

/-- A linear form on the plane is determined by its values on the two axes. -/
theorem apply_eq (ℓ : Plane →L[ℝ] ℝ) (x : Plane) :
    ℓ x = x 0 * ℓ (!₂[1, 0]) + x 1 * ℓ (!₂[0, 1]) := by
  have hx : x = x 0 • (!₂[1, 0] : Plane) + x 1 • (!₂[0, 1] : Plane) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Two supporting forms with a common contact are equal, when the norm is differentiable off `0`. -/
theorem eq_of_mem_contactArc (μ : PlaneNorm) (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x)
    {f g : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f) (hg : IsSupporting μ g) {u : Plane}
    (hfu : u ∈ contactArc μ f) (hgu : u ∈ contactArc μ g) : f = g := by
  have hu : u ≠ 0 := by
    rintro rfl
    simpa using hfu.1
  have h1 := (Convex.isSupportAt_of_mem_contactArc (μ := μ.1) hf hfu).eq_fderiv μ.2 (hdiff u hu)
  have h2 := (Convex.isSupportAt_of_mem_contactArc (μ := μ.1) hg hgu).eq_fderiv μ.2 (hdiff u hu)
  exact h1.trans h2.symm

/-- A contact of a supporting form with positive second coefficient has positive second coordinate. -/
theorem pos_snd_of_mem_contactArc (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f)
    (hf2 : 0 < f (!₂[0, 1])) {u : Plane} (hu : u ∈ contactArc μ f) : 0 < u 1 := by
  have hle : ∀ q, f q ≤ μ.1 q := Convex.IsSupporting.le (μ := μ.1) μ.2 hf
  have hfu : f u = μ.1 u := hu.2.symm
  by_contra hneg
  push Not at hneg
  rcases hneg.lt_or_eq with hlt | h0
  · -- `u₁ < 0`: the reflected point violates the domination `f ≤ μ`
    have h := hle (!₂[u 0, -u 1])
    rw [apply_eq f, norm_mirror μ hswap hrefl, ← hfu, apply_eq f u] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    nlinarith
  · -- `u₁ = 0`: the form composed with the reflection is a second support at `u`
    set a := f (!₂[1, 0]) with ha
    set b := f (!₂[0, 1]) with hb
    let f' : Plane →L[ℝ] ℝ := a • EuclideanSpace.proj (0 : Fin 2) - b • EuclideanSpace.proj (1 : Fin 2)
    have hf'apply : ∀ q : Plane, f' q = a * q 0 - b * q 1 := fun q => by
      simp [f']
    have hf'le : ∀ q, f' q ≤ μ.1 q := fun q => by
      have h := hle (!₂[q 0, -q 1])
      rw [norm_mirror μ hswap hrefl, apply_eq f] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      rw [hf'apply]
      linarith
    have hf'u : f' u = μ.1 u := by
      rw [hf'apply, h0, ← hfu, apply_eq f u, h0]
      ring
    have hu0 : u ≠ 0 := by
      rintro rfl
      simpa using hu.1
    have hs : Convex.IsSupportAt μ.1 f u := Convex.isSupportAt_of_mem_contactArc (μ := μ.1) hf hu
    have hs' : Convex.IsSupportAt μ.1 f' u := (Convex.isSupportAt_iff μ.2).2 ⟨hf'le, hf'u⟩
    have heq : f = f' := (hs.eq_fderiv μ.2 (hdiff u hu0)).trans (hs'.eq_fderiv μ.2 (hdiff u hu0)).symm
    have h := congrArg (fun ℓ : Plane →L[ℝ] ℝ => ℓ (!₂[0, 1])) heq
    simp only [hf'apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← hb] at h
    linarith

/-- For two supporting forms with positive second coefficients and `f e₁ < g e₁`, every contact `u` of `f` and
`v` of `g` satisfy `u₀ v₁ < v₀ u₁`. -/
theorem mul_lt_of_firstCoeff_lt (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hdiff : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {f g : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f)
    (hg : IsSupporting μ g) (hf2 : 0 < f (!₂[0, 1])) (hg2 : 0 < g (!₂[0, 1]))
    (hfg : f (!₂[1, 0]) < g (!₂[1, 0])) {u v : Plane} (hu : u ∈ contactArc μ f) (hv : v ∈ contactArc μ g) :
    u 0 * v 1 < v 0 * u 1 := by
  have hu1 := pos_snd_of_mem_contactArc μ hswap hrefl hdiff hf hf2 hu
  have hv1 := pos_snd_of_mem_contactArc μ hswap hrefl hdiff hg hg2 hv
  have hfle : ∀ q, f q ≤ μ.1 q := Convex.IsSupporting.le (μ := μ.1) μ.2 hf
  have hgle : ∀ q, g q ≤ μ.1 q := Convex.IsSupporting.le (μ := μ.1) μ.2 hg
  have hfu : f u = μ.1 u := hu.2.symm
  have hgv : g v = μ.1 v := hv.2.symm
  -- `(g - f)(u) ≤ 0 ≤ (g - f)(v)`
  have hA : g u ≤ f u := hfu ▸ hgle u
  have hB : f v ≤ g v := hgv ▸ hfle v
  rw [apply_eq g u, apply_eq f u] at hA
  rw [apply_eq g v, apply_eq f v] at hB
  by_contra hcon
  push Not at hcon
  set δ₀ := g (!₂[1, 0]) - f (!₂[1, 0]) with hδ₀
  set δ₁ := g (!₂[0, 1]) - f (!₂[0, 1]) with hδ₁
  have hδ : 0 < δ₀ := by rw [hδ₀]; linarith
  have hA' : u 0 * δ₀ + u 1 * δ₁ ≤ 0 := by rw [hδ₀, hδ₁]; linarith
  have hB' : 0 ≤ v 0 * δ₀ + v 1 * δ₁ := by rw [hδ₀, hδ₁]; linarith
  -- `v₁ ((g - f)(u)) ≥ 0`, so `(g - f)(u) = 0`
  have hC : 0 ≤ v 1 * (u 0 * δ₀ + u 1 * δ₁) := by
    have h1 : v 0 * u 1 * δ₀ ≤ u 0 * v 1 * δ₀ := mul_le_mul_of_nonneg_right hcon hδ.le
    have h2 : 0 ≤ u 1 * (v 0 * δ₀ + v 1 * δ₁) := mul_nonneg hu1.le hB'
    nlinarith
  have hE : u 0 * δ₀ + u 1 * δ₁ = 0 := by
    have := nonneg_of_mul_nonneg_right hC hv1
    linarith
  have hgu : g u = μ.1 u := by
    rw [apply_eq g u, ← hfu, apply_eq f u]
    linarith
  have hgu' : u ∈ contactArc μ g := ⟨hu.1, hgu.symm⟩
  have heq := eq_of_mem_contactArc μ hdiff hf hg hu hgu'
  rw [heq] at hfg
  exact lt_irrefl _ hfg

end AhlbergHoffman.Ordinary.ContactOrderAux
