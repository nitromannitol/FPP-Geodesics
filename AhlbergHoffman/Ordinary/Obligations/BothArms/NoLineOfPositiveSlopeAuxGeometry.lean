/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Shape.Unique

/-!
# No line of positive slope: geometry of supporting forms

Source: Part I, Sections 12 and 13.

For a norm `μ` that is differentiable away from the origin and invariant under the coordinate swap and the reflection
of the first coordinate, a supporting form with positive second coefficient is determined by its first coefficient
(`eq_of_isSupporting_of_apply_eq`), so each derivative `Dμ(x)` with first coefficient in the open interval of an arc
and positive second coefficient is a value of the arc's parametrization (`fderiv_mem_image`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Ordinary.NoLineOfPositiveSlopeAux

/-- A linear form on the plane is determined by its two coordinates. -/
theorem apply_eq (g : Plane →L[ℝ] ℝ) (x : Plane) :
    g x = x 0 * g !₂[1, 0] + x 1 * g !₂[0, 1] := by
  have hx : x = x 0 • (!₂[1, 0] : Plane) + x 1 • (!₂[0, 1] : Plane) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Two linear forms with the same two coordinates are equal. -/
theorem ext_of_apply_eq {g g' : Plane →L[ℝ] ℝ} (h1 : g !₂[1, 0] = g' !₂[1, 0])
    (h2 : g !₂[0, 1] = g' !₂[0, 1]) : g = g' := by
  ext1 x
  rw [apply_eq g x, apply_eq g' x, h1, h2]

/-- The reflection of the second coordinate preserves a norm with the coordinate symmetries. -/
theorem norm_reflect_snd (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x) (x : Plane) :
    μ.1 (!₂[x 0, -x 1]) = μ.1 x := by
  have h1 := hswap (!₂[x 0, -x 1])
  have h2 := hrefl (!₂[x 1, x 0])
  have h3 := hswap x
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h1 h2 h3
  rw [← h1, ← h3, ← h2]

/-- The reflection `g̃ x = g (x₀, -x₁)` of a linear form in the second coordinate. -/
noncomputable def reflectForm (g : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  (g !₂[1, 0]) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ) - (g !₂[0, 1]) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)

theorem reflectForm_apply (g : Plane →L[ℝ] ℝ) (x : Plane) :
    reflectForm g x = g !₂[x 0, -x 1] := by
  rw [apply_eq g !₂[x 0, -x 1]]
  simp [reflectForm]
  ring

/-- Contacts of a supporting form with positive second coefficient lie in the open upper half-plane. -/
theorem pos_snd_of_mem_contactArc (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {g : Plane →L[ℝ] ℝ} (hg : IsSupporting μ g)
    (hg2 : 0 < g !₂[0, 1]) {u : Plane} (hu : u ∈ contactArc μ g) : 0 < u 1 := by
  by_contra hneg
  rw [not_lt] at hneg
  have hu0 : u ≠ 0 := by
    rintro rfl
    simpa using hu.1
  have hle : ∀ q : Plane, g q ≤ μ.1 q := fun q => Convex.IsSupporting.le μ.2 hg q
  have hsuppg : Convex.IsSupportAt μ.1 g u := Convex.isSupportAt_of_mem_contactArc hg hu
  have hsym := norm_reflect_snd μ hswap hrefl u
  have hu' := hle !₂[u 0, -u 1]
  rw [hsym] at hu'
  have hgu : g u = μ.1 u := hu.2.symm
  have hexp := apply_eq g u
  have hexp' := apply_eq g !₂[u 0, -u 1]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hexp'
  have hge : g u ≤ g !₂[u 0, -u 1] := by
    rw [hexp, hexp']
    nlinarith
  have heq : reflectForm g u = μ.1 u := by
    rw [reflectForm_apply]
    exact le_antisymm (by rw [← hsym]; exact hle _) (hgu ▸ hge)
  have hsupp' : Convex.IsSupportAt μ.1 (reflectForm g) u := by
    refine (Convex.isSupportAt_iff μ.2).2 ⟨fun q => ?_, heq⟩
    rw [reflectForm_apply, ← norm_reflect_snd μ hswap hrefl q]
    exact hle _
  have e1 := hsuppg.eq_fderiv μ.2 (hd u hu0)
  have e2 := hsupp'.eq_fderiv μ.2 (hd u hu0)
  have hfg : reflectForm g = g := e2.trans e1.symm
  have h0 := congrArg (fun ρ : Plane →L[ℝ] ℝ => ρ !₂[0, 1]) hfg
  simp only [reflectForm_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0
  have h1 : g !₂[0, -1] = -g !₂[0, 1] := by
    rw [show (!₂[0, -1] : Plane) = -(!₂[0, 1] : Plane) by ext i; fin_cases i <;> simp, map_neg]
  rw [h1] at h0
  linarith

/-- Among supporting forms with positive second coefficient and a given first coefficient, the second
coefficient is at most that of the form `g` (when `g` has positive second coefficient). -/
theorem snd_le_of_isSupporting (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {g g' : Plane →L[ℝ] ℝ} (hg : IsSupporting μ g)
    (hg' : IsSupporting μ g') (h1 : g !₂[1, 0] = g' !₂[1, 0]) (hg2 : 0 < g !₂[0, 1]) :
    g' !₂[0, 1] ≤ g !₂[0, 1] := by
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty hg
  have hpos := pos_snd_of_mem_contactArc μ hswap hrefl hd hg hg2 hu
  have hle : g' u ≤ g u := by
    rw [← hu.2]
    exact Convex.IsSupporting.le μ.2 hg' u
  rw [apply_eq g u, apply_eq g' u, ← h1] at hle
  nlinarith

/-- A differentiable norm has exactly one supporting form with a given first coefficient and a positive
second coefficient. -/
theorem eq_of_isSupporting_of_apply_eq (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {g g' : Plane →L[ℝ] ℝ} (hg : IsSupporting μ g)
    (hg' : IsSupporting μ g') (h1 : g !₂[1, 0] = g' !₂[1, 0]) (hg2 : 0 < g !₂[0, 1])
    (hg2' : 0 < g' !₂[0, 1]) : g = g' :=
  ext_of_apply_eq h1 (le_antisymm (snd_le_of_isSupporting μ hswap hrefl hd hg' hg h1.symm hg2')
    (snd_le_of_isSupporting μ hswap hrefl hd hg hg' h1 hg2))

/-- The derivative of the norm at a nonzero point whose first coefficient lies in the interval of an arc and whose
second coefficient is positive is a value of the arc's parametrization. -/
theorem fderiv_mem_image (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 (!₂[x 1, x 0]) = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 (!₂[-x 0, x 1]) = μ.1 x)
    (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ μ.1 x) {lo hi : ℝ} {φ : ℝ → Plane →L[ℝ] ℝ}
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ φ s !₂[1, 0] = s ∧ 0 < φ s !₂[0, 1])
    {x : Plane} (hx : x ≠ 0) (h1 : lo < fderiv ℝ (⇑μ.1) x !₂[1, 0])
    (h2 : fderiv ℝ (⇑μ.1) x !₂[1, 0] < hi) (h3 : 0 < fderiv ℝ (⇑μ.1) x !₂[0, 1]) :
    fderiv ℝ (⇑μ.1) x ∈ φ '' Icc lo hi := by
  have hsupp : IsSupporting μ (fderiv ℝ (⇑μ.1) x) :=
    (Convex.isSupportAt_fderiv μ.2 hx (hd x hx)).isSupporting μ.2 hx
  obtain ⟨hs1, hs2, hs3⟩ := hφs (fderiv ℝ (⇑μ.1) x !₂[1, 0]) ⟨h1.le, h2.le⟩
  exact ⟨_, ⟨h1.le, h2.le⟩, (eq_of_isSupporting_of_apply_eq μ hswap hrefl hd hs1 hsupp hs2 hs3 h3).symm.symm⟩

end AhlbergHoffman.Ordinary.NoLineOfPositiveSlopeAux
