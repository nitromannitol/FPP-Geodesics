/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.PositiveArea
public import AhlbergHoffman.A2.Faces.Obligations.Cone.ClosedConeExists
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.PartA.ContactAuxGeometry
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Deterministic part of the count of ends in a group

Deterministic ingredients of `ae_not_three_in_group` (Part II, Section 5.1; Part IV, Sections 4 and 5.2): on a metric configuration carrying a collection of represented
ends with Busemann functions and the root linearity data, three pairwise non-coalescing members of
one corner group, or of one slope class, one of whose ends is supplied by a bigeodesic, force a
unit face of positive face supremum for the group, by the cone version of the positive area
statement.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Coalescence is symmetric. -/
theorem atMostTwoAux_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨i, j, hij⟩ := hc
  exact ⟨j, i, fun k => (hij k).symm⟩

/-- Coalescence is transitive. -/
theorem atMostTwoAux_coalesce_trans {f g h : ℕ → ℤ × ℤ} (h₁ : Coalesce f g) (h₂ : Coalesce g h) :
    Coalesce f h := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, b + d, fun k => ?_⟩
  have e1 := hab (c + k)
  have e2 := hcd (b + k)
  have e3 : a + (c + k) = a + c + k := by ring
  have e4 : b + (d + k) = b + d + k := by ring
  have e5 : c + (b + k) = b + (c + k) := by ring
  have e6 : d + (b + k) = b + (d + k) := by ring
  calc f (a + c + k) = f (a + (c + k)) := by rw [e3]
    _ = g (b + (c + k)) := e1
    _ = g (c + (b + k)) := by rw [e5]
    _ = h (d + (b + k)) := e2
    _ = h (b + d + k) := by rw [e6, e4]

/-- If the arms `a, b` do not coalesce and `a` and `b` coalesce with `x, y` respectively, then `x` and `y` do not
coalesce. -/
theorem atMostTwoAux_not_coalesce_of_arms {a b x y : ℕ → ℤ × ℤ} (hab : ¬ Coalesce a b)
    (hxa : Coalesce x a) (hyb : Coalesce y b) : ¬ Coalesce x y := fun hxy =>
  hab (atMostTwoAux_coalesce_trans (atMostTwoAux_coalesce_symm hxa)
    (atMostTwoAux_coalesce_trans hxy hyb))

/-- A direction of a path is a unit vector. -/
theorem atMostTwoAux_norm_eq_one_of_mem_dir {g : ℕ → ℤ × ℤ} {u : Plane} (hu : u ∈ dir g) :
    ‖u‖ = 1 :=
  hu.1

/-- **Three ends of one corner group are impossible** (deterministic part). For a metric configuration,
a collection of represented ends with Busemann functions and root linearity data, and a unit vector `u`: if the
face suprema of the members whose set of accumulation directions is `{u}` vanish on every unit face, then no three
pairwise non-coalescing such members exist when a bigeodesic arm coalesces with one of them. -/
theorem atMostTwoAux_false_of_corner (μ : PlaneNorm) (ω : Config) (hmetric : IsMetricConfig ω)
    {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hends : ∀ i, IsRepresentedEnd ω (H i ω) ∧ IsBusemann ω (H i ω 0) (B i ω))
    (hlinear : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃ ρ ∈ extremeSlopes μ,
      BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    (u : Plane) (hu : ‖u‖ = 1)
    (hzero : ∀ c : ℤ × ℤ, faceSup ω (fun i : {i : ℕ // dir (H i ω 0) = {u}} => H i.1 ω)
      (fun i => B i.1 ω) (unitFace c) = 0)
    (j₁ j₂ j₃ : ℕ) (h₁ : dir (H j₁ ω 0) = {u}) (h₂ : dir (H j₂ ω 0) = {u})
    (h₃ : dir (H j₃ ω 0) = {u})
    (h12 : ¬ Coalesce (H j₁ ω 0) (H j₂ ω 0)) (h13 : ¬ Coalesce (H j₁ ω 0) (H j₃ ω 0))
    (h23 : ¬ Coalesce (H j₂ ω 0) (H j₃ ω 0))
    (q : ℤ → ℤ × ℤ) (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hsup : Coalesce (H j₁ ω 0) (fun k : ℕ => q (σ * k))) : False := by
  classical
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hμu : 0 < μ.1 u := AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0
  choose ρ hρ using fun i : ℕ => hlinear 0 (H i ω 0) ((hends i).1.mem_rays 0)
  have hKc : IsCompact (supportSet μ ((μ.1 u)⁻¹ • u)) := PartA.isCompact_supportSet μ _
  have hval : ∀ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), r u = μ.1 u := by
    intro r hr
    have h1 : (μ.1 u)⁻¹ * r u = 1 := by
      have := hr.2
      rwa [map_smul, smul_eq_mul] at this
    exact ((inv_mul_eq_one₀ hμu.ne').1 h1).symm
  have hpos : ∀ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), ∀ v ∈ ({u} : Set Plane), 0 < r v := by
    intro r hr v hv
    rw [mem_singleton_iff.1 hv, hval r hr]
    exact hμu
  obtain ⟨C, hCc, hCv, hCk, hDC, hCpos⟩ := Faces.exists_closedCone_pos_of_compact
    (supportSet μ ((μ.1 u)⁻¹ • u)) hKc {u} isCompact_singleton
    (fun v hv => by rw [mem_singleton_iff.1 hv]; exact hu) hpos
  have hmemK : ∀ i, dir (H i ω 0) = {u} → ρ i ∈ supportSet μ ((μ.1 u)⁻¹ • u) := by
    intro i hi
    refine ⟨Prescribed.isSupporting_of_mem_extremeSlopes μ _ (hρ i).1, ?_⟩
    have hu' : u ∈ contactArc μ (ρ i) := (hρ i).2.2 (by rw [hi]; rfl)
    rw [map_smul, smul_eq_mul, ← hu'.2, inv_mul_cancel₀ hμu.ne']
  obtain ⟨c, hc⟩ := exists_faceSup_pos_of_arms_in_cone ω hmetric (fun i => H i ω) (fun i => B i ω)
    (fun i => dir (H i ω 0) = {u}) (fun i => (hends i).1) (fun i => (hends i).2) j₁ j₂ j₃ h₁ h₂ h₃
    h12 h13 h23 q hinj hbi σ hσ hsup C hCc hCv hCk ρ (fun i _ => (hρ i).2.1)
    (fun i hi x hx hx0 => hCpos _ (hmemK i hi) x hx hx0)
    (fun i hi => by
      rw [hi]
      exact singleton_subset_iff.2 (hDC rfl))
  exact hc.ne' (hzero c)

/-- **Three ends of one slope class are impossible** (deterministic part). For a metric configuration, a collection
of represented ends with Busemann functions and root linearity data: if the face suprema of the sub-collection
of members linear to a common form with the member `j₁` vanish on every unit face, then no three pairwise
non-coalescing members of this class exist when a bigeodesic arm coalesces with `j₁`, all three members being
Busemann-linear to one form `r`. -/
theorem atMostTwoAux_false_of_linear (μ : PlaneNorm) (ω : Config) (hmetric : IsMetricConfig ω)
    {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} {B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hends : ∀ i, IsRepresentedEnd ω (H i ω) ∧ IsBusemann ω (H i ω 0) (B i ω))
    (hlinear : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃ ρ ∈ extremeSlopes μ,
      BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    (j₁ j₂ j₃ : ℕ) (r : Plane →L[ℝ] ℝ) (hr₁ : BusemannLinearTo ω (H j₁ ω 0) r)
    (hr₂ : BusemannLinearTo ω (H j₂ ω 0) r) (hr₃ : BusemannLinearTo ω (H j₃ ω 0) r)
    (hzero : ∀ c : ℤ × ℤ, faceSup ω (fun j : {j : ℕ // ∃ r' : Plane →L[ℝ] ℝ,
      BusemannLinearTo ω (H j₁ ω 0) r' ∧ BusemannLinearTo ω (H j ω 0) r'} => H j.1 ω)
      (fun j => B j.1 ω) (unitFace c) = 0)
    (h12 : ¬ Coalesce (H j₁ ω 0) (H j₂ ω 0)) (h13 : ¬ Coalesce (H j₁ ω 0) (H j₃ ω 0))
    (h23 : ¬ Coalesce (H j₂ ω 0) (H j₃ ω 0))
    (q : ℤ → ℤ × ℤ) (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hsup : Coalesce (H j₁ ω 0) (fun k : ℕ => q (σ * k))) : False := by
  classical
  choose ρ hρ using fun i : ℕ => hlinear 0 (H i ω 0) ((hends i).1.mem_rays 0)
  have huniq : ∀ i, BusemannLinearTo ω (H i ω 0) r → ρ i = r := fun i hi =>
    Prescribed.busemannLinearTo_unique ω _ _ _ (hρ i).2.1 hi
  have hrext : r ∈ extremeSlopes μ := by
    rw [← huniq j₁ hr₁]
    exact (hρ j₁).1
  have hArcC : IsCompact (contactArc μ r) := AhlbergHoffman.Convex.isCompact_contactArc (μ := μ.1) r
  have hpos : ∀ r' ∈ ({r} : Set (Plane →L[ℝ] ℝ)), ∀ v ∈ contactArc μ r, 0 < r' v := by
    intro r' hr' v hv
    rw [mem_singleton_iff.1 hr', ← hv.2]
    refine AhlbergHoffman.Convex.pos_of_ne_zero μ.2 ?_
    rintro rfl
    exact absurd hv.1 (by simp)
  obtain ⟨C, hCc, hCv, hCk, hDC, hCpos⟩ := Faces.exists_closedCone_pos_of_compact
    {r} isCompact_singleton (contactArc μ r) hArcC (fun v hv => hv.1) hpos
  have hG : ∀ i, (∃ r' : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H j₁ ω 0) r' ∧
      BusemannLinearTo ω (H i ω 0) r') → BusemannLinearTo ω (H i ω 0) r := by
    rintro i ⟨r', h1, h2⟩
    have : r' = r := Prescribed.busemannLinearTo_unique ω _ _ _ h1 hr₁
    rwa [this] at h2
  obtain ⟨c, hc⟩ := exists_faceSup_pos_of_arms_in_cone ω hmetric (fun i => H i ω) (fun i => B i ω)
    (fun i => ∃ r' : Plane →L[ℝ] ℝ, BusemannLinearTo ω (H j₁ ω 0) r' ∧
      BusemannLinearTo ω (H i ω 0) r')
    (fun i => (hends i).1) (fun i => (hends i).2) j₁ j₂ j₃ ⟨r, hr₁, hr₁⟩ ⟨r, hr₁, hr₂⟩
    ⟨r, hr₁, hr₃⟩ h12 h13 h23 q hinj hbi σ hσ hsup C hCc hCv hCk (fun _ => r)
    (fun i hi => hG i hi) (fun i _ x hx hx0 => hCpos r rfl x hx hx0)
    (fun i hi => by
      have h1 := (hρ i).2.2
      rw [huniq i (hG i hi)] at h1
      exact h1.trans hDC)
  exact hc.ne' (hzero c)

end AhlbergHoffman.A2.EndBoundary
