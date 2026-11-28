/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux2
public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Helpers: the two arms of a bigeodesic and shifts of a line

Source: Part I, Section 11 (both negative tails have directions approaching
`S_{-f}`; the two lines coincide, contrary to their different fields).

Deterministic bookkeeping for the pathwise implication: the forward and reversed arms of a bigeodesic are rays and
injective when the line is; the contact arc of the negative of a form is the reflection of the contact arc of the form;
and two lines that differ by an index shift have the same forward Busemann function.
-/

@[expose] public section

open Filter Topology Set

namespace AhlbergHoffman.Ordinary.ArmFieldsPathwiseAux

/-! ### The arms of a bigeodesic -/

/-- The forward arm of a bigeodesic is a ray. -/
theorem isRay_forward {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) :
    IsRay ω (fun j : ℕ => p j) := by
  simpa using hp 0

/-- The reversed arm of a bigeodesic is a ray. -/
theorem isRay_backward {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) :
    IsRay ω (fun j : ℕ => p (-(j : ℤ))) := by
  simpa using R418.Sector.isBigeodesic_neg hp 0

/-- The forward arm of a bigeodesic is a ray from its base point. -/
theorem forward_mem_rays {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) :
    (fun j : ℕ => p j) ∈ rays ω (p 0) :=
  ⟨by simp, isRay_forward hp⟩

/-- The reversed arm of a bigeodesic is a ray from its base point. -/
theorem backward_mem_rays {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) :
    (fun j : ℕ => p (-(j : ℤ))) ∈ rays ω (p 0) :=
  ⟨by simp, isRay_backward hp⟩

/-- The forward arm of an injective line is injective. -/
theorem injective_forward {p : ℤ → ℤ × ℤ} (hp : Function.Injective p) :
    Function.Injective (fun j : ℕ => p j) := fun _ _ h => by
  exact_mod_cast hp h

/-- The reversed arm of an injective line is injective. -/
theorem injective_backward {p : ℤ → ℤ × ℤ} (hp : Function.Injective p) :
    Function.Injective (fun j : ℕ => p (-(j : ℤ))) := fun _ _ h => by
  have := hp h
  exact_mod_cast neg_injective this

/-- The reversal of an injective line is injective. -/
theorem injective_neg {p : ℤ → ℤ × ℤ} (hp : Function.Injective p) :
    Function.Injective (fun j : ℤ => p (-j)) := fun _ _ h => neg_injective (hp h)

/-! ### Slopes and contact arcs -/

/-- A ray has at most one asymptotic linear functional. -/
theorem linearTo_unique {ω : Config} {g : ℕ → ℤ × ℤ} {ρ ρ' : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (h' : BusemannLinearTo ω g ρ') : ρ = ρ' :=
  Bigeo.Part2.ForkCount.label_unique h h'

/-- Contact arcs are compact. -/
theorem isCompact_contactArc (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) : IsCompact (contactArc μ ρ) :=
  Convex.isCompact_contactArc (μ := μ.1) ρ

/-- The contact arc of a supporting form is nonempty. -/
theorem contactArc_nonempty {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (h : IsSupporting μ ρ) :
    (contactArc μ ρ).Nonempty :=
  Convex.IsSupporting.contactArc_nonempty (μ := μ.1) h


/-- The reflection of a point of the contact arc of `-ρ` lies in the contact arc of `ρ`. -/
theorem neg_mem_contactArc_of_mem_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : u ∈ contactArc μ (-ρ)) : -u ∈ contactArc μ ρ := by
  refine ⟨by simpa using hu.1, ?_⟩
  have h := hu.2
  rw [neg_apply] at h
  rw [map_neg_eq_map, map_neg, h]

/-- The reflection of a point of the contact arc of `ρ` lies in the contact arc of `-ρ`. -/
theorem neg_mem_contactArc_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : u ∈ contactArc μ ρ) : -u ∈ contactArc μ (-ρ) := by
  refine ⟨by simpa using hu.1, ?_⟩
  have h := hu.2
  rw [neg_apply, map_neg_eq_map, map_neg, h, neg_neg]

/-! ### Lines that differ by an index shift -/

/-- If `p (-i) = q (-(i - a + b))` for all `i`, then `q` is `p` shifted by `a - b`. -/
theorem shift_of_reversed {p q : ℤ → ℤ × ℤ} (a b : ℤ) (h : ∀ i : ℤ, p (-i) = q (-(i - a + b))) :
    ∀ j : ℤ, p j = q (j + (a - b)) := fun j => by
  have := h (-j)
  rw [neg_neg] at this
  rw [this]
  congr 1
  ring

/-- Two bi-infinite sequences that agree after an index shift. If `p j = q (j + s)` for `j : ℤ`, the forward arms
of `p` and `q` have the same Busemann function. -/
theorem busemann_eq_of_shift {ω : Config} {p q : ℤ → ℤ × ℤ} (s : ℤ) (h : ∀ j : ℤ, p j = q (j + s))
    {B C : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (fun j : ℕ => p j) B)
    (hC : IsBusemann ω (fun j : ℕ => q j) C) : B = C := by
  funext x y
  have hto : Tendsto (fun j : ℕ => ((j : ℤ) + s).toNat) atTop atTop :=
    tendsto_atTop_atTop.2 fun N => ⟨N + s.natAbs, fun j hj => by omega⟩
  have h1 := (hC x y).comp hto
  have h2 : Tendsto (fun j : ℕ => (passageTime ω x (q ((j : ℤ) + s)) : ℝ) - passageTime ω y (q ((j : ℤ) + s)))
      atTop (𝓝 (C x y)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop s.natAbs] with j hj
    have hnn : (((j : ℤ) + s).toNat : ℤ) = (j : ℤ) + s := Int.toNat_of_nonneg (by omega)
    simp only [Function.comp_apply, hnn]
  refine tendsto_nhds_unique (hB x y) ?_
  simpa only [h] using h2

end AhlbergHoffman.Ordinary.ArmFieldsPathwiseAux
