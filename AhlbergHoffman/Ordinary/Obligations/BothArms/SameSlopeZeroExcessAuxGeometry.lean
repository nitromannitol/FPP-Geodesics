/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Obligations.Differences.LineSlopes
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# The point reflection and the backward arm of a line

Deterministic part of the proof that lines of the same slope have zero excess through each other's vertices (11.2):
the point reflection `z ↦ -z` as an automorphism of the grid, the Busemann function of the reflected arm, and the
fact that the backward arm of a line of forward slope `f` is Busemann-linear to `-f`.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.SameSlopeZeroExcessAux

/-- The point reflection `z ↦ -z` as an automorphism of the grid. -/
def negIso : grid ≃g grid where
  toEquiv := Equiv.neg (ℤ × ℤ)
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.neg_apply, ne_eq, Prod.neg_mk, Prod.mk.injEq,
      Prod.mk_add_mk]
    omega

@[simp] theorem negIso_apply (z : ℤ × ℤ) : negIso z = -z := rfl

theorem toPlane_neg (z : ℤ × ℤ) : toPlane (-z) = -toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem norm_toPlane_neg (z : ℤ × ℤ) : ‖toPlane (-z)‖ = ‖toPlane z‖ := by
  rw [toPlane_neg, norm_neg]

/-- The conclusion of `ae_busemann_eq_of_forward_slope_pos` at the configuration `ω`: any two injective bigeodesics
whose forward arms are Busemann-linear to the same supporting form `f` with positive second coefficient have the
same forward Busemann function. -/
def ForwardFieldsEqual (μ : PlaneNorm) (ω : Config) : Prop :=
  ∀ p q : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic ω p → Function.Injective q →
    IsBigeodesic ω q → ∀ f : Plane →L[ℝ] ℝ, IsSupporting μ f → 0 < f (!₂[0, 1]) →
      BusemannLinearTo ω (fun j : ℕ => p j) f → BusemannLinearTo ω (fun j : ℕ => q j) f →
        ∀ B C : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p j) B → IsBusemann ω (fun j : ℕ => q j) C →
          B = C

/-- The conclusion of `ae_busemannLinearTo_of_injective_ray` at the configuration `ω`: every injective ray at every
root has a Busemann function asymptotically linear to some supporting form. -/
def InjectiveRaysLinear (μ : PlaneNorm) (ω : Config) : Prop :=
  ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, Function.Injective g →
    ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ

/-- The Busemann function of a reflected ray is the reflected Busemann function. -/
theorem isBusemann_reflect {ω' ω : Config} (hT : ∀ x y : ℤ × ℤ, passageTime ω' x y = passageTime ω (-x) (-y))
    {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) :
    IsBusemann ω' (fun j => -g j) (fun x y => B (-x) (-y)) := by
  intro x y
  have := hB (-x) (-y)
  simpa [hT] using this

/-- The reflected backward arm of a bigeodesic is Busemann-linear to the opposite form: if the forward arm of `p`
is Busemann-linear to `f` and its backward arm has Busemann function `B`, then `B` is a Busemann function of the
backward arm, `x ↦ B (-·) (-·)` is a Busemann function of the reflected arm, and the reflected arm is
Busemann-linear to `f`. -/
theorem exists_reflected_arm {μ : PlaneNorm} {ω' ω : Config}
    (hT : ∀ x y : ℤ × ℤ, passageTime ω' x y = passageTime ω (-x) (-y)) (hlin : InjectiveRaysLinear μ ω)
    {p : ℤ → ℤ × ℤ} (hpinj : Function.Injective p) (hp : IsBigeodesic ω p) {f : Plane →L[ℝ] ℝ}
    (hpf : BusemannLinearTo ω (fun j : ℕ => p j) f) :
    ∃ Bm : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => p (-(j : ℤ))) Bm ∧
      IsBusemann ω' (fun j : ℕ => -p (-(j : ℤ))) (fun x y => Bm (-x) (-y)) ∧
      BusemannLinearTo ω' (fun j : ℕ => -p (-(j : ℤ))) f := by
  have hray : IsRay ω (fun j : ℕ => p (-(j : ℤ))) := by
    have := R418.Sector.isBigeodesic_neg hp 0
    simpa using this
  have hmem : (fun j : ℕ => p (-(j : ℤ))) ∈ rays ω (p 0) := ⟨by simp, hray⟩
  have hinj : Function.Injective (fun j : ℕ => p (-(j : ℤ))) := fun a b hab => by
    have := hpinj hab
    omega
  obtain ⟨ρ', -, ⟨Bm, hBm, hlinBm⟩, -⟩ := hlin (p 0) _ hmem hinj
  have hρ' : BusemannLinearTo ω (fun j : ℕ => p (-(j : ℤ))) ρ' := ⟨Bm, hBm, hlinBm⟩
  have hsum : f + ρ' = 0 := add_eq_zero_of_isBigeodesic ω p hp f ρ' hpf hρ'
  have hρ'f : ∀ v : Plane, ρ' v = -f v := fun v => by
    have := congrArg (fun L : Plane →L[ℝ] ℝ => L v) hsum
    simp only [add_apply, zero_apply] at this
    linarith
  refine ⟨Bm, hBm, isBusemann_reflect hT hBm, ⟨_, isBusemann_reflect hT hBm, ?_⟩⟩
  have h := hlinBm.comp (Equiv.neg (ℤ × ℤ)).injective.tendsto_cofinite
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, neg_zero, toPlane_neg, hρ'f, map_neg, neg_neg]
  rw [norm_neg]

end AhlbergHoffman.Ordinary.SameSlopeZeroExcessAux
