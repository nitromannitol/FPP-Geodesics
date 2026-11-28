/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Lattice symmetries of the plane and of the grid

Deterministic part of the reduction of (8.4) to the standard frame (Part I, Section 8): four lattice symmetries
(the identity, the coordinate swap, the vertical reflection and the quarter turn) as pairs of an automorphism `σ` of
the grid and a linear isometry `L` of the plane with `toPlane (σ z) = L (toPlane z)`; the way such a pair acts on
supporting forms (`f ↦ f ∘ L`), contact arcs and the filters `toContact`; and the existence, for each form `f` with
`f ≠ 0`, of a pair for which the pulled back form has positive second coefficient.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.SignedFrameTransportAux

/-! ### Frames -/

/-- A lattice symmetry: an automorphism `σ` of the grid together with the linear isometry `L` of the plane that
it induces. -/
structure Frame where
  /-- The automorphism of the grid. -/
  σ : grid ≃g grid
  /-- The induced linear isometry of the plane. -/
  L : Plane ≃ₗᵢ[ℝ] Plane
  /-- `σ` acts on the plane as `L`. -/
  toPlane_σ : ∀ z : ℤ × ℤ, toPlane (σ z) = L (toPlane z)

namespace Frame

variable (Fr : Frame)

/-- The pull-back `f ∘ L` of a form. -/
noncomputable def pull (f : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  f.comp (Fr.L.toContinuousLinearEquiv : Plane →L[ℝ] Plane)

@[simp] theorem pull_apply (f : Plane →L[ℝ] ℝ) (x : Plane) : Fr.pull f x = f (Fr.L x) := rfl

theorem toPlane_σ_symm (z : ℤ × ℤ) : toPlane (Fr.σ.symm z) = Fr.L.symm (toPlane z) := by
  have h := Fr.toPlane_σ (Fr.σ.symm z)
  rw [RelIso.apply_symm_apply] at h
  exact (Fr.L.symm_apply_eq.2 h).symm

theorem unitDir_σ_symm (z : ℤ × ℤ) : unitDir (Fr.σ.symm z) = Fr.L.symm (unitDir z) := by
  rw [unitDir, unitDir, toPlane_σ_symm, LinearIsometryEquiv.norm_map, map_smul]

/-- A pair `(σ, L)` of a frame, with `μ ∘ L = μ`, carries a supporting form `f` to the supporting form `f ∘ L`. -/
theorem isSupporting_pull {μ : PlaneNorm} (hμ : ∀ x, μ.1 (Fr.L x) = μ.1 x) {f : Plane →L[ℝ] ℝ}
    (hf : IsSupporting μ f) : IsSupporting μ (Fr.pull f) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := hf
  have hLp : μ.1 (Fr.L.symm p) = μ.1 p := by
    have := hμ (Fr.L.symm p)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨Fr.L.symm p, hLp.trans hp1, ?_, fun q hq => ?_⟩
  · rw [pull_apply, LinearIsometryEquiv.apply_symm_apply, hp2]
  · rw [pull_apply]
    exact hp3 _ (by rwa [hμ])

theorem mapsTo_contactArc_symm {μ : PlaneNorm} (hμ : ∀ x, μ.1 (Fr.L x) = μ.1 x) (f : Plane →L[ℝ] ℝ) :
    MapsTo Fr.L.symm (contactArc μ f) (contactArc μ (Fr.pull f)) := by
  rintro u ⟨hu1, hu2⟩
  refine ⟨by rw [LinearIsometryEquiv.norm_map, hu1], ?_⟩
  rw [pull_apply, LinearIsometryEquiv.apply_symm_apply, ← hu2, ← hμ (Fr.L.symm u),
    LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of the lattice map carries the terminals `z → K` to the terminals `z → L⁻¹ K`; for contact arcs
this is the passage from `f` to `f ∘ L`. -/
theorem tendsto_σ_symm_toContact {μ : PlaneNorm} (hμ : ∀ x, μ.1 (Fr.L x) = μ.1 x) (f : Plane →L[ℝ] ℝ) :
    Tendsto Fr.σ.symm (toContact (contactArc μ f)) (toContact (contactArc μ (Fr.pull f))) := by
  unfold toContact
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · exact (Fr.σ.symm.injective.tendsto_cofinite).comp inf_le_left
  · rw [tendsto_comap_iff]
    have h1 : Tendsto unitDir (cofinite ⊓ comap unitDir (𝓝ˢ (contactArc μ f))) (𝓝ˢ (contactArc μ f)) :=
      tendsto_comap.mono_left inf_le_right
    have h2 := (Fr.L.symm.continuous.tendsto_nhdsSet (Fr.mapsTo_contactArc_symm hμ f)).comp h1
    refine h2.congr fun z => ?_
    simp only [Function.comp_apply, unitDir_σ_symm]

end Frame

/-! ### The four frames -/

/-- The coordinate swap `(a, b) ↦ (b, a)` as an automorphism of the grid. -/
def swapIso : grid ≃g grid where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk_add_mk,
      Prod.mk.injEq, ne_eq]
    omega

/-- The vertical reflection `(a, b) ↦ (a, -b)` as an automorphism of the grid. -/
def reflIso : grid ≃g grid where
  toEquiv := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.neg_apply, ne_eq, Prod.mk.injEq, Prod.mk_add_mk]
    omega

/-- The quarter turn `(a, b) ↦ (-b, a)` of `ℤ²`. -/
def turnEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (-z.2, z.1)
  invFun z := (z.2, -z.1)
  left_inv z := by simp
  right_inv z := by simp

/-- The quarter turn as an automorphism of the grid. -/
def turnIso : grid ≃g grid where
  toEquiv := turnEquiv
  map_rel_iff' := by
    intro a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [grid, SimpleGraph.fromRel_adj, turnEquiv, Equiv.coe_fn_mk, ne_eq, Prod.mk.injEq,
      Prod.mk_add_mk]
    omega

/-- The coordinate swap `x ↦ (x₁, x₀)` of the plane as a linear isometry. -/
noncomputable def swapLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 1, x 0]
  invFun x := !₂[x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, add_comm]

/-- The vertical reflection `x ↦ (x₀, -x₁)` of the plane as a linear isometry. -/
noncomputable def reflLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]

/-- The quarter turn `x ↦ (-x₁, x₀)` of the plane as a linear isometry. -/
noncomputable def turnLIE : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[-x 1, x 0]
  invFun x := !₂[x 1, -x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, add_comm]

@[simp] theorem swapLIE_apply (x : Plane) : swapLIE x = !₂[x 1, x 0] := rfl
@[simp] theorem reflLIE_apply (x : Plane) : reflLIE x = !₂[x 0, -x 1] := rfl
@[simp] theorem turnLIE_apply (x : Plane) : turnLIE x = !₂[-x 1, x 0] := rfl

/-- The identity frame. -/
noncomputable def idFrame : Frame where
  σ := RelIso.refl _
  L := LinearIsometryEquiv.refl ℝ Plane
  toPlane_σ _ := rfl

/-- The frame of the coordinate swap. -/
noncomputable def swapFrame : Frame where
  σ := swapIso
  L := swapLIE
  toPlane_σ z := by ext i; fin_cases i <;> simp [swapIso, toPlane]

/-- The frame of the vertical reflection. -/
noncomputable def reflFrame : Frame where
  σ := reflIso
  L := reflLIE
  toPlane_σ z := by ext i; fin_cases i <;> simp [reflIso, toPlane]

/-- The frame of the quarter turn. -/
noncomputable def turnFrame : Frame where
  σ := turnIso
  L := turnLIE
  toPlane_σ z := by ext i; fin_cases i <;> simp [turnIso, turnEquiv, toPlane]

/-! ### Invariance of the norm and the choice of frame -/

/-- The quarter turn preserves a norm invariant under the swap and the reflection of the first coordinate. -/
theorem norm_turnLIE (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 !₂[x 1, x 0] = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 !₂[-x 0, x 1] = μ.1 x) (x : Plane) : μ.1 (turnLIE x) = μ.1 x := by
  have h := hrefl !₂[x 1, x 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [turnLIE_apply, h, hswap]

/-- The vertical reflection preserves a norm invariant under the swap and the reflection of the first coordinate. -/
theorem norm_reflLIE (μ : PlaneNorm) (hswap : ∀ x : Plane, μ.1 !₂[x 1, x 0] = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 !₂[-x 0, x 1] = μ.1 x) (x : Plane) : μ.1 (reflLIE x) = μ.1 x := by
  have h := hswap !₂[-x 1, x 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [reflLIE_apply, h, ← turnLIE_apply, norm_turnLIE μ hswap hrefl]

/-- A form with `f ≠ 0` is nonzero on one of the two axes. -/
theorem exists_ne_zero_axis {f : Plane →L[ℝ] ℝ} {p : Plane} (hp : f p = 1) :
    f (!₂[1, 0]) ≠ 0 ∨ f (!₂[0, 1]) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hp' : p = p 0 • (!₂[1, 0] : Plane) + p 1 • (!₂[0, 1] : Plane) := by
    ext i; fin_cases i <;> simp
  rw [hp', map_add, map_smul, map_smul, hcon.1, hcon.2] at hp
  simp at hp

/-- For every supporting form there is one of four frames, with `μ ∘ L = μ`, for which the pulled back form has
positive second coefficient (Part I, Section 8). -/
theorem exists_frame_pull_pos {μ : PlaneNorm} (hswap : ∀ x : Plane, μ.1 !₂[x 1, x 0] = μ.1 x)
    (hrefl : ∀ x : Plane, μ.1 !₂[-x 0, x 1] = μ.1 x) {f : Plane →L[ℝ] ℝ} (hf : IsSupporting μ f) :
    ∃ Fr : Frame, (∀ x, μ.1 (Fr.L x) = μ.1 x) ∧ 0 < (Fr.pull f) (!₂[0, 1]) := by
  obtain ⟨p, -, hp, -⟩ := hf
  rcases exists_ne_zero_axis hp with h1 | h2
  · rcases h1.lt_or_gt with h | h
    · refine ⟨turnFrame, norm_turnLIE μ hswap hrefl, ?_⟩
      show 0 < f (turnLIE !₂[0, 1])
      have : turnLIE !₂[0, 1] = -(!₂[1, 0] : Plane) := by ext i; fin_cases i <;> simp
      rw [this, map_neg]
      linarith
    · refine ⟨swapFrame, hswap, ?_⟩
      show 0 < f (swapLIE !₂[0, 1])
      have : swapLIE !₂[0, 1] = (!₂[1, 0] : Plane) := by ext i; fin_cases i <;> simp
      rw [this]
      exact h
  · rcases h2.lt_or_gt with h | h
    · refine ⟨reflFrame, norm_reflLIE μ hswap hrefl, ?_⟩
      show 0 < f (reflLIE !₂[0, 1])
      have : reflLIE !₂[0, 1] = -(!₂[0, 1] : Plane) := by ext i; fin_cases i <;> simp
      rw [this, map_neg]
      linarith
    · refine ⟨idFrame, fun x => rfl, ?_⟩
      exact h

end AhlbergHoffman.Ordinary.SignedFrameTransportAux
