/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Bridge.IsoWalk
public import AhlbergHoffman.R418.Metric.Symmetry

/-!
# Helpers: the four quarter-turn frames

For an automorphism `σ` of the grid fixing the origin whose action on the plane is a linear isometry `S`, a Busemann
function of `q` asymptotically linear to `ρ` for `ω` gives a Busemann function of `σ⁻¹ ∘ q` asymptotically linear to
`ρ ∘ S` for the relabelled configuration `ω ∘ σ.mapEdgeSet`; and `ρ ∘ S` is supporting whenever `ρ` is and `S`
preserves the norm `μ`. For the four powers of the quarter turn, the second coefficients `ρ (S e₂)` are
`ρ e₂, -ρ e₁, -ρ e₂, ρ e₁`, which cannot all be non-positive for a nonzero `ρ`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.RotatedFrameSlopeAux

/-! ### Transport along a grid automorphism -/

/-- Passage times of the relabelled configuration `ω ∘ σ.mapEdgeSet` are passage times between the `σ`-images. -/
theorem passageTime_comp_mapEdgeSet (σ : grid ≃g grid) (ω : Config) (x y : ℤ × ℤ) :
    passageTime (ω ∘ σ.mapEdgeSet) x y = passageTime ω (σ x) (σ y) :=
  Bridge.iInf_dartWeightSum_map σ (ωG := ω ∘ σ.mapEdgeSet) (ωH := ω) (fun _ => rfl) x y

/-- **Transport of an asymptotically linear Busemann function.** If `σ` fixes the origin and acts on the plane through
the norm preserving map `S`, then the Busemann function of `σ⁻¹ ∘ g` for `ω ∘ σ.mapEdgeSet` is `B (σ ·) (σ ·)`, and it
is asymptotically linear to `ρ ∘ S`. -/
theorem busemannLinearTo_comp (ω : Config) (σ : grid ≃g grid) (h0 : σ 0 = 0) (S : Plane →L[ℝ] Plane)
    (hS : ∀ z, toPlane (σ z) = S (toPlane z)) (hSn : ∀ v, ‖S v‖ = ‖v‖) (g : ℕ → ℤ × ℤ)
    (ρ : Plane →L[ℝ] ℝ) (h : BusemannLinearTo ω g ρ) :
    BusemannLinearTo (ω ∘ σ.mapEdgeSet) (fun j => σ.symm (g j)) (ρ.comp S) := by
  obtain ⟨B, hB, hlim⟩ := h
  refine ⟨fun x y => B (σ x) (σ y), fun x y => ?_, ?_⟩
  · refine (hB (σ x) (σ y)).congr fun k => ?_
    simp only [passageTime_comp_mapEdgeSet, RelIso.apply_symm_apply]
  · have hinj : Function.Injective σ := σ.toEquiv.injective
    have h1 := hlim.comp hinj.tendsto_cofinite
    refine h1.congr fun y => ?_
    simp only [Function.comp_apply, h0, hS, hSn, ContinuousLinearMap.comp_apply]

/-- A norm preserving surjective linear change of variables carries a supporting form to a supporting form. -/
theorem isSupporting_comp {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) (S : Plane →L[ℝ] Plane)
    (hμ : ∀ v, μ.1 (S v) = μ.1 v) (hSs : Function.Surjective S) : IsSupporting μ (ρ.comp S) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := hρ
  obtain ⟨p', rfl⟩ := hSs p
  refine ⟨p', by rw [← hμ]; exact hp1, by simpa using hp2, fun q hq => ?_⟩
  simpa using hp3 (S q) (by rwa [hμ])

/-! ### The four frames -/

/-- The quarter turn `(a, b) ↦ (-b, a)` of the plane, as a linear map. -/
noncomputable def rotL : Plane →ₗ[ℝ] Plane where
  toFun v := !₂[-v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- The quarter turn of the plane, as a continuous linear map. -/
noncomputable def rotCLM : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap rotL

theorem rotCLM_apply (v : Plane) : rotCLM v = !₂[-v 1, v 0] := rfl

theorem toPlane_rotIso (z : ℤ × ℤ) : toPlane (R418.rotIso z) = rotCLM (toPlane z) := by
  ext i; fin_cases i <;> simp [toPlane, rotCLM_apply, R418.rotIso, R418.rotEquiv]

theorem rotInvL_rotCLM (v : Plane) : R418.rotInvL (rotCLM v) = v := by
  ext i; fin_cases i <;> simp [R418.rotInvL_apply, rotCLM_apply]

theorem rotCLM_rotInvL (v : Plane) : rotCLM (R418.rotInvL v) = v := by
  ext i; fin_cases i <;> simp [R418.rotInvL_apply, rotCLM_apply]

theorem norm_rotCLM (v : Plane) : ‖rotCLM v‖ = ‖v‖ := by
  rw [← R418.norm_rotInvL (rotCLM v), rotInvL_rotCLM]

theorem rotCLM_surjective : Function.Surjective rotCLM := fun v => ⟨R418.rotInvL v, rotCLM_rotInvL v⟩

/-- The four rotations of the grid by `k` quarter turns. -/
def frameIso : Fin 4 → (grid ≃g grid) :=
  ![SimpleGraph.Iso.refl, R418.rotIso, R418.rotIso.trans R418.rotIso,
    R418.rotIso.trans (R418.rotIso.trans R418.rotIso)]

/-- The four rotations of the plane by `k` quarter turns. -/
noncomputable def frameCLM : Fin 4 → (Plane →L[ℝ] Plane) :=
  ![1, rotCLM, rotCLM * rotCLM, rotCLM * (rotCLM * rotCLM)]

theorem frameIso_zero (k : Fin 4) : frameIso k 0 = 0 := by
  fin_cases k <;> simp [frameIso, R418.rotIso, R418.rotEquiv]

theorem toPlane_frameIso (k : Fin 4) (z : ℤ × ℤ) : toPlane (frameIso k z) = frameCLM k (toPlane z) := by
  fin_cases k <;> simp [frameIso, frameCLM, toPlane_rotIso]

theorem norm_frameCLM (k : Fin 4) (v : Plane) : ‖frameCLM k v‖ = ‖v‖ := by
  fin_cases k <;> simp [frameCLM, norm_rotCLM]

theorem frameCLM_surjective (k : Fin 4) : Function.Surjective (frameCLM k) := by
  fin_cases k
  · exact fun v => ⟨v, rfl⟩
  · exact rotCLM_surjective
  · exact rotCLM_surjective.comp rotCLM_surjective
  · exact rotCLM_surjective.comp (rotCLM_surjective.comp rotCLM_surjective)

theorem shapeNorm_frameCLM {μ : PlaneNorm} (hrot : ∀ x : Plane, μ.1 !₂[-x 1, x 0] = μ.1 x) (k : Fin 4)
    (v : Plane) : μ.1 (frameCLM k v) = μ.1 v := by
  have h : ∀ x : Plane, μ.1 (rotCLM x) = μ.1 x := hrot
  fin_cases k <;> simp [frameCLM, h]

/-- The second coefficients of the four frames: `ρ e₂, -ρ e₁, -ρ e₂, ρ e₁`. -/
theorem frameCLM_e₂ (k : Fin 4) :
    frameCLM k !₂[0, 1] = ![(!₂[0, 1] : Plane), !₂[-1, 0], !₂[0, -1], !₂[1, 0]] k := by
  fin_cases k <;> (ext i; fin_cases i <;> simp [frameCLM, rotCLM_apply])

/-- A nonzero form has a positive second coefficient in some frame. -/
theorem exists_frame_pos {ρ : Plane →L[ℝ] ℝ} {p : Plane} (hp : ρ p = 1) :
    ∃ k : Fin 4, 0 < ρ (frameCLM k !₂[0, 1]) := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  have h3 := hcon 3
  simp only [frameCLM_e₂] at h0 h1 h2 h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have e1 : (!₂[-1, 0] : Plane) = -(!₂[1, 0] : Plane) := by ext i; fin_cases i <;> simp
  have e2 : (!₂[0, -1] : Plane) = -(!₂[0, 1] : Plane) := by ext i; fin_cases i <;> simp
  rw [e1, map_neg] at h1
  rw [e2, map_neg] at h2
  have hp' : p = p 0 • (!₂[1, 0] : Plane) + p 1 • (!₂[0, 1] : Plane) := by
    ext i; fin_cases i <;> simp
  have hz1 : ρ !₂[1, 0] = 0 := by linarith
  have hz2 : ρ !₂[0, 1] = 0 := by linarith
  rw [hp', map_add, map_smul, map_smul, hz1, hz2] at hp
  simp at hp

end AhlbergHoffman.Ordinary.RotatedFrameSlopeAux
