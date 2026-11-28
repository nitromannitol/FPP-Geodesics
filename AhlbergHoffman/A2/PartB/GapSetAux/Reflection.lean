/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.ArgCCW

/-!
# Reflection transport for canonical families
-/

@[expose] public section

open MeasureTheory
open Complex
open scoped ComplexConjugate

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- The continuous linear map on the plane induced by reflection across the horizontal axis. -/
noncomputable def reflectionPlaneLinear : Plane →L[ℝ] Plane :=
  reflL.mkContinuous 1 (by
    intro x
    calc
      ‖reflL x‖ = ‖x‖ := norm_reflL x
      _ ≤ 1 * ‖x‖ := by simp)

/-- Reflection of a linear functional by precomposition with the plane reflection. -/
noncomputable def reflectSlope (r : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  r.comp reflectionPlaneLinear

/-- Applying the plane reflection twice returns the original linear functional. -/
theorem reflectSlope_reflectSlope (r : Plane →L[ℝ] ℝ) :
    reflectSlope (reflectSlope r) = r := by
  ext x
  simp [reflectSlope, reflectionPlaneLinear, ContinuousLinearMap.comp_apply, reflL_reflL]

/-- The canonical family obtained by reflecting both the configuration and its rays. -/
noncomputable def reflectFamily (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) :
    Config → ℤ × ℤ → ℕ → ℤ × ℤ :=
  fun ω x k => gridRefl (G (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl.symm x) k)

/-- Reflection preserves the slope set and transports canonical families to the reflected slope. -/
theorem isCanonicalFamily_reflect (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G r) :
    IsCanonicalFamily P (reflectFamily G) (reflectSlope r) := by
  let f : grid ≃g grid := gridRefl
  have hf0 : f 0 = 0 := by simp [f, gridRefl]
  have hadd : ∀ x y : ℤ × ℤ, f (x + y) = f x + f y := by
    intro x y
    simp [f, gridRefl]
    abel
  have hplane : ∀ z : ℤ × ℤ, toPlane (f.symm z) = reflectionPlaneLinear (toPlane z) := by
    intro z
    rw [toPlane_gridRefl_symm]
    rfl
  have hnorm : ∀ z : ℤ × ℤ, ‖toPlane (f.symm z)‖ = ‖toPlane z‖ := by
    intro z
    rw [hplane z]
    change ‖reflL (toPlane z)‖ = ‖toPlane z‖
    exact norm_reflL _
  have hmp : MeasurePreserving (AhlbergHoffman.A2.PartA.configMap f) P P := by
    convert hP.symmetric.2 using 1
    funext ω
    funext e
    rfl
  have h := AhlbergHoffman.A2.PartA.isCanonicalFamily_map_configMap
    f hf0 hadd reflectionPlaneLinear hplane hnorm hmp hG
  change IsCanonicalFamily P
    (fun ω x k => gridRefl
      (G (AhlbergHoffman.A2.PartA.configMap gridRefl ω) (gridRefl.symm x) k))
    (r.comp reflectionPlaneLinear)
  exact h

/-- Reflected slopes belong to the slope set. -/
theorem mem_slopeSet_reflect (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {r : Plane →L[ℝ] ℝ} (hr : r ∈ slopeSet P) :
    reflectSlope r ∈ slopeSet P := by
  obtain ⟨G, hG⟩ := hr
  exact ⟨reflectFamily G, isCanonicalFamily_reflect P hP hG⟩

/-- The normal of a reflected functional is the complex conjugate of its normal. -/
theorem slopeNormal_reflectSlope (r : Plane →L[ℝ] ℝ) :
    AhlbergHoffman.A2.PartA.slopeNormal (reflectSlope r) =
      conj (AhlbergHoffman.A2.PartA.slopeNormal r) := by
  apply Complex.ext
  · simp only [AhlbergHoffman.A2.PartA.slopeNormal, Complex.conj_re]
    rw [reflectSlope, ContinuousLinearMap.comp_apply]
    apply congrArg r
    change reflL (toPlane (1, 0)) = toPlane (1, 0)
    rw [reflL_apply]
    ext i
    fin_cases i <;> simp [toPlane]
  · simp only [AhlbergHoffman.A2.PartA.slopeNormal, Complex.conj_im]
    rw [reflectSlope, ContinuousLinearMap.comp_apply]
    have hv : reflectionPlaneLinear (toPlane (0, 1)) = -(toPlane (0, 1)) := by
      change reflL (toPlane (0, 1)) = -(toPlane (0, 1))
      rw [reflL_apply]
      ext i
      fin_cases i <;> simp [toPlane]
    rw [hv, map_neg]

/-- Reflection reverses the cyclic order of three nonzero complex numbers. -/
theorem argCCW_conj_map {z₁ z₂ z₃ : ℂ} (h : ArgCCW z₁ z₂ z₃) :
    ArgCCW (conj z₁) (conj z₃) (conj z₂) := by
  unfold ArgCCW at h ⊢
  rcases h with ⟨hz₁, hz₂, hz₃, horder⟩
  let α := z₁.arg
  let β := z₂.arg
  let γ := z₃.arg
  have hαlo : -Real.pi < α := (arg_mem_Ioc z₁).1
  have hβlo : -Real.pi < β := (arg_mem_Ioc z₂).1
  have hγlo : -Real.pi < γ := (arg_mem_Ioc z₃).1
  have hαhi : α ≤ Real.pi := (arg_mem_Ioc z₁).2
  have hβhi : β ≤ Real.pi := (arg_mem_Ioc z₂).2
  have hγhi : γ ≤ Real.pi := (arg_mem_Ioc z₃).2
  rcases horder with h123 | h231 | h312
  · change α < β ∧ β < γ at h123
    by_cases hγπ : γ = Real.pi
    · have hαπ : α < Real.pi := by rw [← hγπ]; exact h123.1.trans h123.2
      have hβπ : β < Real.pi := by rw [← hγπ]; exact h123.2
      change z₁.arg < Real.pi at hαπ
      change z₂.arg < Real.pi at hβπ
      change z₃.arg = Real.pi at hγπ
      refine ⟨by simpa using hz₁, by simpa using hz₃, by simpa using hz₂,
        Or.inr (Or.inr ?_)⟩
      rw [Complex.arg_conj, Complex.arg_conj, Complex.arg_conj]
      simp only [hγπ, ne_of_lt hαπ, ne_of_lt hβπ, ite_true, ite_false]
      exact ⟨by linarith, by linarith [hαlo]⟩
    · have hαπ : α ≠ Real.pi := by
        intro he
        rw [he] at h123
        linarith [h123.1, h123.2, hγhi]
      have hβπ : β ≠ Real.pi := by
        intro he
        rw [he] at h123
        linarith [h123.1, h123.2, hγhi]
      change z₁.arg ≠ Real.pi at hαπ
      change z₂.arg ≠ Real.pi at hβπ
      change z₃.arg ≠ Real.pi at hγπ
      refine ⟨by simpa using hz₁, by simpa using hz₃, by simpa using hz₂,
        Or.inr (Or.inl ?_)⟩
      rw [Complex.arg_conj, Complex.arg_conj, Complex.arg_conj]
      simp only [hαπ, hγπ, hβπ, ite_false]
      exact ⟨by linarith, by linarith⟩
  · change β < γ ∧ γ < α at h231
    by_cases hαπ : α = Real.pi
    · have hβπ : β < Real.pi := by rw [← hαπ]; exact h231.1.trans h231.2
      have hγπ : γ < Real.pi := by rw [← hαπ]; exact h231.2
      change z₁.arg = Real.pi at hαπ
      change z₂.arg < Real.pi at hβπ
      change z₃.arg < Real.pi at hγπ
      refine ⟨by simpa using hz₁, by simpa using hz₃, by simpa using hz₂,
        Or.inr (Or.inl ?_)⟩
      rw [Complex.arg_conj, Complex.arg_conj, Complex.arg_conj]
      simp only [hαπ, ne_of_lt hγπ, ne_of_lt hβπ, ite_true, ite_false]
      exact ⟨by linarith, by linarith [hβlo]⟩
    · have hγπ : γ ≠ Real.pi := by
        intro he
        rw [he] at h231
        linarith [hαhi, h231.1, h231.2]
      have hβπ : β ≠ Real.pi := by
        intro he
        rw [he] at h231
        linarith [hγhi, h231.1, h231.2]
      change z₁.arg ≠ Real.pi at hαπ
      change z₂.arg ≠ Real.pi at hβπ
      change z₃.arg ≠ Real.pi at hγπ
      refine ⟨by simpa using hz₁, by simpa using hz₃, by simpa using hz₂,
        Or.inl ?_⟩
      rw [Complex.arg_conj, Complex.arg_conj, Complex.arg_conj]
      simp only [hαπ, hγπ, hβπ, ite_false]
      exact ⟨by linarith, by linarith⟩
  · change γ < α ∧ α < β at h312
    by_cases hβπ : β = Real.pi
    · have hγπ : γ < Real.pi := by rw [← hβπ]; exact h312.1.trans h312.2
      have hαπ : α < Real.pi := by rw [← hβπ]; exact h312.2
      change z₁.arg < Real.pi at hαπ
      change z₂.arg = Real.pi at hβπ
      change z₃.arg < Real.pi at hγπ
      refine ⟨by simpa using hz₁, by simpa using hz₃, by simpa using hz₂,
        Or.inl ?_⟩
      rw [Complex.arg_conj, Complex.arg_conj, Complex.arg_conj]
      simp only [ne_of_lt hαπ, hβπ, ne_of_lt hγπ, ite_true, ite_false]
      exact ⟨by linarith, by linarith [hγlo]⟩
    · have hαπ : α ≠ Real.pi := by
        intro he
        rw [he] at h312
        linarith [hβhi, h312.1, h312.2]
      have hγπ : γ ≠ Real.pi := by
        intro he
        rw [he] at h312
        linarith [hαhi, h312.1, h312.2]
      change z₁.arg ≠ Real.pi at hαπ
      change z₂.arg ≠ Real.pi at hβπ
      change z₃.arg ≠ Real.pi at hγπ
      refine ⟨by simpa using hz₁, by simpa using hz₃, by simpa using hz₂,
        Or.inr (Or.inr ?_)⟩
      rw [Complex.arg_conj, Complex.arg_conj, Complex.arg_conj]
      simp only [hαπ, hγπ, hβπ, ite_false]
      exact ⟨by linarith, by linarith⟩

/-- Reflection sends the order `r₁,r₂,r₃` to the reversed order `r₁,r₃,r₂`. -/
theorem argCCW_conj_flip_iff {z₁ z₂ z₃ : ℂ} :
    ArgCCW (conj z₁) (conj z₂) (conj z₃) ↔ ArgCCW z₁ z₃ z₂ := by
  constructor
  · intro h
    have h' := argCCW_conj_map (z₁ := conj z₁)
      (z₂ := conj z₂) (z₃ := conj z₃) h
    simpa using h'
  · exact argCCW_conj_map

/-- Reflection reverses the cyclic order of three linear functionals. -/
theorem slopeCCW_reflect_flip_iff {r₁ r₂ r₃ : Plane →L[ℝ] ℝ} :
    SlopeCCW (reflectSlope r₁) (reflectSlope r₂) (reflectSlope r₃) ↔
      SlopeCCW r₁ r₃ r₂ := by
  change ArgCCW (AhlbergHoffman.A2.PartA.slopeNormal (reflectSlope r₁))
      (AhlbergHoffman.A2.PartA.slopeNormal (reflectSlope r₂))
      (AhlbergHoffman.A2.PartA.slopeNormal (reflectSlope r₃)) ↔
    ArgCCW (AhlbergHoffman.A2.PartA.slopeNormal r₁)
      (AhlbergHoffman.A2.PartA.slopeNormal r₃)
      (AhlbergHoffman.A2.PartA.slopeNormal r₂)
  rw [slopeNormal_reflectSlope, slopeNormal_reflectSlope, slopeNormal_reflectSlope]
  exact argCCW_conj_flip_iff

end AhlbergHoffman.A2.PartB.GapSetAux
