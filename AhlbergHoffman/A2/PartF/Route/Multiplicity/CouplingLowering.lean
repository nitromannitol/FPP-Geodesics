/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Route.Detour.CutLowering
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.Bigeo.Part2.GainBoundAux2

/-!
# A bigeodesic through a lowered edge persists

Let `ω, ω'` agree off the edge `e₀` with `ω e₀ ≤ ω' e₀`, so `ω` is the lowering of `ω'` at `e₀`. A bigeodesic `q`
of `ω'` which is injective and traverses `e₀` is a bigeodesic of `ω` (`DetourAux.bigeodesic_lowering`: every finite
segment of `q` lies in one containing `e₀`, which stays a geodesic, and subsegments of geodesics are geodesics). Both
arms of `q` are rays of `ω` and of `ω'` (reversal of a bigeodesic), so their Busemann functions exist, differ by at
most `2 (ω' e₀ - ω e₀)` and are linear to the same slopes (`busemannLinearTo_of_finite_modification`).
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace MultiplicityAux

/-- A configuration agreeing with `ω'` off `e₀` is the lowering of `ω'` to its value at `e₀`. -/
theorem eq_lowerEdge_of_eq_off {ω ω' : Config} {e₀ : Edge} (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f) :
    ω = PartD.lowerEdge ω' e₀ (ω e₀) := by
  funext f
  by_cases hf : f = e₀
  · subst hf
    simp [PartD.lowerEdge]
  · rw [PartD.lowerEdge, Function.update_of_ne hf]
    exact hoff f hf

/-- A ray of both `ω` and `ω'` has the same Busemann slopes in both, when the two configurations agree off one
edge. -/
theorem busemannLinearTo_iff_of_isRay {ω ω' : Config} {e₀ : Edge}
    (hoff : ∀ f : Edge, f ≠ e₀ → ω f = ω' f) {g : ℕ → Vertex} (hg : IsRay ω g) (hg' : IsRay ω' g)
    (ρ : Slope) : BusemannLinearTo ω g ρ ↔ BusemannLinearTo ω' g ρ := by
  have h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e| :=
    fun ω ω' F hF x y => Bigeo.Part1.abs_passageTime_sub_le_of_finite ω ω' F hF x y
  have hF : ∀ e ∉ ({e₀} : Finset Edge), ω' e = ω e := fun e he =>
    (hoff e (by simpa using he)).symm
  have hF' : ∀ e ∉ ({e₀} : Finset Edge), ω e = ω' e := fun e he => hoff e (by simpa using he)
  exact ⟨fun h => Bigeo.Part2.busemannLinearTo_of_finite_modification h05 ω ω' {e₀} hF hg' h,
    fun h => Bigeo.Part2.busemannLinearTo_of_finite_modification h05 ω' ω {e₀} hF' hg h⟩

end MultiplicityAux

theorem Route.F332 : Stmt.F332 := by
  intro ω ω' e₀ hoff hle x I pfx q hq he
  obtain ⟨hq0, hinj, hbi', ⟨ρ, hρI, hρ⟩, hpfx⟩ := hq
  obtain ⟨i, hi⟩ := he
  have hbi : IsBigeodesic ω q := by
    have h := DetourAux.bigeodesic_lowering hbi' hinj hle hi
    rwa [← MultiplicityAux.eq_lowerEdge_of_eq_off hoff] at h
  have hup : IsRay ω (fun n : ℕ => q n) := Bigeo.isRay_upperArm hbi
  have hup' : IsRay ω' (fun n : ℕ => q n) := Bigeo.isRay_upperArm hbi'
  have hlow : IsRay ω (fun n : ℕ => q (-(n : ℤ))) := Bigeo.isRay_lowerArm hbi
  have hlow' : IsRay ω' (fun n : ℕ => q (-(n : ℤ))) := Bigeo.isRay_lowerArm hbi'
  have hup_iff := MultiplicityAux.busemannLinearTo_iff_of_isRay hoff hup hup'
  exact ⟨⟨hq0, hinj, hbi, ⟨ρ, hρI, (hup_iff ρ).2 hρ⟩, hpfx⟩, hup_iff,
    MultiplicityAux.busemannLinearTo_iff_of_isRay hoff hlow hlow'⟩

end AhlbergHoffman.A2.PartF
