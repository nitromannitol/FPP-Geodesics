/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Helpers for the positive area of three ends of a group

Elementary facts used in the assembly of `exists_faceSup_pos_of_arms_in_cone`: symmetry of
coalescence, a counterclockwise triple is a counterclockwise end list, a Busemann function that is
asymptotically linear has the linear asymptotics for the given Busemann function (uniqueness of
limits), and the reparametrization `k ↦ q (σ k)` of a bigeodesic by a sign `σ = ±1`.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Coalescence is symmetric. -/
theorem positiveArea_coalesce_symm {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h) : Coalesce h g := by
  obtain ⟨a, b, ht⟩ := hc
  exact ⟨b, a, fun t => (ht t).symm⟩

/-- Three pairwise non-coalescing rays in counterclockwise order form a counterclockwise list. -/
theorem positiveArea_isCCWEndList_triple {a b c : ℕ → ℤ × ℤ} (hab : ¬ Coalesce a b)
    (hac : ¬ Coalesce a c) (hbc : ¬ Coalesce b c) (h : EndsCCW a b c) :
    IsCCWEndList [a, b, c] := by
  refine ⟨by simp [hab, hac, hbc], fun i j k hij hjk hk => ?_⟩
  have hk3 : k < 3 := by simpa using hk
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl : k = 2 := by omega
  exact h

/-- If `B` is the Busemann function of `g` and `g` is Busemann-linear to `ρ`, then `B` has the
linear asymptotics: the Busemann function is unique. -/
theorem positiveArea_tendsto_of_busemannLinearTo {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} {ρ : Plane →L[ℝ] ℝ} (hB : IsBusemann ω g B)
    (hlin : BusemannLinearTo ω g ρ) :
    Tendsto (fun y : ℤ × ℤ => |B 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
  obtain ⟨B', hB', ht⟩ := hlin
  have h : ∀ y, B' 0 y = B 0 y := fun y => tendsto_nhds_unique (hB' 0 y) (hB 0 y)
  simpa only [h] using ht

/-- The reparametrization `k ↦ q (σ k)` of an injective bigeodesic by a sign is an injective
bigeodesic. -/
theorem positiveArea_reparam {ω : Config} {q : ℤ → ℤ × ℤ} (hinj : Function.Injective q)
    (hbi : IsBigeodesic ω q) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Injective (fun k : ℤ => q (σ * k)) ∧ IsBigeodesic ω (fun k : ℤ => q (σ * k)) := by
  rcases hσ with rfl | rfl
  · simpa using ⟨hinj, hbi⟩
  · refine ⟨fun a b hab => ?_, ?_⟩
    · have := hinj hab
      omega
    · simpa using R418.Sector.isBigeodesic_neg hbi

end AhlbergHoffman.A2.EndBoundary
