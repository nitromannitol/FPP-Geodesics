/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.BigeoShiftAux

/-!
# Helpers for the horizontal shift of the triple space
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem envAct_apply (v : ℤ × ℤ) (ω : Config) (e : Edge) :
    R418.envAct v ω e = ω (Bridge.edgeShift v e) := Shape.shift_apply_apply v ω e

theorem envAct_envAct (a b : ℤ × ℤ) (ω : Config) :
    R418.envAct b (R418.envAct a ω) = R418.envAct (a + b) ω := Shape.shift_shift a b ω

theorem usableCount_envAct (ω : Config) (b₀ : ℝ≥0) (v : ℤ × ℤ) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    usableCount (R418.envAct v ω) b₀ p =
      usableCount ω b₀ (p.map (Bridge.shiftIso v).toHom) := by
  classical
  unfold usableCount
  rw [SimpleGraph.Walk.darts_map, List.countP_map]
  congr 1
  funext d
  simp only [Function.comp, Shape.shift_apply_apply]
  rfl

theorem usableFrom_of_mem_shift (b₀ : ℝ≥0) (n₀ : ℕ) (v z : ℤ × ℤ) (ω : Config)
    (h : ω ∈ usableFrom b₀ n₀ (z + v)) : R418.envAct v ω ∈ usableFrom b₀ n₀ z := by
  intro y p hp hl
  have := h (y + v) (p.map (Bridge.shiftIso v).toHom)
    (hp.map (Bridge.shiftIso v).injective) (le_of_le_of_eq hl (SimpleGraph.Walk.length_map _ _).symm)
  rw [usableCount_envAct]
  exact le_of_eq_of_le (SimpleGraph.Walk.length_map _ _).symm this

theorem mem_usableFrom_envAct_iff (b₀ : ℝ≥0) (n₀ : ℕ) (v z : ℤ × ℤ) (ω : Config) :
    R418.envAct v ω ∈ usableFrom b₀ n₀ z ↔ ω ∈ usableFrom b₀ n₀ (z + v) := by
  refine ⟨fun h => ?_, usableFrom_of_mem_shift b₀ n₀ v z ω⟩
  have h' := usableFrom_of_mem_shift b₀ n₀ (-v) (z + v) (R418.envAct v ω)
    (by rwa [add_neg_cancel_right])
  have e : R418.envAct (-v) (R418.envAct v ω) = ω := by
    show Shape.shift (-v) (Shape.shift v ω) = ω
    rw [Shape.shift_shift, add_neg_cancel, Shape.shift_zero]
  rwa [e] at h'

theorem height_edgeShift (S : PertSetup μ D₀) (v₁ : ℤ) (e : Edge) :
    S.height (Bridge.edgeShift (S.J.site v₁) e) = S.height e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    simp [PertSetup.height, Bridge.coe_edgeShift, S.J.x2_add, S.J.x2_site]

theorem mem_region_edgeShift (S : PertSetup μ D₀) (v₁ k₁ : ℤ) (R : ℕ) (e : Edge) :
    Bridge.edgeShift (S.J.site v₁) e ∈ S.region (k₁ + v₁) R ↔ e ∈ S.region k₁ R := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
    have hh := height_edgeShift S v₁ ⟨s(a, b), he⟩
    simp only [PertSetup.region, mem_ofPred_eq, hh, Bridge.coe_edgeShift]
    simp [S.J.x1_add, S.J.x1_site]

end AhlbergHoffman.Bigeo.Part2
