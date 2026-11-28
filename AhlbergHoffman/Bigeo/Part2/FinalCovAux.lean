/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.FinalMarksAux
public import AhlbergHoffman.Bigeo.Part2.BinBoundAux
public import AhlbergHoffman.Bigeo.Part2.TripleShiftAux

/-!
# Covariance of the marks under the horizontal shift

The identities for the horizontal shift of the triple space enter as the hypothesis `TripleIdentities S P`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The statement `tripleShift_identities` for fixed `S`, `P`. -/
def TripleIdentities (S : PertSetup μ D₀) (P : Measure Config) : Prop :=
  ∀ (v₁ k₁ y₁ : ℤ) (R : ℕ) (ω : TripleConfig),
    (∀ e : Edge, S.ξ P e (tripleShift (S.J.site v₁) ω) ↔
      S.ξ P (Bridge.edgeShift (S.J.site v₁) e) ω) ∧
    baseEnv (tripleShift (S.J.site v₁) ω) = R418.envAct (S.J.site v₁) (baseEnv ω) ∧
    S.env P k₁ R (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.env P (k₁ + v₁) R ω) ∧
    S.unionEnv P k₁ y₁ R (tripleShift (S.J.site v₁) ω) =
      R418.envAct (S.J.site v₁) (S.unionEnv P (k₁ + v₁) (y₁ + v₁) R ω) ∧
    (tripleShift (S.J.site v₁) ω ∈ S.goodEvent P k₁ R ↔ ω ∈ S.goodEvent P (k₁ + v₁) R) ∧
    S.path P k₁ R (tripleShift (S.J.site v₁) ω) = (fun n => S.path P (k₁ + v₁) R ω n - S.J.site v₁) ∧
    S.label P k₁ R (tripleShift (S.J.site v₁) ω) = S.label P (k₁ + v₁) R ω

theorem mem_segEdges_sub (π : ℕ → ℤ × ℤ) (z : ℤ × ℤ) (i : ℕ) (e : Edge) :
    e ∈ segEdges (fun n => π n - z) i ↔ Bridge.edgeShift z e ∈ segEdges π i := by
  unfold segEdges
  simp only [mem_ofPred_eq]
  exact exists_congr fun n => and_congr Iff.rfl (coe_edgeShift_eq_iff z e _ _).symm

theorem nearRaise_tripleShift {S : PertSetup μ D₀} {P : Measure Config} (h09 : TripleIdentities S P)
    (R₀ R : ℕ) (k₁ v₁ : ℤ) (ω : TripleConfig) :
    S.nearRaise P R₀ k₁ R (tripleShift (S.J.site v₁) ω) ↔ S.nearRaise P R₀ (k₁ + v₁) R ω := by
  obtain ⟨hξ, -, -, -, -, hpath, -⟩ := h09 v₁ k₁ 0 R ω
  have hup : upperArm (S.path P k₁ R (tripleShift (S.J.site v₁) ω)) =
      fun n => upperArm (S.path P (k₁ + v₁) R ω) n - S.J.site v₁ := by
    funext n; rw [hpath]; rfl
  unfold PertSetup.nearRaise
  rw [hup]
  constructor
  · rintro ⟨e, he, hx⟩
    exact ⟨_, (mem_segEdges_sub _ _ _ _).1 he, (hξ e).1 hx⟩
  · rintro ⟨e, he, hx⟩
    refine ⟨Bridge.edgeShift (-(S.J.site v₁)) e, ?_, ?_⟩
    · rw [mem_segEdges_sub]
      have : Bridge.edgeShift (S.J.site v₁) (Bridge.edgeShift (-(S.J.site v₁)) e) = e := by
        rw [← Equiv.Perm.mul_apply, ← Bridge.edgeShift_add, add_neg_cancel, Bridge.edgeShift_zero]
        rfl
      rw [this]; exact he
    · rw [hξ]
      have : Bridge.edgeShift (S.J.site v₁) (Bridge.edgeShift (-(S.J.site v₁)) e) = e := by
        rw [← Equiv.Perm.mul_apply, ← Bridge.edgeShift_add, add_neg_cancel, Bridge.edgeShift_zero]
        rfl
      rw [this]; exact hx

theorem gain_tripleShift {S : PertSetup μ D₀} {P : Measure Config} (h09 : TripleIdentities S P)
    (R : ℕ) (k₁ v₁ : ℤ) (ω : TripleConfig) :
    S.gain P k₁ R (tripleShift (S.J.site v₁) ω) = S.gain P (k₁ + v₁) R ω := by
  obtain ⟨-, hbase, henv, -, -, hpath, -⟩ := h09 v₁ k₁ 0 R ω
  have hup : upperArm (S.path P k₁ R (tripleShift (S.J.site v₁) ω)) =
      fun n => upperArm (S.path P (k₁ + v₁) R ω) n - S.J.site v₁ := by
    funext n; rw [hpath]; rfl
  unfold PertSetup.gain
  rw [hup]
  refine finsum_mem_eq_of_bijOn (Bridge.edgeShift (S.J.site v₁)) ?_ ?_
  · refine ⟨fun e he => (mem_segEdges_sub _ _ _ _).1 he, (Bridge.edgeShift (S.J.site v₁)).injective.injOn,
      fun y hy => ⟨(Bridge.edgeShift (S.J.site v₁)).symm y, ?_, by simp⟩⟩
    rw [mem_segEdges_sub]; simpa using hy
  · intro e _
    rw [henv, hbase, envAct_apply, envAct_apply]

theorem baseMark_tripleShift {S : PertSetup μ D₀} {P : Measure Config} (hS : IsCanonicalData P μ D₀ S.D)
    (h09 : TripleIdentities S P) (R₀ R : ℕ) (M K : ℝ) (k₁ v₁ : ℤ) (ω : TripleConfig) :
    tripleShift (S.J.site v₁) ω ∈ baseMark S P R₀ R M K k₁ ↔ ω ∈ baseMark S P R₀ R M K (k₁ + v₁) := by
  obtain ⟨-, hbase, -, -, hgood, -, -⟩ := h09 v₁ k₁ 0 R ω
  unfold baseMark PertSetup.gainMark
  simp only [mem_ofPred_eq]
  rw [hgood, nearRaise_tripleShift h09, gain_tripleShift h09, hbase, S.J.site_add,
    tildeR_shift hS S.J (S.J.site k₁) (S.J.site v₁) K (baseEnv ω)]

end AhlbergHoffman.Bigeo.Part2
