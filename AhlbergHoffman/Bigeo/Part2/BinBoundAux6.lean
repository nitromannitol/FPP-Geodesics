/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux5

/-!
# Helpers for the expected edge–label multiplicity: the bigeodesic through a raised edge, re-indexed at its endpoint
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem segEdges_one_eq (π : ℕ → ℤ × ℤ) (e : Edge) (he : (e : Sym2 (ℤ × ℤ)) = s(π 0, π 1)) :
    segEdges π 1 = {e} := by
  ext e'
  simp only [segEdges, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    have : n = 0 := by omega
    subst this
    exact Subtype.ext (h.trans he.symm)
  · rintro rfl
    exact ⟨0, by omega, he⟩

theorem segEdges_zero (π : ℕ → ℤ × ℤ) : segEdges π 0 = ∅ := by
  ext e; simp [segEdges]

theorem reindexed_bigeodesic
    {Y X : Config} {J : Chart μ D₀} {α β : Plane →L[ℝ] ℝ} {k k' : ℤ × ℤ} {e1 : Edge}
    (he1 : (e1 : Sym2 (ℤ × ℤ)) = s(k, k')) {R : ℕ} (hkk' : ‖k' - k‖ ≤ (R : ℝ)) {H b : ℝ}
    (hconf : Confined J Y k H)
    (hlab : ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic Y g →
      ∃ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo Y (upperArm g) ρ ∧ BusemannLinearTo Y (lowerArm g) (-ρ))
    (hgain : b ≤ (Y e1 : ℝ) - X e1)
    (hex : ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic Y g ∧ Traverses g e1 ∧
      ∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm g) ρ) :
    ∃ p : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic Y p ∧ p 0 = k ∧
        (∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm p) ρ) ∧
        (∀ n : ℕ, toPlane (upperArm p n) ∈ upperCone J k H) ∧
        (∀ n : ℕ, toPlane (lowerArm p n) ∈ lowerCone J k H) ∧
        ∃ i j : ℕ, (∀ n ≤ i, ‖upperArm p n - k‖ ≤ R) ∧ (∀ n ≤ j, ‖lowerArm p n - k‖ ≤ R) ∧
          b ≤ ∑ᶠ e ∈ segEdges (upperArm p) i ∪ segEdges (lowerArm p) j, ((Y e : ℝ) - X e) := by
  obtain ⟨g, hinj, hbg, ⟨n0, hn0⟩, ρ, hρ, hblt⟩ := hex
  rw [he1] at hn0
  have key : ∀ p : ℤ → ℤ × ℤ, Function.Injective p → IsBigeodesic Y p → p 0 = k →
      (p 1 = k' ∨ p (-1) = k') →
      (∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm p) ρ) →
      ∃ p : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic Y p ∧ p 0 = k ∧
        (∃ ρ ∈ J.openBin α β, BusemannLinearTo Y (upperArm p) ρ) ∧
        (∀ n : ℕ, toPlane (upperArm p n) ∈ upperCone J k H) ∧
        (∀ n : ℕ, toPlane (lowerArm p n) ∈ lowerCone J k H) ∧
        ∃ i j : ℕ, (∀ n ≤ i, ‖upperArm p n - k‖ ≤ R) ∧ (∀ n ≤ j, ‖lowerArm p n - k‖ ≤ R) ∧
          b ≤ ∑ᶠ e ∈ segEdges (upperArm p) i ∪ segEdges (lowerArm p) j, ((Y e : ℝ) - X e) := by
    intro p hpi hpb hp0 hor ⟨ρ, hρ, hbl⟩
    refine ⟨p, hpi, hpb, hp0, ⟨ρ, hρ, hbl⟩, ?_, ?_, ?_⟩
    · have hray : upperArm p ∈ rays Y k := by
        have := upperArm_mem_rays hpb; rwa [hp0] at this
      exact hconf.1 _ hray ⟨injective_upperArm hpi, isRay_upperArm hpb, ρ, hρ.1, hbl⟩
    · have hray : lowerArm p ∈ rays Y k := by
        have := lowerArm_mem_rays hpb; rwa [hp0] at this
      obtain ⟨ρ', hu, hl⟩ := hlab p hpi hpb
      have hρρ' : ρ = ρ' := by
        have h1 := ((busemannLinearTo_iff_labelOf (isRay_upperArm hpb)).1 hbl).1
        have h2 := ((busemannLinearTo_iff_labelOf (isRay_upperArm hpb)).1 hu).1
        rw [h1, h2]
      subst hρρ'
      exact hconf.2 _ hray ⟨injective_lowerArm hpi, isRay_lowerArm hpb, ρ, hρ.1, hl⟩
    · have hn1 : ‖k' - k‖ ≤ R := hkk'
      rcases hor with h | h
      · refine ⟨1, 0, ?_, ?_, ?_⟩
        · intro n hn
          interval_cases n
          · simp [upperArm, hp0]
          · simpa [upperArm, h] using hn1
        · intro n hn
          interval_cases n
          simp [lowerArm, hp0]
        · have : segEdges (upperArm p) 1 = {e1} :=
            segEdges_one_eq _ e1 (by simpa [upperArm, hp0, h] using he1)
          rw [this, segEdges_zero, union_empty, finsum_mem_singleton]
          exact hgain
      · refine ⟨0, 1, ?_, ?_, ?_⟩
        · intro n hn
          interval_cases n
          simp [upperArm, hp0]
        · intro n hn
          interval_cases n
          · simp [lowerArm, hp0]
          · simpa [lowerArm, h] using hn1
        · have : segEdges (lowerArm p) 1 = {e1} :=
            segEdges_one_eq _ e1 (by simpa [lowerArm, hp0, h] using he1)
          rw [this, segEdges_zero, empty_union, finsum_mem_singleton]
          exact hgain
  rcases Sym2.eq_iff.1 hn0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- forward orientation: `g n0 = k`, `g (n0 + 1) = k'`
    refine key (fun n => g (n + n0)) (injective_shift hinj n0) (isBigeodesic_shift hbg n0)
      (by simpa using h1.symm) (Or.inl (by simp [add_comm, h2.symm]))
      ⟨ρ, hρ, (blt_upperArm_shift_iff n0).2 hblt⟩
  · -- backward orientation: `g (n0 + 1) = k`, `g n0 = k'`
    refine key (fun n => g (n + (n0 + 1))) (injective_shift hinj (n0 + 1))
      (isBigeodesic_shift hbg (n0 + 1)) (by simpa using h1.symm)
      (Or.inr (by simp [add_comm, h2.symm])) ⟨ρ, hρ, (blt_upperArm_shift_iff (n0 + 1)).2 hblt⟩

end AhlbergHoffman.Bigeo.Part2
