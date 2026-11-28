/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# Finite Busemann envelope estimates

The upper comparison for a ray between two ends in a finite circularly ordered family.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartA

theorem isBusemann_antisymm {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B) (x y : ℤ × ℤ) :
    B y x = -B x y := by
  have hxx := R418.isBusemann_add hB x x x
  have hxy := R418.isBusemann_add hB x y x
  have hself : B x x = 0 := by linarith
  linarith

/-- The upper estimate in the finite envelope comparison. -/
theorem busemann_between_upper {ω : Config} (hω : IsMetricConfig ω)
    (S : Finset (Plane →L[ℝ] ℝ)) (h : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ)
    (hh : ∀ s ∈ S, h s ∈ rays ω (h s 0))
    (B : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : ∀ s ∈ S, IsBusemann ω (h s) (B s))
    {a b : Plane →L[ℝ] ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hout : ∀ s ∈ S, s ≠ a → s ≠ b → EndsCCW (h b) (h s) (h a))
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0)) (hbetween : EndsCCW (h a) g (h b))
    {Bg : ℤ × ℤ → ℤ × ℤ → ℝ} (hBg : IsBusemann ω g Bg) (x y : ℤ × ℤ) :
    Bg x y ≤ max (B a x y) (B b x y) +
      ((passageTime ω x y : ℝ) - S.sup' ⟨a, ha⟩ (fun s => B s x y)) := by
  let M : ℝ := max (B a x y) (B b x y)
  let T : ℝ := (passageTime ω x y : ℝ)
  let U : ℝ := S.sup' ⟨a, ha⟩ (fun s => B s x y)
  change Bg x y ≤ M + (T - U)
  have hT : ∀ s ∈ S, B s x y ≤ T := by
    intro s hs
    have habs := R418.isBusemann_abs_le (hB s hs) x y
    exact (abs_le.mp (by simpa [T] using habs)).2
  have hU : U ≤ T := by
    dsimp [U]
    exact Finset.sup'_le ⟨a, ha⟩ (fun s => B s x y) hT
  have hM_U : M ≤ U := by
    dsimp [M, U]
    exact max_le (Finset.le_sup' (fun s => B s x y) ha)
      (Finset.le_sup' (fun s => B s x y) hb)
  by_cases hBgM : Bg x y ≤ M
  · exact hBgM.trans (le_add_of_nonneg_right (sub_nonneg.mpr hU))
  · have hMBg : M < Bg x y := lt_of_not_ge hBgM
    have hvals : ∀ s ∈ S, B s x y ≤ M := by
      intro s hs
      by_cases hsa : s = a
      · subst s
        exact le_max_left _ _
      by_cases hsb : s = b
      · subst s
        exact le_max_right _ _
      · by_contra hsM
        have hMs : M < B s x y := lt_of_not_ge hsM
        have hbelow : M < min (Bg x y) (B s x y) := lt_min hMBg hMs
        obtain ⟨c, hMc, hc⟩ := exists_between hbelow
        let r : Fin 4 → ℕ → ℤ × ℤ := fun i =>
          if i.val = 0 then h a else if i.val = 1 then g else if i.val = 2 then h b else h s
        let C : Fin 4 → ℤ × ℤ → ℤ × ℤ → ℝ := fun i =>
          if i.val = 0 then B a else if i.val = 1 then Bg else if i.val = 2 then B b else B s
        have hr : ∀ i, r i ∈ rays ω (r i 0) := by
          intro i
          fin_cases i
          · simpa [r] using hh a ha
          · simpa [r] using hg
          · simpa [r] using hh b hb
          · simpa [r] using hh s hs
        have hBa : IsBusemann ω (h a) (B a) := hB a ha
        have hBb : IsBusemann ω (h b) (B b) := hB b hb
        have hBs : IsBusemann ω (h s) (B s) := hB s hs
        have hC : ∀ i, IsBusemann ω (r i) (C i) := by
          intro i
          fin_cases i
          · simpa [r, C] using hBa
          · simpa [r, C] using hBg
          · simpa [r, C] using hBb
          · simpa [r, C] using hBs
        have h023 : EndsCCW (h a) (h b) (h s) := by
          simpa using (hout s hs hsa hsb).rotate.rotate
        have hnot := not_busemann_alternate hω (g := r) hr hbetween h023
          (B := C) hC x y c
        apply hnot
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact lt_of_le_of_lt (le_max_left _ _) hMc
        · exact lt_of_lt_of_le hc (min_le_left _ _)
        · exact lt_of_le_of_lt (le_max_right _ _) hMc
        · exact lt_of_lt_of_le hc (min_le_right _ _)
    have hUeq : U = M := by
      apply le_antisymm
      · dsimp [U]
        exact Finset.sup'_le ⟨a, ha⟩ (fun s => B s x y) hvals
      · exact hM_U
    have hBgT : Bg x y ≤ T := by
      have habs := R418.isBusemann_abs_le hBg x y
      exact (abs_le.mp (by simpa [T] using habs)).2
    rw [hUeq]
    linarith

end AhlbergHoffman.A2.PartA
