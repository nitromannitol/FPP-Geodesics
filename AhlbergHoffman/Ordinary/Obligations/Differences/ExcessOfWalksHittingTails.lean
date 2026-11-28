/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Differences.ExcessOfWalksHittingTailsAuxGeometry

/-!
# Cancellation at the hit vertex

Source: Part I, Section 7 ("Cancellation at h and (W) give Δ_z(p,0) ≥ T(w,h) - T(0,h) - T(p,w) ≥ λ T(w,0) - C_λ - T(p,w)").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Cancellation at the hit vertex** (Part I, Section 7). Let every walk from `p` to `z` visit one of the tail
vertices `t i k` (`i < 2`), let `s i` be sites and `λ`, `C i` constants such that the wall bound
`λ T(s_i, 0) - C_i ≤ T(s_i, t_i k) - T(0, t_i k)` holds for all `k`. Then the excess of passage from `p` to `z` through
`0` is at most `max_i (T(p,0) - λ T(s_i,0) + C_i + T(p, s_i))`. -/
theorem passExcess_le_of_forall_walk_mem_tails (ω : Config) (t : Fin 2 → ℕ → ℤ × ℤ) (p z : ℤ × ℤ)
    (hhit : ∀ W : grid.Walk p z, ∃ i k, t i k ∈ W.support) (s : Fin 2 → ℤ × ℤ) (lam : ℝ) (C : Fin 2 → ℝ)
    (hW : ∀ i k, lam * passageTime ω (s i) 0 - C i ≤
      (passageTime ω (s i) (t i k) : ℝ) - passageTime ω 0 (t i k)) :
    passExcess ω 0 p z ≤
      max ((passageTime ω p 0 : ℝ) - lam * passageTime ω (s 0) 0 + C 0 + passageTime ω p (s 0))
        ((passageTime ω p 0 : ℝ) - lam * passageTime ω (s 1) 0 + C 1 + passageTime ω p (s 1)) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 2 → ℝ, ∀ i, f i =
      lam * passageTime ω (s i) 0 - C i - passageTime ω p (s i) := ⟨_, fun _ => rfl⟩
  have hmin : ∀ i, min (f 0) (f 1) ≤ f i := by
    intro i
    fin_cases i
    exacts [min_le_left _ _, min_le_right _ _]
  have hbound : (passageTime ω 0 z : ℝ) + min (f 0) (f 1) ≤ passageTime ω p z := by
    refine ExcessOfWalksHittingTailsAux.le_passageTime_of_forall_walk ω p z _ fun W => ?_
    obtain ⟨i, k, hk⟩ := hhit W
    have h1 : (passageTime ω p (t i k) : ℝ) + passageTime ω (t i k) z ≤ walkCost ω W := by
      exact_mod_cast ExcessOfWalksHittingTailsAux.passageTime_add_le_walkCost_of_mem_support ω W hk
    have h2 : (passageTime ω 0 z : ℝ) ≤ passageTime ω 0 (t i k) + passageTime ω (t i k) z := by
      exact_mod_cast Shape.passageTime_triangle ω 0 (t i k) z
    have h3 : (passageTime ω (s i) (t i k) : ℝ) ≤
        passageTime ω (s i) p + passageTime ω p (t i k) := by
      exact_mod_cast Shape.passageTime_triangle ω (s i) p (t i k)
    have h4 := hW i k
    have h5 := hmin i
    rw [hf i] at h5
    rw [Shape.passageTime_symm ω (s i) p] at h3
    linarith
  unfold passExcess
  rcases min_choice (f 0) (f 1) with hm | hm
  · rw [hm, hf 0] at hbound
    exact le_max_of_le_left (by linarith)
  · rw [hm, hf 1] at hbound
    exact le_max_of_le_right (by linarith)

end AhlbergHoffman.Ordinary
