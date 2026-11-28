/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selecting strictly ordered points in weakly ordered compact intervals
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartA

theorem exists_selected_points_of_ordered_compact_sets {S T U : Set ℝ}
    (hSc : IsCompact S) (hTc : IsCompact T) (hUc : IsCompact U)
    (hS : IsConnected S) (hT : IsConnected T) (hU : IsConnected U)
    (hST : ∀ s ∈ S, ∀ t ∈ T, s ≤ t)
    (hTU : ∀ t ∈ T, ∀ u ∈ U, t ≤ u)
    (hSTsingle : ∀ x, ¬(S = {x} ∧ T = {x}))
    (hTUsingle : ∀ x, ¬(T = {x} ∧ U = {x})) :
    ∃ s ∈ S, ∃ t ∈ T, ∃ u ∈ U, s < t ∧ t < u ∧
      (S = {s} ∨ s ∉ T ∧ s ∉ U) ∧ (T = {t} ∨ t ∉ U) := by
  obtain ⟨l₁, hl₁, hlo₁⟩ := hSc.exists_isLeast hS.1
  obtain ⟨r₁, hr₁, hhi₁⟩ := hSc.exists_isGreatest hS.1
  obtain ⟨l₂, hl₂, hlo₂⟩ := hTc.exists_isLeast hT.1
  obtain ⟨r₂, hr₂, hhi₂⟩ := hTc.exists_isGreatest hT.1
  obtain ⟨l₃, hl₃, hlo₃⟩ := hUc.exists_isLeast hU.1
  obtain ⟨r₃, hr₃, hhi₃⟩ := hUc.exists_isGreatest hU.1
  have h₁ : l₁ ≤ r₁ := hlo₁ hr₁
  have h₂ : l₂ ≤ r₂ := hlo₂ hr₂
  have h₃ : l₃ ≤ r₃ := hlo₃ hr₃
  have h₁₂ : r₁ ≤ l₂ := hST r₁ hr₁ l₂ hl₂
  have h₂₃ : r₂ ≤ l₃ := hTU r₂ hr₂ l₃ hl₃
  let s := (l₁ + r₁) / 2
  let t := (l₂ + r₂) / 2
  let u := (l₃ + r₃) / 2
  have hs : s ∈ S := hS.2.Icc_subset hl₁ hr₁ ⟨by dsimp only [s]; linarith,
    by dsimp only [s]; linarith⟩
  have ht : t ∈ T := hT.2.Icc_subset hl₂ hr₂ ⟨by dsimp only [t]; linarith,
    by dsimp only [t]; linarith⟩
  have hu : u ∈ U := hU.2.Icc_subset hl₃ hr₃ ⟨by dsimp only [u]; linarith,
    by dsimp only [u]; linarith⟩
  have hslo := hlo₁ hs
  have hshi := hhi₁ hs
  have htlo := hlo₂ ht
  have hthi := hhi₂ ht
  have hulo := hlo₃ hu
  have huhi := hhi₃ hu
  have hsingle {A : Set ℝ} {l r : ℝ}
      (hlo : ∀ x ∈ A, l ≤ x) (hhi : ∀ x ∈ A, x ≤ r)
      (hl : l ∈ A) (he : l = r) : A = {(l + r) / 2} := by
    have hm : (l + r) / 2 = l := by rw [← he]; ring
    rw [hm]
    ext x
    constructor
    · intro hx
      exact le_antisymm (by simpa only [← he] using hhi x hx) (hlo x hx)
    · rintro rfl
      exact hl
  have hst : s < t := by
    by_contra h
    have he₁ : l₁ = r₁ := by dsimp only [s, t] at *; linarith
    have he₂ : l₂ = r₂ := by dsimp only [s, t] at *; linarith
    have hst : s = t := by linarith
    apply hSTsingle s
    exact ⟨hsingle hlo₁ hhi₁ hl₁ he₁, hst ▸ hsingle hlo₂ hhi₂ hl₂ he₂⟩
  have htu : t < u := by
    by_contra h
    have he₂ : l₂ = r₂ := by dsimp only [t, u] at *; linarith
    have he₃ : l₃ = r₃ := by dsimp only [t, u] at *; linarith
    have htu : t = u := by linarith
    apply hTUsingle t
    exact ⟨hsingle hlo₂ hhi₂ hl₂ he₂, htu ▸ hsingle hlo₃ hhi₃ hl₃ he₃⟩
  refine ⟨s, hs, t, ht, u, hu, hst, htu, ?_, ?_⟩
  · by_cases he : l₁ = r₁
    · exact Or.inl (hsingle hlo₁ hhi₁ hl₁ he)
    · have hsr : s < r₁ := by dsimp only [s]; rcases lt_of_le_of_ne h₁ he with h; linarith
      right
      constructor
      · intro hsT
        have := hlo₂ hsT
        linarith
      · intro hsU
        have := hlo₃ hsU
        linarith
  · by_cases he : l₂ = r₂
    · exact Or.inl (hsingle hlo₂ hhi₂ hl₂ he)
    · have htr : t < r₂ := by dsimp only [t]; rcases lt_of_le_of_ne h₂ he with h; linarith
      right
      intro htU
      have := hlo₃ htU
      linarith

end AhlbergHoffman.A2.PartA
