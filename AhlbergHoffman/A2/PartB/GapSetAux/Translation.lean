/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.EndOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Shape.RootsAux
public import AhlbergHoffman.R418.Trap.Shift

/-!
# Translation invariance of rooted end order
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.GapSetAux

/-- Recentring a configuration and all vertices by the same vector preserves ray membership. -/
theorem mem_rays_latticeShift_add {ω : Config} (z x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    g ∈ rays ω x ↔ (fun n => g n + z) ∈ rays (latticeShift (-z) ω) (x + z) := by
  rw [latticeShift_apply_eq_envAct]
  simpa [add_assoc] using
    (R418.Trap.mem_rays_envAct_iff (-z) ω (x + z) (fun n => g n + z)).symm

/-- The circular order of three rooted rays is unchanged when the environment and their common
root are translated together. -/
theorem endsCCW_latticeShift_add_iff {ω : Config} (z x : ℤ × ℤ)
    (hω : IsMetricConfig ω) (hω' : IsMetricConfig (latticeShift (-z) ω))
    {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : g₁ ∈ rays ω x) (h₂ : g₂ ∈ rays ω x) (h₃ : g₃ ∈ rays ω x) :
    EndsCCW g₁ g₂ g₃ ↔ EndsCCW (fun n => g₁ n + z) (fun n => g₂ n + z) (fun n => g₃ n + z) := by
  have h₁' := (mem_rays_latticeShift_add z x g₁).mp h₁
  have h₂' := (mem_rays_latticeShift_add z x g₂).mp h₂
  have h₃' := (mem_rays_latticeShift_add z x g₃).mp h₃
  have htree :
      AhlbergHoffman.Planar.TreeSBtw
          (fun n => g₁ n + z) (fun n => g₂ n + z) (fun n => g₃ n + z) ↔
        AhlbergHoffman.Planar.TreeSBtw g₁ g₂ g₃ := by
    simp only [AhlbergHoffman.Planar.TreeSBtw,
      AhlbergHoffman.Planar.rayCode_add]
  constructor
  · intro h
    obtain ⟨hne₁₂, hne₂₃, hne₁₃⟩ := AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne h
    have hne₁₂' : (fun n => g₁ n + z) ≠ (fun n => g₂ n + z) := by
      intro he
      apply hne₁₂
      funext n
      exact add_right_cancel (congrFun he n)
    have hne₂₃' : (fun n => g₂ n + z) ≠ (fun n => g₃ n + z) := by
      intro he
      apply hne₂₃
      funext n
      exact add_right_cancel (congrFun he n)
    have hne₁₃' : (fun n => g₁ n + z) ≠ (fun n => g₃ n + z) := by
      intro he
      apply hne₁₃
      funext n
      exact add_right_cancel (congrFun he n)
    exact (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω' h₁' h₂' h₃'
      hne₁₂' hne₂₃' hne₁₃').2 (htree.mpr
        ((AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω h₁ h₂ h₃
          hne₁₂ hne₂₃ hne₁₃).1 h))
  · intro h
    obtain ⟨hne₁₂, hne₂₃, hne₁₃⟩ :=
      AhlbergHoffman.A2.PartA.endsCCW_pairwise_ne h
    have hne₁₂' : g₁ ≠ g₂ := by
      intro he
      apply hne₁₂
      funext n
      simp [he]
    have hne₂₃' : g₂ ≠ g₃ := by
      intro he
      apply hne₂₃
      funext n
      simp [he]
    have hne₁₃' : g₁ ≠ g₃ := by
      intro he
      apply hne₁₃
      funext n
      simp [he]
    exact (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω h₁ h₂ h₃
      hne₁₂' hne₂₃' hne₁₃').2 (htree.mp
        ((AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw hω' h₁' h₂' h₃'
          hne₁₂ hne₂₃ hne₁₃).1 h))

end AhlbergHoffman.A2.PartB.GapSetAux
