/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.Infra.Planar.TreeOrder

/-!
# Sectors of ends and suffixes of class rays; the closed sector region

Pathwise steps for the late-witness lemma.
The sector in the late-witness lemma is an interval of global ends. Coalescence transfers this
sector between roots, and taking a suffix preserves it. Class membership uses
tail closure, whereas the property uses tail invariance on actual rays.

`InSector L U` is the closed sector region of two lattice rays `L`, `U` from a common root: their
vertices and the vertices to the right of the line `lineOfRays L U` (the ray `L` traversed from its
far end back to the fork, followed by `U`). For rays in the strict end order `EndsCCW L g U` and
disjoint from `L` and `U`, the right side is the side of `g`
(`Late.endsCCW_iff_isRightOf_of_disjoint`).
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

theorem coalesce_suffix (g : ℕ → ℤ × ℤ) (i : ℕ) :
    Coalesce g (fun k => g (i + k)) :=
  ⟨i, 0, fun k => by rw [Nat.zero_add]⟩

/-- Changing any of the three representatives preserves a closed interval of ends. -/
theorem endsIcc_congr_coalesce {L U g L' U' g' : ℕ → ℤ × ℤ}
    (hL : Coalesce L L') (hU : Coalesce U U') (hg : Coalesce g g') :
    EndsIcc L U g ↔ EndsIcc L' U' g' := by
  have forward : ∀ {L U g L' U' g' : ℕ → ℤ × ℤ},
      Coalesce L L' → Coalesce U U' → Coalesce g g' →
      EndsIcc L U g → EndsIcc L' U' g' := by
    intro L U g L' U' g' hL hU hg h
    rcases h with h | h | h
    · exact Or.inl (PartA.coalesce_trans (PartA.coalesce_symmetric hg)
        (PartA.coalesce_trans h hL))
    · exact Or.inr (Or.inl (PartA.coalesce_trans (PartA.coalesce_symmetric hg)
        (PartA.coalesce_trans h hU)))
    · have h₁ := (PartA.endsCCW_congr_coalesce_aux hL).mp h
      have h₂ := (PartA.endsCCW_congr_coalesce_aux hg).mp h₁.rotate
      have h₃ := (PartA.endsCCW_congr_coalesce_aux hU).mp h₂.rotate
      exact Or.inr (Or.inr h₃.rotate)
  exact ⟨forward hL hU hg, forward (PartA.coalesce_symmetric hL)
    (PartA.coalesce_symmetric hU) (PartA.coalesce_symmetric hg)⟩

/-- For two coalescing reference families, the sector is independent of the reference root. -/
theorem endsIcc_at_root {L U : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hL : ∀ x y, Coalesce (L x) (L y))
    (hU : ∀ x y, Coalesce (U x) (U y))
    {g : ℕ → ℤ × ℤ} (hg : EndsIcc (L (g 0)) (U (g 0)) g)
    (x : ℤ × ℤ) : EndsIcc (L x) (U x) g :=
  (endsIcc_congr_coalesce (hL (g 0) x) (hU (g 0) x)
    ⟨0, 0, fun _ => rfl⟩).mp hg

/-- A suffix is still a class ray with the prescribed property. -/
theorem suffix_mem_class_property {ω : Config}
    {C Pr : Set (ℕ → ℤ × ℤ)}
    (hCtail : ∀ g ∈ C, ∀ i, (fun k => g (i + k)) ∈ C)
    (hPr : ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) →
      g' ∈ rays ω (g' 0) → Coalesce g g' → (g ∈ Pr ↔ g' ∈ Pr))
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω (g 0)) (hgC : g ∈ C)
    (hgP : g ∈ Pr) (i : ℕ) :
    (fun k => g (i + k)) ∈ C ∧ (fun k => g (i + k)) ∈ Pr := by
  have hs : (fun k => g (i + k)) ∈ rays ω ((fun k => g (i + k)) 0) := by
    simpa only [Nat.add_zero] using R418.Trap.mem_rays_suffix hg i
  exact ⟨hCtail g hgC i, (hPr g _ hg hs (coalesce_suffix g i)).mp hgP⟩

/-- The closed sector region of two rays `L`, `U` from a common root. -/
def InSector (L U : ℕ → ℤ × ℤ) (z : ℤ × ℤ) : Prop :=
  z ∈ Set.range L ∨ z ∈ Set.range U ∨ Planar.IsRightOf (Planar.lineOfRays L U) z

end AhlbergHoffman.A2.PartB.Late
