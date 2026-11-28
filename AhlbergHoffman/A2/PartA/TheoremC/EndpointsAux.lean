/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.TheoremC.BasicAux

/-!
# Gap dichotomy: exclusion of the endpoint slopes

On the two fixed-slope uniqueness events, no interior ray is linear to either endpoint slope.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

theorem theoremC_ae_exclude_endpoint_slopes
    (P : Measure Config) {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (huniqueA : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
      BusemannLinearTo ω g a → g = Ga ω v)
    (huniqueB : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v,
      BusemannLinearTo ω g b → g = Gb ω v) :
    ∀ᵐ ω ∂P, ∀ g : ℕ → ℤ × ℤ, theoremCInterior Ga Gb ω g →
      ¬ BusemannLinearTo ω g a ∧ ¬ BusemannLinearTo ω g b := by
  filter_upwards [huniqueA, huniqueB] with ω hA hB g hg
  obtain ⟨hr, he⟩ := hg
  have hne := endsCCW_pairwise_ne he
  exact ⟨fun h => hne.1 (hA _ g hr h).symm, fun h => hne.2.1 (hB _ g hr h)⟩

end AhlbergHoffman.A2.PartA
