/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B09SideA
public import AhlbergHoffman.A2.PartB.GapSetAux.B09SideB

/-!
# Inward cofinality: assembly from the almost sure ingredients
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.B09

theorem ae_cofinal_of_ingredients (P : Measure Config)
    {Ga Gb FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hmetric : ∀ᵐ ω ∂P, IsMetricConfig ω)
    (hA22 : ∀ ω : Config, IsMetricConfig ω → ∀ {g₁ g₂ g₃ : ℕ → ℤ × ℤ},
      g₁ ∈ rays ω (g₁ 0) → g₂ ∈ rays ω (g₂ 0) → g₃ ∈ rays ω (g₃ 0) → ¬ Coalesce g₁ g₂ →
        ¬ Coalesce g₂ g₃ → ¬ Coalesce g₁ g₃ → EndsCCW g₁ g₂ g₃ ∨ EndsCCW g₁ g₃ g₂)
    (hLr : ∀ᵐ ω ∂P, ∀ y, Ga ω y ∈ rays ω y)
    (hHr : ∀ᵐ ω ∂P, ∀ y, Gb ω y ∈ rays ω y)
    (hUr : ∀ᵐ ω ∂P, ∀ y, FU ω y ∈ rays ω y)
    (hEr : ∀ᵐ ω ∂P, ∀ y, FE ω y ∈ rays ω y)
    (hLco : ∀ᵐ ω ∂P, ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hHco : ∀ᵐ ω ∂P, ∀ x y, Coalesce (Gb ω x) (Gb ω y))
    (hLUE : ∀ᵐ ω ∂P, ∀ y, EndsCCW (Ga ω y) (FU ω y) (FE ω y))
    (hLHU : ∀ᵐ ω ∂P, ∀ y, EndsCCW (Ga ω y) (Gb ω y) (FU ω y) ∨ Gb ω y = FU ω y)
    (hB3 : ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (Ga ω v) m → ¬ AgreeUpTo h (FU ω v) m → ¬ AgreeUpTo h (FE ω v) m →
      EndsIcc (Ga ω v) (FU ω v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE ω v) h' h) →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) h k)
    (hB2 : ∀ᵐ ω ∂P, ∀ (v x : ℤ × ℤ) (m : ℕ) (h : ℕ → ℤ × ℤ), h ∈ rays ω v →
      ¬ AgreeUpTo h (Ga ω v) m → ¬ AgreeUpTo h (FU ω v) m → ¬ AgreeUpTo h (FE ω v) m →
      EndsIcc (Ga ω v) (FU ω v) h →
      (∀ h' ∈ rays ω v, AgreeUpTo h' h m → h' = h ∨ EndsCCW (FE ω v) h h') →
      ∀ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x h k →
        Coalesce k h ∨ Coalesce k (FE ω v) ∨ EndsCCW (FE ω v) k h)
    (hB8 : ∀ᵐ ω ∂P, (∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) →
      ∀ (x : ℤ × ℤ) (m : ℕ),
        (∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Ga ω x) m) ∧
        ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) ∧ AgreeUpTo g (Gb ω x) m) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (gs : ℕ → ℕ → ℤ × ℤ),
      (∀ n, gs n ∈ rays ω x ∧ EndsCCW (Ga ω x) (gs n) (Gb ω x)) →
      ∀ g' : ℕ → ℤ × ℤ, g' ∈ rays ω (g' 0) → EndsCCW (Ga ω (g' 0)) g' (Gb ω (g' 0)) →
        (Tendsto gs atTop (𝓝 (Ga ω x)) → ∀ᶠ n in atTop, EndsCCW (Ga ω x) (gs n) g') ∧
        (Tendsto gs atTop (𝓝 (Gb ω x)) → ∀ᶠ n in atTop, EndsCCW g' (gs n) (Gb ω x)) := by
  filter_upwards [hmetric, hLr, hHr, hUr, hEr, hLco, hHco, hLUE, hLHU, hB3, hB2, hB8] with
    ω hω h1 h2 h3 h4 h5 h6 h7 h8 hb3 hb2 hb8
  intro x gs hgs g' hg' hg'i
  let gd : GapData ω := ⟨fun y => Ga ω y, fun y => Gb ω y, fun y => FU ω y, fun y => FE ω y,
    h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hex : ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) :=
    ⟨g' 0, g', hg', hg'i⟩
  have h8' := hb8 hex
  refine ⟨fun hlim => ?_, fun hlim => ?_⟩
  · exact sideA hω gd (hA22 ω hω) hb3
      (fun v m _ => (h8' v m).1) hgs hg' hg'i hlim
  · exact sideB hω gd (hA22 ω hω) hb2
      (fun v m _ => (h8' v m).2) hgs hg' hg'i hlim

end AhlbergHoffman.A2.PartB.B09
