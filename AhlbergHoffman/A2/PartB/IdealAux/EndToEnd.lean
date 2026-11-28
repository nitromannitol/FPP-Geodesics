/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Assembly
public import AhlbergHoffman.A2.PartB.IdealAux.Covariance
public import AhlbergHoffman.A2.PartB.IdealAux.CompatAe
public import AhlbergHoffman.A2.PartB.IdealAux.BracketAe
public import AhlbergHoffman.A2.PartB.IdealAux.DirClass
public import AhlbergHoffman.A2.PartB.IdealAux.FavorAssembly
public import AhlbergHoffman.A2.PartB.IdealAux.Measurability
public import AhlbergHoffman.A2.PartB.GapSetAux.B08Core
public import AhlbergHoffman.A2.PartB.LateAux.Sector

/-!
# The ideal cut end to end, from its premises

The premises are stated as `RootedFacts` and `LateConfinedStmt`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.Ideal

/-- What is known about the rooted infimum family `G` once it is constructed. -/
def RootedFacts (P : Measure Config) (FL FU FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (𝒰 : Config → Set (ℕ → ℤ × ℤ)) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  Measurable G ∧
  (∀ᵐ ω ∂P, ∀ x z : ℤ × ℤ, G (latticeShift z ω) x = fun n => G ω (x + z) n - z) ∧
  (∀ᵐ ω ∂P, ∀ x,
    G ω x ∈ rays ω x ∧ EndsIcc (FL ω x) (FU ω x) (G ω x) ∧
    (∀ m, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (G ω x) m) ∧
    (∀ g ∈ 𝒰 ω, g 0 = x → G ω x = g ∨ EndsCCW (FE ω x) (G ω x) g) ∧
    ∀ h ∈ rays ω x, EndsIcc (FL ω x) (FU ω x) h →
      (∀ g ∈ 𝒰 ω, g 0 = x → h = g ∨ EndsCCW (FE ω x) h g) →
      h = G ω x ∨ EndsCCW (FE ω x) h (G ω x)) ∧
  (∀ᵐ ω ∂P, ∀ x i k, G ω (G ω x i) k = G ω x (i + k))

/-- The conclusion of the late-witness lemma with the extra clause that the witnesses stay in the closed sector. -/
def LateConfinedStmt (P : Measure Config) [IsProbabilityMeasure P]
    (FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  ∀ (C Pr : Config → Set (ℕ → ℤ × ℤ)),
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ C p.1} →
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ Pr p.1} →
    (∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ C (latticeShift z ω) ↔ (fun k => g k + z) ∈ C ω) →
    (∀ᵐ ω ∂P, ∀ z (g : ℕ → ℤ × ℤ), g ∈ Pr (latticeShift z ω) ↔ (fun k => g k + z) ∈ Pr ω) →
    (∀ᵐ ω ∂P, ∀ g ∈ C ω, ∀ i, (fun k => g (i + k)) ∈ C ω) →
    (∀ᵐ ω ∂P, ∀ g ∈ C ω, g ∈ rays ω (g 0) ∧ EndsIcc (FL ω (g 0)) (FU ω (g 0)) g) →
    (∀ᵐ ω ∂P, ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
      Coalesce g g' → (g ∈ Pr ω ↔ g' ∈ Pr ω)) →
    0 < P {ω | ∃ g ∈ C ω, g 0 = 0 ∧ g ∈ Pr ω} →
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
        ∀ i, AhlbergHoffman.A2.PartB.Late.InSector (FL ω x) (FU ω x) (g i)) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω x k ∧ EndsIcc (FL ω x) (FU ω x) g ∧
        (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
        ∀ i, AhlbergHoffman.A2.PartB.Late.InSector (FL ω x) (FU ω x) (g i)

theorem pos_measure_of_ae (P : Measure Config) [IsProbabilityMeasure P] {p : Config → Prop}
    (h : ∀ᵐ ω ∂P, p ω) : 0 < P {ω | p ω} := by
  by_contra hn
  have h0 : P {ω | p ω} = 0 := le_antisymm (not_lt.1 hn) bot_le
  have : ∀ᵐ ω ∂P, ¬ p ω := by
    rw [ae_iff]; simpa using h0
  obtain ⟨ω, h1, h2⟩ := (h.and this).exists
  exact h2 h1

end AhlbergHoffman.A2.PartB.Ideal
