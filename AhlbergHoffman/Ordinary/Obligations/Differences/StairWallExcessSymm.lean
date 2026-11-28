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
public import AhlbergHoffman.Ordinary.Core.Staircase
public import AhlbergHoffman.Ordinary.Obligations.Differences.LatticeSymmetryPassageTime
public import AhlbergHoffman.Ordinary.Obligations.Differences.StairWallExcess

/-!
# The wall estimate in every lattice frame

Source: Part I, Section 7 ("After a signed permutation write a prescribed rational direction as that of q = (a,b), a ≥ 1, 0 ≤ b ≤ a"), Part I, Section 7 (countable closure).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The wall estimate in every lattice frame** (Part I, Section 7). Under the broader law, almost surely, for
every lattice symmetry `σ` (additive, preserving adjacency), every `q = (a, b)` with `0 ≤ b ≤ a` and every `λ < 1`,
the wall estimate (W) holds for the wall `n ↦ σ (stairVertex a b n)` with a finite constant. -/
theorem ae_forall_symm_stair_wall_excess_le (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ σ : ℤ × ℤ ≃+ ℤ × ℤ, (∀ x y, grid.Adj (σ x) (σ y) ↔ grid.Adj x y) →
      ∀ (a : ℕ+) (b : ℕ), b ≤ a → ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
        (passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b t)) : ℝ) -
            passageTime ω (σ (stairVertex a b 0)) (σ (stairVertex a b t)) ≤
          passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b 0)) ∧
        lam * passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b 0)) - C ≤
          (passageTime ω (σ (stairVertex a b s)) (σ (stairVertex a b t)) : ℝ) -
            passageTime ω (σ (stairVertex a b 0)) (σ (stairVertex a b t)) := by
  obtain ⟨F, hF, hiid⟩ := hP.exists_isIIDWeights
  -- a lattice automorphism is determined by its values on `(1, 0)` and `(0, 1)`, so there are countably many
  have hcount : Countable (ℤ × ℤ ≃+ ℤ × ℤ) := by
    refine (Function.Injective.countable
      (f := fun σ : ℤ × ℤ ≃+ ℤ × ℤ => ((σ (1, 0), σ (0, 1)) : (ℤ × ℤ) × (ℤ × ℤ))) ?_)
    intro σ τ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine AddEquiv.ext fun x => ?_
    have hx : x = x.1 • ((1 : ℤ), (0 : ℤ)) + x.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    rw [hx, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, h2]
  rw [ae_all_iff]
  intro σ
  rw [Filter.eventually_imp_distrib_left]
  intro hσ
  obtain ⟨φ, hφ, hφT⟩ := exists_measurePreserving_passageTime_eq_of_adj_iff P F hiid σ hσ
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
  rw [Filter.eventually_imp_distrib_left]
  intro hb
  filter_upwards [hφ.quasiMeasurePreserving.ae (ae_stair_wall_excess_le P hP μ hμ a b hb)] with ω hω
  intro lam hlam
  simpa only [hφT] using hω lam hlam

end AhlbergHoffman.Ordinary
