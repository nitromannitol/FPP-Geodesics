/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Infimum.RoadPairs
public import AhlbergHoffman.Strict.Statements.ContractionProperty

/-! # Final contraction assembly

This proves the final approximation/quantifier assembly. Its construction
input is an explicit hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P10

variable (P : Measure Config) [IsProbabilityMeasure P] {μ : PlaneNorm}

/-- The construction input of the contraction, on the admissible class.
All geometry, meshes, thresholds and the doubled input cap precede the
universal input pair. Output radius-ten locality and physical covariance
are fields of the resulting `RoadPair`, rather than extra inferred facts. -/
def UniformRoadImprovement (f : FlatFace μ) (η : ℝ) : Prop :=
  ∃ D : ℕ+, ∃ g : RoadGeometry f,
    ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η ∧
    ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η ∧ (g.s : ℝ) < η ∧
    ∃ q N : ℕ+, ∃ C c₀ α κ : ℝ,
      0 < C ∧ 0 < c₀ ∧ α < 1 ∧ 0 ≤ κ ∧ κ < 1 / 2 ∧
      ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
        (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) • Roads.directionA g) ∧
        (∃ z : ℤ × ℤ, toPlane z = (n : ℝ) • Roads.directionB g) ∧
        (c₀ : EReal) ≤ roadInfimum P f g n ∧
        roadInfimum P f g n ≤ ((C * (n : ℝ) ^ α : ℝ) : EReal) ∧
        ∀ r : RoadPair P f g n, pairMean P f g n r ≤ 2 * C * (n : ℝ) ^ α →
          ∃ rOut : RoadPair P f g (D * n),
            pairMean P f g (D * n) rOut ≤ κ * pairMean P f g n r

/-- Conditional on the displayed nonnegativity and uniform physical
construction inputs. The latter is stronger than an infimum inequality;
no optimizer, off-progression finiteness, or package producer is assumed
to have been proved by this assembly theorem. -/
theorem contractionProperty_of_uniformRoadImprovement
    (hbelow : ∀ (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+),
      (0 : EReal) ≤ roadInfimum P f g n)
    (hconstruction : ∀ (f : FlatFace μ) (η : ℝ), 0 < η → UniformRoadImprovement P f η) :
    ContractionProperty P μ := by
  intro f η hη
  obtain ⟨D, g, ha, hb, hs, q, N, C, c₀, α, κ, hC, hc₀, hα, hκ, hκhalf, hN⟩ :=
    hconstruction f η hη
  let ρ : ℝ := (κ + 1 / 2) / 2
  have hρ : 0 < ρ ∧ ρ < 1 / 2 ∧ κ ≤ ρ := by
    dsimp only [ρ]
    constructor
    · linarith only [hκ]
    constructor <;> linarith only [hκhalf]
  refine ⟨D, g, ha, hb, hs, q, N, ρ, hρ.1, hρ.2.1, ?_⟩
  intro n hn hnN
  obtain ⟨hA, hB, hlo, hhi, himprove⟩ := hN n hn hnN
  refine ⟨hA, hB, ?_⟩
  have hU : 0 < C * (n : ℝ) ^ α := mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast n.2) α)
  have himprove' : ∀ r : RoadPair P f g n,
      pairMean P f g n r ≤ 2 * (C * (n : ℝ) ^ α) →
        ∃ rOut : RoadPair P f g (D * n),
          pairMean P f g (D * n) rOut ≤ κ * pairMean P f g n r := by
    intro r hr
    exact himprove r (by simpa only [mul_assoc] using hr)
  have hcontract := roadInfimum_contraction_of_improvement P f g n D
    hlo hhi hU (hbelow f g (D * n)) hκ himprove'
  obtain ⟨_, _, he, hrealLo, _⟩ := roadInfimum_finite_of_bounds P f g n hlo hhi
  apply hcontract.trans
  rw [he, ← EReal.coe_mul, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right hρ.2.2 (hc₀.le.trans hrealLo))

end AhlbergHoffman.Strict.R415.P10
