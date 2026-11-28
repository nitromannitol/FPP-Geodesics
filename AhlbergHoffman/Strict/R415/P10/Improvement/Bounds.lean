/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Infimum.RoadPairs
public import AhlbergHoffman.Strict.Roads.Upper
public import AhlbergHoffman.Strict.Roads.LowerInfimum
public import AhlbergHoffman.Strict.Providers.StageA.MomentMonotone
public import AhlbergHoffman.Strict.MI.Rate.Optimization
import Mathlib.Tactic

/-! # The proved bounds discharge the finite-infimum inputs

The moment is
reduced internally to min p 2. Neighborhoods precede geometry; the fixed
initialization constant and threshold precede every approximating road.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.P10

/-- The exponent of the proved initialization estimate, for the reduced moment. -/
def initializationExponent (p : ℝ) : ℝ := max (8/(7+min p 2)) ((3-min p 2)/2)

theorem initializationExponent_lt_one {p : ℝ} (hp : 1 < p) : initializationExponent p < 1 := by
  have hp' : 1 < min p 2 := lt_min hp (by norm_num)
  exact max_lt (by simpa only [chi] using Rate.chi_lt_one hp') (by linarith only [hp'])

/-- Both road bounds and both lattice displacements, on one fixed progression.
No positive or finite infimum is assumed. -/
theorem exists_uniform_road_bounds {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ η c₀ : ℝ, 0 < η ∧ 0 < c₀ ∧ ∀ g : RoadGeometry f,
      ‖g.frame.symm (Pi.single 0 1)-f.a‖ < η →
      ‖g.frame.symm (Pi.single 1 1)-f.b‖ < η → (g.s : ℝ) < η →
      ∃ C : ℝ, 0 < C ∧ ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n →
        (∃ za : ℤ × ℤ, toPlane za = (n : ℝ) • Roads.directionA g) ∧
        (∃ zb : ℤ × ℤ, toPlane zb = (n : ℝ) • Roads.directionB g) ∧
        (c₀ : EReal) ≤ roadInfimum P f g n ∧
        roadInfimum P f g n ≤ ((C*(n : ℝ)^initializationExponent p : ℝ) : EReal) := by
  obtain ⟨η,c₀,hη,hc₀,hlo⟩ := Roads.exists_roadInfimum_lower hPF p hp hMoment hAtom hμ f
  refine ⟨η,c₀,hη,hc₀,fun g ha hb hs => ?_⟩
  have hp' : 1 < min p 2 := lt_min hp (by norm_num)
  have hMoment' := Providers.StageA.lintegral_rpow_lt_top_of_le F
    (zero_lt_one.trans hp').le (min_le_left p 2) hMoment
  obtain ⟨C,hC,q₁,N₁,hhi⟩ := Roads.roadInfimum_upper_on_progression hPF hp' (min_le_right p 2) hMoment' hAtom hμ g
  obtain ⟨N₂,hlo'⟩ := hlo g ha hb hs
  obtain ⟨q₂,hmesh⟩ := Roads.exists_patch_progression g 1
  refine ⟨C,hC,q₁*q₂,max N₁ N₂,fun n hn hnN => ?_⟩
  have hn₁ : (q₁ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_right _ _) hn
  have hn₂ : q₂ ∣ n := PNat.dvd_iff.2 (dvd_trans (dvd_mul_left _ _) hn)
  obtain ⟨hA,hB⟩ := hmesh n hn₂
  refine ⟨?_,?_,hlo' n ((le_max_right _ _).trans hnN),?_⟩
  · simpa only [PNat.one_coe,Nat.cast_one,div_one] using hA
  · simpa only [PNat.one_coe,Nat.cast_one,div_one] using hB
  · exact (hhi n hn₁ ((le_max_left _ _).trans hnN)).2

end AhlbergHoffman.Strict.R415.P10
