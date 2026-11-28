/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P10.Improvement.Choices
public import AhlbergHoffman.Strict.R415.P8.Improvement.MatchedPrimary
import Mathlib.Tactic

/-! # The actual replacement coefficient has the required small mean

This proves the numerical consumption of
the stated replacement inequality. It does not construct the physical
replacement field.
-/

public noncomputable section

open MeasureTheory

namespace AhlbergHoffman.Strict.R415.P10

theorem replacement_mean_budget {z w C₁ s ε ζ H M p C₀ G L δ CV K M₀ : ℝ}
    (hA : 0 ≤ 2*G*C₀+H*CV+2*K)
    (hprimary : w ≤ C₁*s+ζ) (hcap : M*p ≤ ζ) (hp : p ≤ C₀/M₀)
    (hH : 0 ≤ H)
    (hfail : 2*(L+1)*C₀*δ ≤ ε/3)
    (hbase : (2*G*C₀+H*CV+2*K)*(C₀/M₀) ≤ ε/3)
    (hζ : (H+1)*ζ ≤ ε/3)
    (hreplace : z ≤ w+H*M*p+C₀*(2*G*p+2*(L+1)*δ)+(H*CV+2*K)*p) :
    z ≤ C₁*s+ε := by
  have hcap' := mul_le_mul_of_nonneg_left hcap hH
  have herror := replacement_error_le hA hp hfail hbase hζ
  have he : w+H*M*p+C₀*(2*G*p+2*(L+1)*δ)+(H*CV+2*K)*p =
      w+H*(M*p)+2*(L+1)*C₀*δ+(2*G*C₀+H*CV+2*K)*p := by ring
  rw [he] at hreplace
  linarith only [hreplace,hprimary,hcap',herror]

/-- The literal PrimaryBounds predicate from P8 supplies both the clipped
mean and the positive-tail flag budget. No independence of Z and its flag
is used by this final numerical step. -/
theorem replacement_integral_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z W Zout : ℤ → Ω → ℝ) (C₀ C₁ s ζ M H G L δ CV K M₀ ε : ℝ)
    (hprimary : P8.PrimaryBounds Q Z W C₀ C₁ s ζ M)
    (hflag : (Q {ω | M < max (Z 0 ω) 0}).toReal ≤ C₀/M₀)
    (hH : 0 ≤ H) (hA : 0 ≤ 2*G*C₀+H*CV+2*K)
    (hfail : 2*(L+1)*C₀*δ ≤ ε/3)
    (hbase : (2*G*C₀+H*CV+2*K)*(C₀/M₀) ≤ ε/3)
    (hζ : (H+1)*ζ ≤ ε/3)
    (hreplace : (∫ ω, Zout 0 ω ∂Q) ≤ (∫ ω, W 0 ω ∂Q)+
      H*M*(Q {ω | M < max (Z 0 ω) 0}).toReal+
      C₀*(2*G*(Q {ω | M < max (Z 0 ω) 0}).toReal+2*(L+1)*δ)+
      (H*CV+2*K)*(Q {ω | M < max (Z 0 ω) 0}).toReal) :
    (∫ ω, Zout 0 ω ∂Q) ≤ C₁*s+ε := by
  exact replacement_mean_budget hA hprimary.2.2.2.1 hprimary.2.2.2.2 hflag hH hfail hbase hζ hreplace

end AhlbergHoffman.Strict.R415.P10
