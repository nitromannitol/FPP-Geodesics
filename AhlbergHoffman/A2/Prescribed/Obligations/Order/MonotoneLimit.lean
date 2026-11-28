/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.DeterministicTerminals
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.MonotoneLimitFamily
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.MonotoneLimitAux

/-!
# Monotone limits of canonical families
Part III, Section 4.3 (limits of families along monotone slope sequences).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Monotone limits of canonical families** (Part III, Section 4.3). Along a
sequence of extreme slopes moving monotonically towards `r` in the dual circle and converging to `r`, for every
choice of canonical families, almost surely the rays converge at every root to the ray of a canonical family at
`r`, and the Busemann differences are eventually equal to the limit ones at every pair. -/
theorem monotone_limit_extreme (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ)
    (hs : ∀ n, s n ∈ extremeSlopes μ) (hr : r ∈ extremeSlopes μ)
    (hmono : (∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
      ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n))
    (hlim : Tendsto s atTop (𝓝 r)) (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hGs : ∀ n, IsCanonicalFamily P (Gs n) (s n))
    (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
      ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
        (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
        ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y := by
  classical
  choose G' z hG' hzesc hz using fun n =>
    exists_deterministic_terminals_of_extreme P hP μ hμ (s n) (hs n)
  have hver : ∀ n, ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Gs n ω x = G' n ω x := fun n =>
    monotoneLimit_ae_eq_of_canonical P hP μ hμ (s n) (hs n) (G' n) (Gs n) (hG' n) (hGs n)
  have hrep : ∀ n m : ℕ, s n = s m → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Gs n ω x = Gs m ω x := by
    intro n m hnm
    have hG'm : IsCanonicalFamily P (G' m) (s n) := hnm ▸ hG' m
    filter_upwards [hver n, hver m,
      monotoneLimit_ae_eq_of_canonical P hP μ hμ (s n) (hs n) (G' n) (G' m) (hG' n) hG'm]
      with ω h1 h2 h3 x
    rw [h1, h2, h3]
  obtain ⟨Glim, ζ, hGlim, -, hmain⟩ := exists_coalescingFamily_of_monotone_slopes P hP μ hμ s r hs
    hr hmono hlim Gs hGs hrep z (fun n => {w | (n : ℤ) ≤ max |w.1| |w.2|}) (fun n w hw => hw)
    (fun n => (hzesc n).eventually (eventually_ge_atTop (n : ℤ)))
    (fun n => by
      filter_upwards [hz n, hver n] with ω h1 h2 x m
      filter_upwards [h1 x m] with k hk
      obtain ⟨p, hp, hlen, hpl⟩ := hk
      exact ⟨p, hp, hlen, fun l hl => by rw [h2 x]; exact hpl l hl⟩)
  filter_upwards [hmain, monotoneLimit_ae_eq_of_canonical P hP μ hμ r hr Glim G hGlim hG]
    with ω hω hGG
  obtain ⟨-, hlimit, Bs, B, hBs, hB, hev⟩ := hω
  refine ⟨fun x => ?_, Bs, B, hBs, ?_, hev⟩
  · rw [hGG x]; exact hlimit x
  · rw [hGG 0]; exact hB

end AhlbergHoffman.A2.Prescribed
