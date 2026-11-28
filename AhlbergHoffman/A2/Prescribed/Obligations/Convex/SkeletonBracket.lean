/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SkeletonBracketAuxMain

/-!
# Bracketing a convergent sequence of extreme slopes by the skeleton
Part III, Section 5.3 (density gives q_+ in Q with q_+(v) > s; a short open dual arc about r on which every evaluation at v is less than s; two members q_1, q_2 of Q on the two sides, r itself in Q on an isolated side).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Bracketing a convergent sequence of extreme slopes by the skeleton** (Part III, Section 5.3). Let `Q`
be a dense skeleton of `E_*` containing the endpoints of every nontrivial supporting segment, `ρ k → r` extreme slopes, and
`r v < s < μ v`. Then along a subsequence there are `q₁, q₂, q₃ ∈ Q` with `q₁ v, q₂ v < s < q₃ v`, `ρ (φ k)` strictly between `q₁`
and `q₂`, and `q₃` outside the arc from `q₁` to `q₂`. (If `r ∈ Q` the sequence is assumed never equal to `r`.) -/
theorem exists_bracket_in_skeleton (μ : PlaneNorm) (Q : Set (Plane →L[ℝ] ℝ))
    (hQ : Q ⊆ extremeSlopes μ) (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    (ρ : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ) (hρ : ∀ k, ρ k ∈ extremeSlopes μ)
    (hr : r ∈ extremeSlopes μ) (hlim : Tendsto ρ atTop (𝓝 r)) (hne : ∀ k, ρ k = r → r ∉ Q)
    (v : Plane) (s : ℝ) (hrs : r v < s) (hsμ : s < μ.1 v) :
    ∃ (φ : ℕ → ℕ) (q₁ q₂ q₃ : Plane →L[ℝ] ℝ), StrictMono φ ∧ q₁ ∈ Q ∧ q₂ ∈ Q ∧ q₃ ∈ Q ∧
      q₁ v < s ∧ q₂ v < s ∧ s < q₃ v ∧ SlopeCCW q₁ q₂ q₃ ∧ ∀ k, SlopeCCW q₁ (ρ (φ k)) q₂ := by
  exact skelBr_exists_bracket μ Q hQ hdense hend ρ r hρ hr hlim hne v s hrs hsμ

end AhlbergHoffman.A2.Prescribed
