/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.UniformCoreAuxSequence

/-!
# Uniform linearity of Busemann functions on boxes
Part III, Section 5.3 (eq:all-uniform: contradiction argument with limits (z - y)/N -> v, r(g) -> r in E_*, B_g(y, z)/N -> b > r(v); the dense skeleton Q; case r(g) = r in Q; four slopes q_1, r(g), q_2, q_+).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Uniform linearity of Busemann functions on boxes** (Part III, Section 5.3, `eq:all-uniform`).
On a configuration with rooted shape and the box estimate, suppose a countable dense skeleton `Q` of extreme slopes,
containing both endpoints of every nontrivial supporting segment, has families `G q` (rays from every root, coalescing, linear
to `q`, the unique ray from `x` linear to `q`, and in the counterclockwise order of the slopes), and every ray is linear only
to extreme slopes. Then for every `A`, `ε > 0` and all large `N`, every Busemann function `B` of every ray `g`, with any linear
slope `ρ`, satisfies `|B y z - ρ (z - y)| ≤ ε N` for all `y, z` in the box of radius `A N`. -/
theorem uniform_busemann_of_skeleton (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (hbox : ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) → (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))| ≤ η * n)
    (Q : Set (Plane →L[ℝ] ℝ)) (hQ : Q ⊆ extremeSlopes μ) (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    (G : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hGray : ∀ q ∈ Q, ∀ x : ℤ × ℤ, G q x ∈ rays ω x)
    (hGcoal : ∀ q ∈ Q, ∀ x y : ℤ × ℤ, Coalesce (G q x) (G q y))
    (hGlin : ∀ q ∈ Q, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G q x) q)
    (hGuniq : ∀ q ∈ Q, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, BusemannLinearTo ω g q → g = G q x)
    (hGord : ∀ x : ℤ × ℤ, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ q₃ ∈ Q,
      (EndsCCW (G q₁ x) (G q₂ x) (G q₃ x) ↔ SlopeCCW q₁ q₂ q₃))
    (hext : ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ →
      ρ ∈ extremeSlopes μ) :
    ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B → ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω g ρ →
        ∀ y z : ℤ × ℤ, max |y.1| |y.2| ≤ (A * N : ℕ) → max |z.1| |z.2| ≤ (A * N : ℕ) →
          |B y z - ρ (toPlane z - toPlane y)| ≤ ε * N := by
  classical
  intro A ε hε
  by_contra h
  have hf := not_eventually.1 h
  simp only [not_forall, not_le] at hf
  have hex := fun k : ℕ => frequently_atTop.1 hf (k + 1)
  choose N hNge x g hg B hB ρ hlin y z hy hz hbad using hex
  have hpos (k) : 0 < N k := by have := hNge k; omega
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun k => (Nat.le_succ k).trans (hNge k)) tendsto_id
  choose y' z' hy' hz' hbad' using fun k =>
    uniformCore_orient (hB k) (ρ k) A (N k) ε (y k) (z k) (hy k) (hz k) (hbad k)
  let w := fun k => (N k : ℝ)⁻¹ • (toPlane (z' k) - toPlane (y' k))
  have hw (k) : w k ∈ Metric.closedBall (0 : Plane) (4 * A) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn : (0 : ℝ) < N k := by exact_mod_cast hpos k
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, ← div_eq_inv_mul]
    apply (div_le_iff₀ hn).2
    have hd := norm_sub_le (toPlane (z' k)) (toPlane (y' k))
    have hny := uniformCore_norm_le (hy' k)
    have hnz := uniformCore_norm_le (hz' k)
    linarith only [hd, hny, hnz]
  obtain ⟨⟨r, v⟩, ⟨hr, _⟩, φ, hφ, hlim⟩ :=
    ((isCompact_extremeSlopes μ).prod (isCompact_closedBall (0 : Plane) (4 * A))).tendsto_subseq
      (fun k => show (ρ k, w k) ∈ extremeSlopes μ ×ˢ Metric.closedBall (0 : Plane) (4 * A) from
        ⟨hext (x k) (g k) (hg k) (ρ k) (hlin k), hw k⟩)
  exact uniformCore_no_sequence μ ω hω hbox Q hQ hdense hend G hGray hGcoal hGlin hGuniq hGord
    A ε hε (N ∘ φ) (hN.comp hφ.tendsto_atTop) (fun k => hpos (φ k))
    (x ∘ φ) (g ∘ φ) (B ∘ φ) (ρ ∘ φ) (y' ∘ φ) (z' ∘ φ)
    (fun k => hg (φ k)) (fun k => hB (φ k)) (fun k => hlin (φ k))
    (fun k => hext (x (φ k)) (g (φ k)) (hg (φ k)) (ρ (φ k)) (hlin (φ k)))
    (fun k => hy' (φ k)) (fun k => hz' (φ k)) (fun k => hbad' (φ k)) r hr
    ((continuous_fst.tendsto (r, v)).comp hlim) v ((continuous_snd.tendsto (r, v)).comp hlim)

end AhlbergHoffman.A2.Prescribed
