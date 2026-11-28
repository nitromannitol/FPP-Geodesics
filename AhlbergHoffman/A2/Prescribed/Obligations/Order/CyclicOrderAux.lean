/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.Obligations.Variation
public import AhlbergHoffman.A2.Faces.Obligations.Order.Quad
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.Orientation
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationErgodic

/-!
# Helpers for the circular order of canonical families

The pathwise dichotomy of `lem:quad` (agreement or one common reversal) for a family of canonical rays
at one root, its almost sure version over a countable set of slopes, the transfer of an end order from
the origin to every root, and the sign argument of `slopeCCW_of_ae_endsCCW` (an almost surely
counterclockwise reference triple at the origin).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A ray from `x` is a ray from its own initial point. -/
theorem cyclicAux_mem_rays_self {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    g ∈ rays ω (g 0) := by
  rw [hg.1]
  exact hg

/-- **Pathwise dichotomy at one root.** On the shape event, for rays from a common root with Busemann
functions linear to pairwise distinct extreme slopes, the order of ends agrees with the order of slopes
or agrees after one common reversal. -/
theorem cyclicAux_agree_or_reverse (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (S : Set (Plane →L[ℝ] ℝ)) (hSE : S ⊆ extremeSlopes μ) (g : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ)
    (x : ℤ × ℤ) (hg : ∀ r ∈ S, g r ∈ rays ω x) (hlin : ∀ r ∈ S, BusemannLinearTo ω (g r) r) :
    (∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
        (EndsCCW (g r₁) (g r₂) (g r₃) ↔ SlopeCCW r₁ r₂ r₃)) ∨
      ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
        (EndsCCW (g r₁) (g r₂) (g r₃) ↔ SlopeCCW r₃ r₂ r₁) := by
  have h := Faces.quad_orientation μ ω hω (ι := S) (fun s => g s)
    (fun s => (s : Plane →L[ℝ] ℝ)) (fun s => cyclicAux_mem_rays_self (hg s s.2))
    (fun s => hSE s.2) (fun s => hlin s s.2) Subtype.val_injective
  rcases h with h | h
  · exact Or.inl fun r₁ h₁ r₂ h₂ r₃ h₃ => h ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ⟨r₃, h₃⟩
  · exact Or.inr fun r₁ h₁ r₂ h₂ r₃ h₃ => h ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ⟨r₃, h₃⟩

/-- **Pathwise dichotomy, almost surely at every root.** -/
theorem cyclicAux_ae_agree_or_reverse (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (S : Set (Plane →L[ℝ] ℝ))
    (hS : S.Countable) (hSE : S ⊆ extremeSlopes μ)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
      (∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
          (EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)) ∨
        ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S,
          (EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) ↔ SlopeCCW r₃ r₂ r₁) := by
  have hlin : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G r ω x) r :=
    (ae_ball_iff hS).2 fun r hr => PartA.ae_busemannLinearTo_all_roots (hG r hr)
  have hray : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ x : ℤ × ℤ, G r ω x ∈ rays ω x :=
    (ae_ball_iff hS).2 fun r hr => (hG r hr).1.2.1
  filter_upwards [ae_isShapeConfig P hP hμ, hlin, hray] with ω hω hl hr x
  exact cyclicAux_agree_or_reverse μ ω hω S hSE (fun r => G r ω x) x
    (fun r hr' => hr r hr' x) (fun r hr' => hl r hr' x)

/-- **The sign at the origin.** If `SlopeCCW r₁ r₂ r₃` for extreme slopes with canonical
families, then almost surely the ends of the three families at the origin are in counterclockwise order. -/
theorem cyclicAux_ae_endsCCW_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ) {r₁ r₂ r₃ : Plane →L[ℝ] ℝ}
    (h₁ : r₁ ∈ extremeSlopes μ) (h₂ : r₂ ∈ extremeSlopes μ) (h₃ : r₃ ∈ extremeSlopes μ)
    (g₁ : IsCanonicalFamily P (G r₁) r₁) (g₂ : IsCanonicalFamily P (G r₂) r₂)
    (g₃ : IsCanonicalFamily P (G r₃) r₃) (hs : SlopeCCW r₁ r₂ r₃) :
    ∀ᵐ ω ∂P, EndsCCW (G r₁ ω 0) (G r₂ ω 0) (G r₃ ω 0) := by
  obtain ⟨h₁₂, h₂₃, h₁₃⟩ := PartA.slopeCCW_pairwise_ne hs
  have hcl : ∀ i, IsCoalescingFamily P (![G r₁, G r₂, G r₃] i) := by
    intro i
    fin_cases i
    exacts [g₁.1, g₂.1, g₃.1]
  rcases ae_endsCCW_or_ae_not_endsCCW P hP ![G r₁, G r₂, G r₃] hcl with h | h
  · exact h
  · exfalso
    set T : Set (Plane →L[ℝ] ℝ) := {r₁, r₂, r₃} with hT
    have hTE : T ⊆ extremeSlopes μ := by
      intro r hr
      rcases hr with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
    have hTG : ∀ r ∈ T, IsCanonicalFamily P (G r) r := by
      intro r hr
      rcases hr with rfl | rfl | rfl
      · exact g₁
      · exact g₂
      · exact g₃
    have hab := cyclicAux_ae_agree_or_reverse P hP μ hμ T (Set.toFinite T).countable hTE G hTG
    have hE : ∀ᵐ ω ∂P, EndsCCW (G r₁ ω 0) (G r₃ ω 0) (G r₂ ω 0) := by
      filter_upwards [h, hab] with ω hn hω
      have m₁ : r₁ ∈ T := Or.inl rfl
      have m₂ : r₂ ∈ T := Or.inr (Or.inl rfl)
      have m₃ : r₃ ∈ T := Or.inr (Or.inr rfl)
      rcases hω 0 with hA | hR
      · exact absurd ((hA r₁ m₁ r₂ m₂ r₃ m₃).2 hs) hn
      · exact (hR r₁ m₁ r₃ m₃ r₂ m₂).2 hs.rotate
    have hinj : Function.Injective ![r₁, r₃, r₂] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | (exfalso; simp at hab; simp_all)
    have hr : ∀ i, ![r₁, r₃, r₂] i ∈ extremeSlopes μ := by
      intro i
      fin_cases i
      exacts [h₁, h₃, h₂]
    have hcan : ∀ i, IsCanonicalFamily P (![G r₁, G r₃, G r₂] i) (![r₁, r₃, r₂] i) := by
      intro i
      fin_cases i
      exacts [g₁, g₃, g₂]
    exact hs.not_swap (slopeCCW_of_ae_endsCCW P hP μ ![G r₁, G r₃, G r₂] ![r₁, r₃, r₂] hr hinj
      hcan hE)

/-- Transfer of the counterclockwise order of three rays to coalescing rays. -/
theorem cyclicAux_endsCCW_of_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {f₁ f₂ f₃ g₁ g₂ g₃ : ℕ → ℤ × ℤ} (hf₁ : f₁ ∈ rays ω (f₁ 0)) (hf₂ : f₂ ∈ rays ω (f₂ 0))
    (hf₃ : f₃ ∈ rays ω (f₃ 0)) (hg₁ : g₁ ∈ rays ω (g₁ 0)) (hg₂ : g₂ ∈ rays ω (g₂ 0))
    (hg₃ : g₃ ∈ rays ω (g₃ 0)) (hc₁ : Coalesce f₁ g₁) (hc₂ : Coalesce f₂ g₂)
    (hc₃ : Coalesce f₃ g₃) (ho : EndsCCW f₁ f₂ f₃) : EndsCCW g₁ g₂ g₃ := by
  have e₁ := (PartA.endsCCW_congr_coalesce hω hf₁ hg₁ hc₁).mp ho
  have e₂ := (PartA.endsCCW_congr_coalesce hω hf₂ hg₂ hc₂).mp e₁.rotate
  have e₃ := (PartA.endsCCW_congr_coalesce hω hf₃ hg₃ hc₃).mp e₂.rotate
  exact e₃.rotate

/-- **Counterclockwise slopes give counterclockwise ends, at every root.** Almost surely, for all roots `x`
and all `r₁, r₂, r₃ ∈ S` with `SlopeCCW r₁ r₂ r₃`, the ends of the canonical families at `x` are in
counterclockwise order. -/
theorem cyclicAux_ae_endsCCW_of_slopeCCW (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (S : Set (Plane →L[ℝ] ℝ))
    (hS : S.Countable) (hSE : S ⊆ extremeSlopes μ)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S, SlopeCCW r₁ r₂ r₃ →
      EndsCCW (G r₁ ω x) (G r₂ ω x) (G r₃ ω x) := by
  have hzero : ∀ᵐ ω ∂P, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ∀ r₃ ∈ S, SlopeCCW r₁ r₂ r₃ →
      EndsCCW (G r₁ ω 0) (G r₂ ω 0) (G r₃ ω 0) := by
    rw [ae_ball_iff hS]
    intro r₁ m₁
    rw [ae_ball_iff hS]
    intro r₂ m₂
    rw [ae_ball_iff hS]
    intro r₃ m₃
    by_cases hs : SlopeCCW r₁ r₂ r₃
    · filter_upwards [cyclicAux_ae_endsCCW_zero P hP μ hμ G (hSE m₁) (hSE m₂) (hSE m₃)
        (hG r₁ m₁) (hG r₂ m₂) (hG r₃ m₃) hs] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hs
  have hray : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ x : ℤ × ℤ, G r ω x ∈ rays ω x :=
    (ae_ball_iff hS).2 fun r hr => (hG r hr).1.2.1
  have hcoal : ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ x y : ℤ × ℤ, Coalesce (G r ω x) (G r ω y) :=
    (ae_ball_iff hS).2 fun r hr => (hG r hr).1.2.2.2
  filter_upwards [ae_isShapeConfig P hP hμ, hzero, hray, hcoal] with ω hω hz hr hc x r₁ m₁ r₂ m₂
    r₃ m₃ hs
  exact cyclicAux_endsCCW_of_coalesce hω.isMetricConfig
    (cyclicAux_mem_rays_self (hr r₁ m₁ 0)) (cyclicAux_mem_rays_self (hr r₂ m₂ 0))
    (cyclicAux_mem_rays_self (hr r₃ m₃ 0)) (cyclicAux_mem_rays_self (hr r₁ m₁ x))
    (cyclicAux_mem_rays_self (hr r₂ m₂ x)) (cyclicAux_mem_rays_self (hr r₃ m₃ x))
    (hc r₁ m₁ 0 x) (hc r₂ m₂ 0 x) (hc r₃ m₃ 0 x) (hz r₁ m₁ r₂ m₂ r₃ m₃ hs)

end AhlbergHoffman.A2.Prescribed
