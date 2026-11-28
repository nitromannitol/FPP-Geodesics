/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms4
public import AhlbergHoffman.A2.PartD.Route.GapAffine

/-!
# The realized slopes equal the slope set (`C = D`)

Non-affinity of the Busemann function in a corner gap, and the deduction that the realized slopes
coincide with the slope set. The final statement is proved in
`AhlbergHoffman.A2.Extension.Providers.RealizedSlopesEqSlopeSet` from these results.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- **Non-affinity in a corner gap**: under A2, let
`J = (a, b)` be a component of `𝒮 \ D` with canonical families `G_a, G_b` whose `𝒪_J` is almost surely
nonempty at every root, and let `H` be a Borel selection of an all-root coalescent family in `𝒪_J`
(`H ω 0` strictly between `G_a(0)` and `G_b(0)`). Then for every deterministic sequence `L_m → ∞` the event
that the Busemann function `B` of `H(ω)` is affine along `L_m`,
`lim_m sup_{z ∈ K_{3 L_m}} |B(0, z) - a(z) - Λ (b - a)(z)| / L_m = 0` for some `Λ ∈ [0, 1]`, has
probability `0`. (A unique tight successor at every vertex is not needed as a hypothesis: on the metric
event it holds for every all-root coalescent family.) -/
theorem measure_affine_busemann_eq_zero (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hne : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hH : ∀ᵐ ω ∂P, IsAllRootFamily ω (H ω) ∧ EndsCCW (Ga ω 0) (H ω 0) (Gb ω 0))
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    P {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
      Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
        |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)} = 0 := by
  exact measure_affine_busemann_eq_zero_proof P hP hab hGa hGb hne H hHm hH L hL

/-- **The slope in a linear gap is affine in the endpoints**: under A2, a supporting functional `r` strictly
counterclockwise between the endpoints `a, b` of a component of `𝒮 \ D` is `a + t (b - a)` for some `t ∈ (0, 1)`
(the component lies in the interior of the dual segment `I_p` of a corner `p`, by the description of gaps). -/
theorem exists_mem_Ioo_eq_lineMap_of_isGap (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b r : Plane →L[ℝ] ℝ}
    (hab : IsGap (slopeSet P) a b) (hr : IsSupporting μ r) (harb : SlopeCCW a r b) :
    ∃ t ∈ Ioo (0 : ℝ) 1, r = a + t • (b - a) := by
  exact exists_mem_Ioo_eq_lineMap_of_isGap_proof P hP μ hμ hab hr harb

/-- **The deduction `C = D`**: under A2, if for a component
`J = (a, b)` of `𝒮 \ D` almost surely every ray of `𝒪_J` at every root is Busemann-linear to one supporting
functional `r` strictly between `a` and `b`, then almost surely `𝒪_J` is empty at every root. (Otherwise
`𝒪_J` is almost surely nonempty, by the dichotomy for gaps and the zero–one law; apply non-affinity in a
corner gap with `L_m = m` and `Λ ≡ λ_*` (by the two statements around this one) to the all-root coalescent
family `H_1^{J,-}` of the fusion construction: the affine event has probability one.) -/
theorem gap_empty_of_forall_busemannLinearTo (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) (harb : SlopeCCW a r b)
    (hlin : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      BusemannLinearTo ω g r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) := by
  exact gap_empty_of_forall_busemannLinearTo_proof P hP hab hGa hGb μ hμ hr harb hlin

/-- **Linear Busemann functions are affine along every scale sequence**: if `B(0, z) = r(z) + o(|z|)`
uniformly as `|z| → ∞` and `L_m → ∞`, then `sup_{z ∈ K_{3 L_m}} |B(0, z) - r(z)| / L_m → 0`. -/
theorem tendsto_sup_box_div_of_isLittleO {B : ℤ × ℤ → ℤ × ℤ → ℝ} {r : Plane →L[ℝ] ℝ}
    (hB : Tendsto (fun z : ℤ × ℤ => |B 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)), |B 0 z - r (toPlane z)|) /
      (L m : ℝ)) atTop (𝓝 0) := by
  exact tendsto_sup_box_div_of_isLittleO_proof hB L hL

end AhlbergHoffman.A2.PartD
