/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartA.Obligations.FixedSlope
public import AhlbergHoffman.A2.PartB.TransferAux.Edge
public import AhlbergHoffman.A2.PartB.TransferAux.Output
public import AhlbergHoffman.A2.PartD.Route.FusionLowering

/-!
# The fixed-slope good set; linearity and the canonical ray survive lowering an edge

Facts used in the proof of divergence of the excess (items (1) and (3) of the argument).

* `IsFixedSlopeGood G a ω`: `ω` is metric, `G ω x` is a ray from `x` for every `x`, and at every root `v`
  the ray `G ω v` is Busemann-linear to `a` and is the only such ray from `v`.
* `exists_isFixedSlopeGood_set`: for a canonical family `G` of slope `a`, a measurable full-probability set of
  fixed-slope good configurations (the theorem on canonical rays at every root, for one family).
* `busemannLinearTo_update_of_isRay`: Busemann linearity of a ray survives lowering one edge, provided the ray
  is still a ray of the lowered configuration (passage times move by at most the lowering `d`, which is
  invisible after division by `‖y‖`).
* `canonicalRay_update_eq`: if the canonical ray at `x` traverses the lowered edge, it stays the canonical ray.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

/-- The good set of fixed-slope uniqueness. -/
def IsFixedSlopeGood (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (a : Plane →L[ℝ] ℝ) (ω : Config) : Prop :=
  IsMetricConfig ω ∧ (∀ x, G ω x ∈ rays ω x) ∧
    ∀ v, BusemannLinearTo ω (G ω v) a ∧ ∀ g ∈ rays ω v, BusemannLinearTo ω g a → g = G ω v

/-- **S5**: a measurable full-probability set of fixed-slope good configurations. -/
theorem exists_isFixedSlopeGood_set (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    (hG : IsCanonicalFamily P G a) :
    ∃ Ω₀ : Set Config, MeasurableSet Ω₀ ∧ (∀ᵐ ω ∂P, ω ∈ Ω₀) ∧
      ∀ ω ∈ Ω₀, IsFixedSlopeGood G a ω := by
  have hfull : ∀ᵐ ω ∂P, IsFixedSlopeGood G a ω := by
    filter_upwards [ae_isMetricConfig P hP, hG.1.2.1,
      PartA.ae_fixed_slope_unique P hP hG] with ω hm hr hf
    exact ⟨hm, hr, hf⟩
  obtain ⟨Ω₀, hmeas, hsub, hfull₀⟩ :=
    PartB.Transfer.exists_measurable_full_subset P (G := {ω | IsFixedSlopeGood G a ω}) hfull
  exact ⟨Ω₀, hmeas, hfull₀, fun ω hω => hsub hω⟩

/-- **S6a**: Busemann linearity of a ray to `a` survives lowering one edge, as long as the ray is still a
ray of the lowered configuration. The Busemann functions of `ω` and of the lowered configuration differ by
at most the lowering `ω e - s`, which is negligible against `‖y‖`. -/
theorem busemannLinearTo_update_of_isRay {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e)
    {g : ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ} (hg' : IsRay (Function.update ω e s) g)
    (hlin : BusemannLinearTo ω g a) : BusemannLinearTo (Function.update ω e s) g a := by
  obtain ⟨B, hB, hlim⟩ := hlin
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann (lowerEdge ω e s) hg'
  refine ⟨B', hB', ?_⟩
  set d : ℝ := (ω e : ℝ) - s with hd
  have hd0 := fusLow_sub_nonneg hs
  have hdiff : ∀ y, |B' 0 y - B 0 y| ≤ d := by
    intro y
    have hbd : ∀ k, |((passageTime (lowerEdge ω e s) 0 (g k) : ℝ) -
        passageTime (lowerEdge ω e s) y (g k)) -
        ((passageTime ω 0 (g k) : ℝ) - passageTime ω y (g k))| ≤ d := by
      intro k
      have a1 := fusLow_T_le hs 0 (g k)
      have a2 := fusLow_T_le hs y (g k)
      have a3 := fusLow_T_ge hs 0 (g k)
      have a4 := fusLow_T_ge hs y (g k)
      have a1' : (passageTime (lowerEdge ω e s) 0 (g k) : ℝ) ≤ passageTime ω 0 (g k) := by
        exact_mod_cast a1
      have a2' : (passageTime (lowerEdge ω e s) y (g k) : ℝ) ≤ passageTime ω y (g k) := by
        exact_mod_cast a2
      rw [abs_le]; constructor <;> linarith
    have := (hB' 0 y).sub (hB 0 y)
    exact le_of_tendsto ((continuous_abs.tendsto _).comp this) (Eventually.of_forall fun k => hbd k)
  have hnorm := Shape.tendsto_norm_toPlane_cofinite
  have hsmall : Tendsto (fun y : ℤ × ℤ => d / ‖toPlane y‖) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  have hup : Tendsto (fun y : ℤ × ℤ => |B 0 y - a (toPlane y)| / ‖toPlane y‖ + d / ‖toPlane y‖)
      cofinite (𝓝 0) := by simpa using hlim.add hsmall
  refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hup
  filter_upwards [tendsto_atTop.1 hnorm 1] with y hy
  have hpos : 0 < ‖toPlane y‖ := by linarith
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have := hdiff y
  have h3 : |B' 0 y - a (toPlane y)| ≤ |B' 0 y - B 0 y| + |B 0 y - a (toPlane y)| :=
    abs_sub_le _ _ _
  linarith

/-- **S6b**: if the canonical ray from `x` traverses the lowered edge `e` (at index `i`) and both
configurations are fixed-slope good, the canonical ray from `x` is unchanged. -/
theorem canonicalRay_update_eq {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ}
    {ω : Config} {e : Edge} {s : ℝ≥0} (hω : IsFixedSlopeGood G a ω)
    (hω' : IsFixedSlopeGood G a (Function.update ω e s)) (hs : s ≤ ω e) {x : ℤ × ℤ} {i : ℕ}
    (hi : s(G ω x i, G ω x (i + 1)) = (e : Sym2 (ℤ × ℤ))) :
    G (Function.update ω e s) x = G ω x := by
  have hray' : G ω x ∈ rays (Function.update ω e s) x :=
    PartB.Transfer.mem_rays_update_of_edge hω.1 hs (hω.2.1 x) hi
  have hlin := busemannLinearTo_update_of_isRay hs hray'.2 (hω.2.2 x).1
  exact ((hω'.2.2 x).2 _ hray' hlin).symm

end AhlbergHoffman.A2.PartE
