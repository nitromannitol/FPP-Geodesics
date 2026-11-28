/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.PocketSidesDrift
public import AhlbergHoffman.A2.PartA.CyclicOrderAux

/-!
# Sublinear drift along the crossing sequence

Asymptotic linearity may be evaluated along any
sequence with a scaled limit. The two supporting functionals agree on the
corner direction, so the difference of their limits vanishes.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem asympLinear_scaled_limit {f : Vertex → ℝ} {r : Slope}
    (hf : R418.AsympLinearTo f r) {y : ℕ → Vertex} {w : Plane}
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (y n)) atTop (𝓝 w)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f (y n)) atTop (𝓝 (r w)) := by
  obtain ⟨C, hC⟩ := hy.norm.bddAbove_range
  let D := max C 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hbound (n : ℕ) : (n : ℝ)⁻¹ * ‖toPlane (y n)‖ ≤ D := by
    have hb : ‖(n : ℝ)⁻¹ • toPlane (y n)‖ ≤ C := hC ⟨n, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))] at hb
    exact hb.trans (by dsimp [D]; linarith [le_max_left C 0])
  have he : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (f (y n) - r (toPlane (y n)))) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨K, _, hK⟩ := R418.exists_bound_of_tendsto hf
      (show 0 < ε / (2 * D) by positivity)
    have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * K) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const K
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun n hn => ?_⟩
    have hb := mul_le_mul_of_nonneg_left (hK (y n))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hh := mul_le_mul_of_nonneg_left (hbound n)
      (show 0 ≤ ε / (2 * D) by positivity)
    have hc : ε / (2 * D) * D = ε / 2 := by field_simp
    rw [hc] at hh
    rw [Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    nlinarith only [hb, hh, hN n hn]
  have hl := (r.continuous.tendsto w).comp hy
  have hs := he.add hl
  simpa only [Function.comp_def, map_smul, smul_eq_mul, mul_sub, sub_add_cancel, zero_add] using hs

theorem canon_asympLinear {P : Measure Config} {C : Canon} (hC : IsCanon P C)
    {r : Slope} (hr : r ∈ slopeSet P) :
    ∀ᵐ ω ∂P, R418.AsympLinearTo (C.B r ω 0) r := by
  filter_upwards [(hC r hr).1.2, (hC r hr).2] with ω hlin hB
  obtain ⟨B, hB', hl⟩ := hlin
  have he := R418.isBusemann_unique hB' (hB 0)
  change R418.AsympLinearTo (B 0) r at hl
  rwa [he] at hl

end OneCornerPocketAux

theorem Route.F118 (hF101 : Stmt.F101) (hF112 : Stmt.F112) (hF113 : Stmt.F113) : Stmt.F118 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  have haD := PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hu.1.1 ha
  have hp : r₂ p = a p := hr₂.2.1.2.trans ha.1.2.symm
  have huval : r₂ u = a u := by rw [hu.2, map_smul, map_smul, hp]
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  obtain ⟨V, _, _, hvel, _, _⟩ := hF112 P hP hμ hC hu ha hb hr₁ hr₂ hord
  apply hac.ae_le
  filter_upwards [hvel, hF113 P hP hμ hC hu ha hb hr₁ hr₂ hord,
    OneCornerCrossingAux.ae_crossMeasure_environment (OneCornerPocketAux.canon_asympLinear hC hr₂.1),
    OneCornerCrossingAux.ae_crossMeasure_environment (OneCornerPocketAux.canon_asympLinear hC haD),
    OneCornerCrossingAux.ae_crossMeasure_environment (hF101 P hP hC hr₂.1),
    OneCornerCrossingAux.ae_crossMeasure_environment (hF101 P hP hC haD)] with ξ hv hpar hl₂ hlₐ h₂ hₐ
  have hve := hpar (V ξ) hv
  have hlr := OneCornerPocketAux.asympLinear_scaled_limit hl₂ hv.1.2
  have hla := OneCornerPocketAux.asympLinear_scaled_limit hlₐ hv.1.2
  have heq : r₂ (-(V ξ)) = a (-(V ξ)) := by
      rw [hve, map_neg, map_neg, map_smul, map_smul, huval]
  have hconst : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
        (C.B r₂ ξ.ω 0 (xMinus (level C r₁ r₂) ξ 0) -
          C.B a ξ.ω 0 (xMinus (level C r₁ r₂) ξ 0))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const
        (C.B r₂ ξ.ω 0 (xMinus (level C r₁ r₂) ξ 0) - C.B a ξ.ω 0 (xMinus (level C r₁ r₂) ξ 0))
  have ht := (hlr.sub hla).sub hconst
  rw [heq, sub_self, sub_zero] at ht
  convert ht using 1
  funext N
  rw [h₂.1 0 (xMinus (level C r₁ r₂) ξ 0), hₐ.1 0 (xMinus (level C r₁ r₂) ξ 0)]
  ring

end AhlbergHoffman.A2.PartF
