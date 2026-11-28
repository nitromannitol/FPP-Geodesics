/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.JordanVertexPigeonhole
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.PlusMeasure
public import AhlbergHoffman.A2.PartA.Obligations.Ancestry
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The repeated vertex contradicts finite ancestry

Positive velocity makes a root escape every finite
set, whereas every root of a ray through a fixed vertex is one of its finitely many ancestors.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem not_frequently_mem_finite_of_scaled_limit {f : ℕ → Vertex} {v : Plane}
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (f n)) atTop (𝓝 v))
    (hne : v ≠ 0) {S : Set Vertex} (hS : S.Finite) : ¬ ∃ᶠ n : ℕ in atTop, f n ∈ S := by
  intro hf
  have he : ∃ᶠ n : ℕ in atTop, ∃ x ∈ S, f n = x := hf.mono fun n hn => ⟨f n, hn, rfl⟩
  obtain ⟨x, -, hx⟩ := hS.frequently_exists.mp he
  have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane x) atTop (𝓝 (0 : Plane)) := by
    simpa only [zero_smul, Function.comp_apply] using
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        tendsto_natCast_atTop_atTop).smul_const (toPlane x)
  exact hne (tendsto_nhds_unique_of_frequently_eq hv hzero (hx.mono fun n hn => by rw [hn]))

end OneCornerPocketAux

theorem Route.F132 (hF112 : Stmt.F112) (hF115 : Stmt.F115)
    (hF131 : Stmt.F131) : Stmt.F132 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  obtain ⟨hprob, -, -, -⟩ := hF115 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have : IsProbabilityMeasure (plusMeasure (level C r₁ r₂) P u) := hprob
  obtain ⟨V, hVm, -, hvel, -⟩ := hF112 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have hmem := OneCornerCrossingAux.plusSet_ae_velocity
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1) hvel u
  have hm : MeasurableSet {ξ : State | 0 < inner ℝ (V ξ) u} :=
    measurableSet_lt measurable_const (hVm.inner measurable_const)
  have hplus : NullMeasurableSet (plusSet (level C r₁ r₂) u)
      (crossMeasure (level C r₁ r₂) P) :=
    hm.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.mpr hmem).symm
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    ProbabilityTheory.cond_absolutelyContinuous
  have hevent : ∀ᵐ ξ ∂plusMeasure (level C r₁ r₂) P u, False := by
    filter_upwards [ProbabilityTheory.ae_cond_mem₀ hplus,
      hF131 P hP hμ hC hu ha hb hr₁ hr₂ hord,
      hac.ae_le (OneCornerCrossingAux.ae_crossMeasure_environment
        ((PartA.ae_finite_ancestors P hP (hC r₁ hr₁.1).1.1).and
          (PartA.ae_finite_ancestors P hP (hC r₂ hr₂.1).1.1)))] with ξ hξ hpig hf
    obtain ⟨v, hv, hpos⟩ := hξ.2
    have hne : -v ≠ 0 := by
      intro hz
      have hz' : v = 0 := neg_eq_zero.mp hz
      rw [hz', inner_zero_left] at hpos
      exact (lt_irrefl 0) hpos
    rcases hpig with ⟨z, -, hz⟩ | ⟨z, -, hz⟩
    · apply OneCornerPocketAux.not_frequently_mem_finite_of_scaled_limit hv.1.2 hne (hf.2 z)
      exact hz.mono fun n hn => hn
    · apply OneCornerPocketAux.not_frequently_mem_finite_of_scaled_limit hv.2.2 hne (hf.1 z)
      exact hz.mono fun n hn => hn
  exact hevent.exists.choose_spec

end AhlbergHoffman.A2.PartF
