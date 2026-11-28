/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.PlusMeasure
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The conditional crossing probability measure

Normalize the restriction to the positive velocity set.
A measurable velocity identifies this set modulo null sets; invariance therefore
passes to the conditional measure, as do almost sure inversion and absolute continuity.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

theorem map_cond_eq_of_ae_invariant {α : Type*} [MeasurableSpace α]
    {M : Measure α} {T : α → α} (hT : AEMeasurable T M) (hm : M.map T = M)
    {E : Set α} (hE : NullMeasurableSet E M)
    (hinv : ∀ᵐ x ∂M, T x ∈ E ↔ x ∈ E) :
    AEMeasurable T M[|E] ∧ (M[|E]).map T = M[|E] := by
  have he := hE.toMeasurable_ae_eq
  have hpull : ∀ᵐ x ∂M, (T x ∈ toMeasurable M E ↔ T x ∈ E) :=
    ae_of_ae_map hT (by rw [hm]; exact Filter.eventuallyEqSet_iff.mp he)
  have hpre : T ⁻¹' toMeasurable M E =ᵐ[M] toMeasurable M E := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hpull, hinv, Filter.eventuallyEqSet_iff.mp he] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hres : (M.restrict E).map T = M.restrict E := by
    calc
      (M.restrict E).map T = (M.restrict (toMeasurable M E)).map T := by
        rw [Measure.restrict_congr_set he]
      _ = (M.restrict (T ⁻¹' toMeasurable M E)).map T := by
        rw [Measure.restrict_congr_set hpre]
      _ = (M.map T).restrict (toMeasurable M E) :=
        (Measure.restrict_map_of_aemeasurable hT (measurableSet_toMeasurable M E)).symm
      _ = M.restrict E := by rw [hm, Measure.restrict_congr_set he]
  refine ⟨hT.mono_ac cond_absolutelyContinuous, ?_⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ hT.restrict, hres]

end OneCornerCrossingAux

theorem Route.F115 (hF105 : Stmt.F105) (hF106 : Stmt.F106) (hF107 : Stmt.F107)
    (hF112 : Stmt.F112) (hF114 : Stmt.F114) : Stmt.F115 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  obtain ⟨hfin, hbound⟩ := hF105 P hP hC hr₁.1 hr₂.1
  obtain ⟨hpos, hinv⟩ := hF114 P hP hμ hC hu ha hb hr₁ hr₂ hord
  obtain ⟨V, hVm, -, hvel, -⟩ := hF112 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have hmem := OneCornerCrossingAux.plusSet_ae_velocity
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁.1 hr₂.1) hvel u
  have hmeas : MeasurableSet {ξ : State | 0 < inner ℝ (V ξ) u} :=
    measurableSet_lt measurable_const (hVm.inner measurable_const)
  have hplus : NullMeasurableSet (plusSet (level C r₁ r₂) u)
      (crossMeasure (level C r₁ r₂) P) :=
    hmeas.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.mpr hmem).symm
  obtain ⟨hS, hR⟩ := hF107 P hP hC hr₁.1 hr₂.1
  have hac : plusMeasure (level C r₁ r₂) P u ≪ crossMeasure (level C r₁ r₂) P :=
    cond_absolutelyContinuous
  refine ⟨cond_isProbabilityMeasure_of_finite hpos.ne' (measure_ne_top _ _),
    ⟨OneCornerCrossingAux.map_cond_eq_of_ae_invariant hS.1 hS.2 hplus
        (hinv.mono fun _ h => h.1),
      OneCornerCrossingAux.map_cond_eq_of_ae_invariant hR.1 hR.2 hplus
        (hinv.mono fun _ h => h.2)⟩,
    hac.ae_le (hF106 P hP hC hr₁.1 hr₂.1), ?_⟩
  exact (hac.map State.coord_measurable.fst).trans
    ((Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _))

end AhlbergHoffman.A2.PartF
