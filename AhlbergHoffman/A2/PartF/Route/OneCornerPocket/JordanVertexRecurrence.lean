/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerPocket.JordanVertexDrift
public import AhlbergHoffman.A2.PartE.Infra.Atkinson.Inverse
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingMeasure
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Induced recurrence of the corner drift

Represent the backward crossing map by a
preserving measurable equivalence, identify its zero conditional drift using
the sublinear drift along the crossing sequence, and apply induced recurrence to the measurable passage-time sublevel sets.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerPocketAux

theorem measurable_reference_passageTime (A : Config → Vertex → ℝ) :
    Measurable (fun ξ : State => (passageTime ξ.ω (xMinus A ξ 0) (xPlus A ξ 0) : ℝ)) := by
  have hm : Measurable (fun z : Config × (Vertex × Vertex) =>
      (passageTime z.1 z.2.1 z.2.2 : ℝ)) :=
    measurable_from_prod_countable_left fun p => Shape.measurable_passageTime_real p.1 p.2
  have hx : Measurable (fun ξ : State => xMinus A ξ 0) :=
    (measurable_of_countable (fun qi : Vertex × Fin 4 => corner qi.1 qi.2)).comp
      State.coord_measurable.snd.snd
  have hy : Measurable (fun ξ : State => xPlus A ξ 0) :=
    (measurable_of_countable (fun qi : Vertex × Fin 4 => corner qi.1 (qi.2 + 1))).comp
      State.coord_measurable.snd.snd
  exact hm.comp (State.coord_measurable.fst.prodMk (hx.prodMk hy))

end OneCornerPocketAux

theorem Route.F120 (hF108 : Stmt.F108) (hF115 : Stmt.F115) (hF116 : Stmt.F116)
    (hF117 : Stmt.F117) (hF118 : Stmt.F118) : Stmt.F120 := by
  intro P _ hP μ hμ C hC p u hu a b r₁ r₂ ha hb hr₁ hr₂ hord
  obtain ⟨hprob, hmaps, hinv, -⟩ := hF115 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have : IsProbabilityMeasure (plusMeasure (level C r₁ r₂) P u) := hprob
  let ν := plusMeasure (level C r₁ r₂) P u
  let R := crossBack (level C r₁ r₂)
  let f := drift C r₁ r₂ a
  obtain ⟨T, hT, he, -⟩ := OneCornerCrossingAux.exists_equiv_of_ae_inverse
    hmaps.2.1 hmaps.1.1 hmaps.2.2 hmaps.1.2 (hinv.mono fun ξ h => h.symm)
  have hi := OneCornerCrossingAux.ae_iterates_eq hT.quasiMeasurePreserving he
  have hf : Integrable f ν := (hF116 P hP hμ hC hu ha hb hr₁ hr₂ hord).1
  have hs := hF117 P hP hμ hC hu ha hb hr₁ hr₂ hord
  have hz : ν[f | MeasurableSpace.invariants (T : State → State)] =ᵐ[ν] 0 := by
    apply PartE.condExp_invariants_ae_eq_zero_of_tendsto hT hf
    filter_upwards [hi, hs, hF118 P hP hμ hC hu ha hb hr₁ hr₂ hord] with ξ hix hsx hl
    refine hl.congr fun n => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [← hsx n]
    congr 1
    exact Finset.sum_congr rfl fun j hj => congrArg f (hix j).symm
  let U (M : ℕ) : Set State :=
    {ξ | (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ 0) : ℝ) ≤ M}
  have hU (M : ℕ) : MeasurableSet (U M) :=
    measurableSet_le (OneCornerPocketAux.measurable_reference_passageTime _) measurable_const
  have hAt (M : ℕ) : ∀ᵐ ξ ∂ν, ξ ∈ U M →
      ∃ᶠ n : ℕ in atTop, T^[n] ξ ∈ U M ∧ |∑ j ∈ Finset.range n, f (T^[j] ξ)| < 1 :=
    PartE.induced_atkinson_of_inverse hT (hT.symm T) T.left_inv T.right_inv hf hz (hU M) one_pos
  have hac : ν ≪ crossMeasure (level C r₁ r₂) P := ProbabilityTheory.cond_absolutelyContinuous
  filter_upwards [ae_all_iff.mpr hAt, hi, hs,
    hac.ae_le (hF108 P hP hC hr₁.1 hr₂.1)] with ξ hat hix hsx horb
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge
    (passageTime ξ.ω (xMinus (level C r₁ r₂) ξ 0) (xPlus (level C r₁ r₂) ξ 0) : ℝ)
  have hm : ξ ∈ U (M₀ + 1) := hM₀.trans (by exact_mod_cast Nat.le_succ M₀)
  have hfreq := (hat (M₀ + 1) hm).and_eventually (eventually_ge_atTop 1)
  obtain ⟨N, hN, hNk⟩ := Filter.extraction_of_frequently_atTop hfreq
  refine ⟨M₀ + 1, Nat.le_add_left 1 M₀, N, hN, (hNk 0).2, fun k => ⟨hm, ?_, ?_⟩⟩
  · have ht := (hNk k).1.1
    rw [hix (N k)] at ht
    obtain ⟨hω, hx⟩ := horb.2 (N k)
    obtain ⟨-, hm', hp'⟩ := hx 0
    change (passageTime _ _ _ : ℝ) ≤ _ at ht
    rw [hω, hm', hp', passageTime_latticeShift, sub_add_cancel, sub_add_cancel, zero_sub] at ht
    exact ht
  · have ht := (hNk k).1.2
    have hsum : ∑ j ∈ Finset.range (N k), f (T^[j] ξ) =
        ∑ j ∈ Finset.range (N k), f (R^[j] ξ) :=
      Finset.sum_congr rfl fun j hj => congrArg f (hix j)
    rw [hsum, hsx (N k), abs_sub_comm] at ht
    exact ht

end AhlbergHoffman.A2.PartF
