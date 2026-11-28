/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.BorelCount

/-!
# Borel jump-selected output events

Enumerate the nonzero jumps, pull back the joint Borel
coordinates, and apply the deterministic finite-family count on the full event of the jump isolation.
No regularity of the limit shape is added.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpSelAux

/-- The Borel jump-selected output events, conditional only on the stated isolation and further inputs. -/
theorem jumpOutputBorel (hiso : JumpIsolation) (hF534 : Stmt.F534)
    (hF222 : Stmt.F222) : JumpOutputBorel := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  classical
  obtain ⟨U, dom, ρ, hU, hUa, hdom, hρ, hen⟩ := hF534 P hP hμ hQ hC hJ hO
  obtain ⟨E, hE, hPE, hjoint⟩ := hF222 P hP hμ hQ hC hJ hO
  obtain ⟨V, hV, hPV, hv⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate
    (hiso P hP hμ hQ hC hJ hO)
  let M := U ∩ E ∩ V
  have hM : MeasurableSet M := (hU.inter hE).inter hV
  have hPM : P M = 1 := (mem_ae_iff_prob_eq_one hM).1 (by
    filter_upwards [hUa, ae_iff.2 hPE, (mem_ae_iff_prob_eq_one hV).2 hPV] with ω hu he hv
    exact ⟨⟨hu, he⟩, hv⟩)
  refine ⟨M, hM, hPM, ?_⟩
  intro a b x r₁ r₂ κ L₀ L n hκ hL₀ hL
  constructor
  · intro e
    let f := fun ω σ => (r₁ : ℝ) < Chart.r σ ∧ Chart.r σ < (r₂ : ℝ) ∧
      κ < |O.Bp σ ω a b - O.Bm σ ω a b| ∧
      AnchoredExcessRedrawAux.outputCondition O x L n e ω σ
    have hf : MeasurableSet {v : E × ↥(slopeSet P ∩ J.int μ) | f v.1 v.2} := by
      have hc : Measurable (fun v : E × ↥(slopeSet P ∩ J.int μ) => Chart.r v.2) :=
        OneSidedLimitsAux.continuous_r.measurable.comp (measurable_subtype_coe.comp measurable_snd)
      exact (measurableSet_lt measurable_const hc).inter
        ((measurableSet_lt hc measurable_const).inter
          ((measurableSet_lt measurable_const
            (continuous_abs.measurable.comp ((hjoint a b).2.2.1.sub (hjoint a b).2.2.2.1))).inter
              (AnchoredExcessRedrawAux.measurableSet_output_coordinates x (hjoint x x).1 L n e)))
    have hm (m : ℕ) : MeasurableSet {ω | ω ∈ M ∩ dom m ∧ f ω (ρ m ω)} := by
      let K := M ∩ dom m
      have hK : MeasurableSet K := hM.inter (hdom m)
      have hmem (ω : K) : ρ m ω ∈ slopeSet P ∩ J.int μ := by
        apply jumpSet_subset P μ J O ω
        rw [(hen ω ω.property.1.1.1).1]
        exact ⟨m, ω.property.2, rfl⟩
      let pair : K → E × ↥(slopeSet P ∩ J.int μ) := fun ω =>
        (⟨ω.val, ω.property.1.1.2⟩, ⟨ρ m ω, hmem ω⟩)
      have hpair : Measurable pair := measurable_subtype_coe.subtype_mk.prodMk
        (((hρ m).comp measurable_subtype_coe).subtype_mk)
      have hh := MeasurableSet.subtype_image hK (hf.preimage hpair)
      convert hh using 1
      ext ω
      constructor
      · rintro ⟨hk, hfw⟩
        exact ⟨⟨ω, hk⟩, hfw, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.property, hv⟩
    have heq : M ∩ jumpOutput P μ J O a b x r₁ r₂ κ L₀ L n e =
        {ω | (passageTime ω a b : ℝ) ≤ L₀} ∩
          ⋃ m, {ω | ω ∈ M ∩ dom m ∧ f ω (ρ m ω)} := by
      ext ω
      constructor
      · rintro ⟨hω, ht, σ, hσ, hlo, hhi, hj, ho⟩
        have hjs : σ ∈ jumpSet P μ J O ω := by
          refine ⟨hσ.1, hσ.2, ?_⟩
          intro heq
          have hab : O.Bp σ ω a b = O.Bm σ ω a b := congrFun (congrFun heq a) b
          rw [hab, sub_self, abs_zero] at hj
          exact (not_lt_of_ge hκ.le) hj
        rw [(hen ω hω.1.1).1] at hjs
        obtain ⟨m, hm, hms⟩ := hjs
        refine ⟨ht, mem_iUnion.mpr ⟨m, ⟨hω, hm⟩, ?_⟩⟩
        simpa only [f, hms] using And.intro hlo (And.intro hhi (And.intro hj ho))
      · rintro ⟨ht, hh⟩
        obtain ⟨m, ⟨hω, hm⟩, hfm⟩ := mem_iUnion.mp hh
        have hjs : ρ m ω ∈ jumpSet P μ J O ω := by
          rw [(hen ω hω.1.1).1]
          exact ⟨m, hm, rfl⟩
        exact ⟨hω, ht, ρ m ω, jumpSet_subset P μ J O ω hjs, hfm⟩
    rw [heq]
    exact (measurableSet_le (Shape.measurable_passageTime_real a b) measurable_const).inter
      (MeasurableSet.iUnion hm)
  · intro ω hω F hF
    have hi := hv ω hω.2 a b κ hκ
    exact jump_output_card_of_finite hκ hL₀ hL hi.1 hi.2.1 F hF

end JumpSelAux
end AhlbergHoffman.A2.PartF
