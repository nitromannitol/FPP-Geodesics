/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable

/-!
# The measurable graph of bigeodesic slopes

On a common measurable full event, the characterization of slopes by nonempty bins expresses
membership as a countable intersection of implications. Their antecedents
are open coordinate intervals, and the Borel nonemptiness statement makes their consequents measurable.
The conclusion is conditional only on the two stated inputs.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

theorem Route.F306 (hF303 : Stmt.F303) (hF305 : Stmt.F305) : Stmt.F306 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  classical
  obtain ⟨Ω, hΩm, hΩae, hbin⟩ := hF303 P hP hμ hQ hC hJ
  obtain ⟨E, hEae, hEm, hE⟩ := (hF305 P hP hμ hQ hC hJ).exists_measurable_mem
  refine ⟨Ω ∩ E, hΩm.inter hEm, ?_, ?_⟩
  · filter_upwards [hΩae, hEae] with ω hω he
    exact ⟨hω, he⟩
  intro x
  let B := {ab : Slope × Slope | IsRationalBin μ Q J ab.1 ab.2}
  have hBc : B.Countable := by
    apply (hQ.2.1.prod hQ.2.1).mono
    intro ab hab
    exact ⟨hab.1, hab.2.2.1⟩
  have hr : Measurable (fun p : Config × Slope => Chart.r p.2) :=
    OneSidedLimitsAux.continuous_r.measurable.comp measurable_snd
  have hm : MeasurableSet
      (⋂ ab ∈ B, {p : Config × Slope |
        ¬ (Chart.r ab.1 < Chart.r p.2 ∧ Chart.r p.2 < Chart.r ab.2) ∨
        p.1 ∈ Ω ∧ (Qbi₀ p.1 x (J.openBin μ ab.1 ab.2)).Nonempty}) := by
    apply MeasurableSet.biInter hBc
    intro ab hab
    have hn := (hbin x ab.1 ab.2 hab [] ⟨by simp, by simp⟩).1
    exact ((measurableSet_lt measurable_const hr).inter
      (measurableSet_lt hr measurable_const)).compl.union (hn.preimage measurable_fst)
  have hm' := ((hΩm.inter hEm).preimage measurable_fst).inter
    ((OneSidedLimitsAux.measurableSet_chart_int μ J).preimage measurable_snd |>.inter hm)
  convert hm' using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  constructor
  · rintro ⟨hω, hρ, hs⟩
    refine ⟨hω, hρ, ?_⟩
    intro ab hab
    by_cases hh : Chart.r ab.1 < Chart.r p.2 ∧ Chart.r p.2 < Chart.r ab.2
    · exact Or.inr ⟨hω.1, (hE p.1 hω.2 x p.2 hρ).mp hs
        ab.1 ⟨hab.1, hab.2.1⟩ ab.2 ⟨hab.2.2.1, hab.2.2.2.1⟩ hh.1 hh.2⟩
    · exact Or.inl hh
  · rintro ⟨hω, hρ, hall⟩
    refine ⟨hω, hρ, (hE p.1 hω.2 x p.2 hρ).mpr ?_⟩
    intro a ha b hb h₁ h₂
    have hab : (a, b) ∈ B := ⟨ha.1, ha.2, hb.1, hb.2, h₁.trans h₂⟩
    exact ((hall (a, b) hab).resolve_left (not_not.mpr ⟨h₁, h₂⟩)).2

end AhlbergHoffman.A2.PartF
