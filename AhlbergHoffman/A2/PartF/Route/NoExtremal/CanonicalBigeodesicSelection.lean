/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.CanonicalBigeodesicCode
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain

/-!
# Measurable canonical bigeodesics

Measurable finite-window extension events define a
family of paired step codes. The measurable selection theorem for
finite alphabets chooses a code; compactness in every surrounding rational
bin and the singleton intersection of slope bins identify its slope.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open NoExtremalAux

/-- A Borel coordinatewise selection with the prescribed Palm slope. -/
theorem Route.F518 (hF301 : Stmt.F301) (hF303 : Stmt.F303) (hF304 : Stmt.F304)
    (hF203 : Stmt.F203) (hF213 : Stmt.F213) : Stmt.F518 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O _ t₀ δ₀ γ _ H₀ _ X _ R _
  obtain ⟨Ω, hΩm, hΩae, hbin⟩ := hF303 P hP hμ hQ hC hJ.isChartArc
  let B := {ab : Slope × Slope | IsRationalBin μ Q J ab.1 ab.2}
  have hBc : B.Countable := by
    apply (hQ.2.1.prod hQ.2.1).mono
    intro ab hab
    exact ⟨hab.1, hab.2.2.1⟩
  let E (k : ℕ) (u : Fin (k + 1) → Fin 16) : Set (Config × Slope) :=
    ⋂ ab ∈ B, {z | ¬ (Chart.r ab.1 < Chart.r z.2 ∧ Chart.r z.2 < Chart.r ab.2) ∨
      z.1 ∈ Ω ∧ ∃ q ∈ Qbi₀ z.1 0 (J.openBin μ ab.1 ab.2),
        ∀ j ∈ stepWindow k, q j = twoArmPath (extendStepWord k u) j}
  have hr : Measurable (fun z : Config × Slope => Chart.r z.2) :=
    OneSidedLimitsAux.continuous_r.measurable.comp measurable_snd
  have hE : ∀ k u, MeasurableSet (E k u) := by
    intro k u
    apply MeasurableSet.biInter hBc
    intro ab hab
    have hn := (hbin 0 ab.1 ab.2 hab [] ⟨by simp, by simp⟩).2.2
      (stepWindow k) (twoArmPath (extendStepWord k u))
    exact ((measurableSet_lt measurable_const hr).inter
      (measurableSet_lt hr measurable_const)).compl.union (hn.preimage measurable_fst)
  let F : Config × Slope → Set (ℕ → Fin 16) := fun z =>
    {ξ | ∀ k, z ∈ E k (fun i => ξ i)}
  obtain ⟨ξ, hξ, hsel⟩ := Bigeo.Part1.exists_measurable_lexLeast_sel
    (F := F) ⟨E, hE, fun _ => rfl⟩
  refine ⟨fun z => twoArmPath (ξ z), ?_, fun j => measurable_twoArmPath hξ j⟩
  have hcomp : ∀ᵐ ω ∂P, ∀ a ∈ Q, ∀ b ∈ Q, IsRationalBin μ Q J a b →
      IsCompact (Qbi₀ ω 0 (J.openBin μ a b)) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro a ha
    apply (ae_ball_iff hQ.2.1).mpr
    intro b hb
    by_cases hbin : IsRationalBin μ Q J a b
    · filter_upwards [hF301 P hP hμ hQ hC hJ.isChartArc hbin] with ω h _
      exact h 0 [] (by simp [IsSimplePathFrom])
    · exact Filter.Eventually.of_forall fun _ h => (hbin h).elim
  filter_upwards [hΩae, hcomp, hF203 P hP hμ hQ] with ω hω hcompact hs ρ hz
  have hp := palmExt_subset_palmSpace hz
  have hρJ := hp.1
  obtain ⟨_, e, he, ht, q, hq, hb, hu⟩ := hp.2.2
  have hsm := hs 0 ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hb⟩
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsm, hρJ⟩
  obtain ⟨η, hη⟩ := exists_twoArmPath (Qbi.isBigeodesic hq) (Qbi.zero hq)
  have hηF : η ∈ F (ω, ρ) := by
    intro k
    apply mem_iInter.mpr
    intro ab
    apply mem_iInter.mpr
    intro hab
    by_cases hh : Chart.r ab.1 < Chart.r ρ ∧ Chart.r ρ < Chart.r ab.2
    · refine Or.inr ⟨hω, q, ?_, ?_⟩
      · exact mem_Qbi₀.2 ⟨Qbi.zero hq, Qbi.injective hq, Qbi.isBigeodesic hq,
          ρ, ⟨Chart.int_subset_arc μ J hρJ, hh.1, hh.2⟩, hb⟩
      · intro j hj
        rw [twoArmPath_extend η k hj, hη]
    · exact Or.inl hh
  have hchosen := (hsel (ω, ρ) ⟨η, hηF⟩).1
  have hall : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
      twoArmPath (ξ (ω, ρ)) ∈ Qbi₀ ω 0 (J.openBin μ a b) := by
    intro a ha b hb har hrb
    have hab : IsRationalBin μ Q J a b := ⟨ha.1, ha.2, hb.1, hb.2, har.trans hrb⟩
    apply mem_compact_of_stepWindows (hcompact a ha.1 b hb.1 hab)
    intro k
    have hm := mem_iInter.mp (mem_iInter.mp (hchosen k) (a, b)) hab
    exact (hm.resolve_left (not_not.mpr ⟨har, hrb⟩)).2
  obtain ⟨a, ha, -, har⟩ := hacc.1.2.2 1 zero_lt_one
  obtain ⟨b, hb, hrb, -⟩ := hacc.2.2.2 1 zero_lt_one
  have hbase := hall a ha b hb har hrb
  obtain ⟨σ, hσ, hlin⟩ := (mem_Qbi₀.1 hbase).2.2.2
  have hσD := (hs 0 ⟨twoArmPath (ξ (ω, ρ)), Qbi.injective hbase,
    Qbi.isBigeodesic hbase, Qbi.zero hbase, hlin⟩).1
  have heq : σ = ρ := by
    have hinter := (hF304 P hP hμ hQ hJ.isChartArc hρJ).1 hsm.1
    have hm : σ ∈ {ρ} := hinter ▸ (show σ ∈ {σ | σ ∈ slopeSet P ∧
      ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
        Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b} from by
      refine ⟨hσD, ?_⟩
      intro a ha b hb har hrb
      obtain ⟨τ, hτ, hτlin⟩ := (mem_Qbi₀.1 (hall a ha b hb har hrb)).2.2.2
      exact (PartA.busemannLinearTo_unique hlin hτlin) ▸ hτ)
    exact hm
  subst σ
  exact ⟨mem_Qbi₀.2 ⟨Qbi.zero hbase, Qbi.injective hbase, Qbi.isBigeodesic hbase,
    ρ, hρJ, hlin⟩, hlin⟩

end AhlbergHoffman.A2.PartF
