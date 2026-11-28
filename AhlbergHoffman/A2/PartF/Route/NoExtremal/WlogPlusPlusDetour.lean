/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionEvents

/-!
# Reduction to two positive ends

Exclude countably many finite maximal detour events.
All inputs from the rest of the proof are explicit conditional hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Finite maximal detours are null, also under the Palm measure. -/
theorem Route.F528 (hF506 : Stmt.F506) (hF526 : Stmt.F526)
    (hF527 : Stmt.F527) (hF423 : Stmt.F423) (hF203 : Stmt.F203) : Stmt.F528 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ q₀ hq₀
  have : Countable Q := hQ.2.1.to_subtype
  have hnull : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ α β : Q, ∀ Ps : List Vertex,
      IsRationalBin μ Q J α β → IsSimplePathFrom x Ps →
      detourMax ω x (J.openBin μ α β) Ps ∉ Set.Ico (0 : EReal) ⊤ := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro α
    apply ae_all_iff.mpr
    intro β
    apply ae_all_iff.mpr
    intro Ps
    by_cases hb : IsRationalBin μ Q J α β
    · by_cases hp : IsSimplePathFrom x Ps
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hF423 P hP hμ hQ hJ hb x Ps hp)]
          with ω hn _ _
        exact hn
      · exact Filter.Eventually.of_forall fun _ _ hh => (hp hh).elim
    · exact Filter.Eventually.of_forall fun _ hh => (hb hh).elim
  obtain ⟨_, _, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [lift_ae hnull, lift_ae (hF526 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀),
    lift_ae (hF527 P hP hμ hQ hC hJ hO), lift_ae (hF203 P hP hμ hQ)]
    with z hn hs hd hsm hz
  obtain ⟨ω, ρ⟩ := z
  have hspace := palmExt_subset_palmSpace hz.1
  have hρ : ρ ∈ slopeSet P ∩ J.int μ :=
    ⟨(hsm 0 (TwoSidedAux.heavyBigeoSlopes_subset_bigeoSlopes μ J t₀ ω 0 hspace.2.2)).1,
      hspace.1⟩
  obtain ⟨m₁, m₂, α, β, Ps, _, _, hlt, hb, _, hp, _, _, _, hl, hq, hf⟩ := hs ρ hz
  obtain ⟨h0, hbound⟩ := hd ρ hρ (X ω ρ m₁) (X ω ρ m₂) hlt α β Ps hb hp ⟨_, hq⟩ hf hl
  exact hn (X ω ρ m₂) ⟨α, hb.1⟩ ⟨β, hb.2.2.1⟩ Ps hb hp
    ⟨h0, hbound.trans_lt (EReal.coe_lt_top _)⟩

end AhlbergHoffman.A2.PartF
