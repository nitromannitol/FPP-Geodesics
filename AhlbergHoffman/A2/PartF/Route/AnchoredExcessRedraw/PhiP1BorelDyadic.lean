/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.AnchoredExcessRedraw

/-!
# Dyadic windows from the large-window estimate

Shrink the finite-energy constant to the upper
endpoint of the dyadic window, and cover by the large windows. The large-window estimate is
an additional input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessRedrawAux

theorem isA2Constants_of_le {P : Measure Config} [IsProbabilityMeasure P]
    {t δ γ ε : ℝ} (hc : IsA2Constants P t δ γ) (hε : 0 < ε) (hle : ε ≤ δ) :
    IsA2Constants P t ε γ := by
  refine ⟨hc.1, hε, hc.2.2.1, ?_, hc.2.2.2.2⟩
  intro e
  have hm (a : ℝ) : MeasurableSet {ω : Config | (ω e : ℝ) < a} :=
    measurableSet_lt ((measurable_pi_apply e).coe_nnreal_real) measurable_const
  have hmono := condExp_mono (μ := P) (m := otherEdges e)
    ((integrable_const (1 : ℝ)).indicator (hm (t - δ)))
    ((integrable_const (1 : ℝ)).indicator (hm (t - ε)))
    (Filter.Eventually.of_forall (fun ω => Set.indicator_le_indicator_of_subset
      (show {ω : Config | (ω e : ℝ) < t - δ} ⊆ {ω : Config | (ω e : ℝ) < t - ε} from
        fun ω hω => lt_of_lt_of_le hω (sub_le_sub_left hle t)) (fun _ => zero_le_one) ω))
  filter_upwards [hc.2.2.2.1 e, hmono] with ω hδ hh
  exact lt_of_le_of_lt hle (hδ.trans_le hh)

end AnchoredExcessRedrawAux

theorem Route.F639 (hF638 : Stmt.F638) : Stmt.F639 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ w p pp pm hlen hne k hk E₀cl hE₀cl
  let ε : ℝ := (2 : ℝ) ^ (-k)
  have hε : 0 < ε := zpow_pos (by norm_num) _
  have hc' := AnchoredExcessRedrawAux.isA2Constants_of_le hc hε hk
  let W (j : ℕ) : Set Config := {ω | ∃ ρ, E₀cl ω ρ ∧
    (⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) ∈
      Ico (((j : ℝ) * ε / 8 : ℝ) : EReal) (((j : ℝ) * ε / 8 + ε / 8 : ℝ) : EReal)}
  have hnull (j : ℕ) : P (if 2 ≤ j then W j else ∅) = 0 := by
    split
    · exact hF638 P hP hμ hQ hC hJ hO hc' A₀ Ms hMs hA₀ w p pp pm hlen hne j ‹2 ≤ j› E₀cl hE₀cl
    · exact measure_empty
  apply measure_mono_null (t := ⋃ j : ℕ, if 2 ≤ j then W j else ∅) ?_ (measure_iUnion_null hnull)
  intro ω hω
  obtain ⟨ρ, he₀, hlo, hhi⟩ := hω
  let Φ : EReal := ⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)
  have hhalf : (2 : ℝ) ^ (-k - 1) = ε / 2 := by
    rw [zpow_sub₀ (by norm_num)]
    norm_num [ε]
  have htop : Φ ≠ ⊤ := ne_of_lt (hhi.trans (EReal.coe_lt_top _))
  have hbot : Φ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hlo)
  have hcoe : (Φ.toReal : EReal) = Φ := EReal.coe_toReal htop hbot
  have hl : ε / 2 ≤ Φ.toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [hcoe, ← hhalf]
    exact hlo
  let j : ℕ := ⌊Φ.toReal / (ε / 8)⌋₊
  have hjlo : (j : ℝ) ≤ Φ.toReal / (ε / 8) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hjhi : Φ.toReal / (ε / 8) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : 2 ≤ j := by
    have hjreal : (2 : ℝ) ≤ j := by
      have hh : 4 ≤ Φ.toReal / (ε / 8) := (le_div_iff₀ (by positivity)).2 (by linarith)
      have hh' : 4 < (j : ℝ) + 1 := hh.trans_lt hjhi
      linarith
    exact_mod_cast hjreal
  refine mem_iUnion.mpr ⟨j, ?_⟩
  rw [ite_eq_left hj]
  refine ⟨ρ, he₀, ?_, ?_⟩
  · change (((j : ℝ) * ε / 8 : ℝ) : EReal) ≤ Φ
    rw [← hcoe]
    apply EReal.coe_le_coe_iff.mpr
    have hh := (le_div_iff₀ (show 0 < ε / 8 by positivity)).1 hjlo
    linarith
  · change Φ < (((j : ℝ) * ε / 8 + ε / 8 : ℝ) : EReal)
    rw [← hcoe]
    apply EReal.coe_lt_coe_iff.mpr
    have hh := (div_lt_iff₀ (show 0 < ε / 8 by positivity)).1 hjhi
    linarith

end AhlbergHoffman.A2.PartF
