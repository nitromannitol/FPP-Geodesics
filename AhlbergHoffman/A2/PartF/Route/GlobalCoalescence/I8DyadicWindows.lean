/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.PhiP1BorelDyadic

/-!
# Dyadic noncoalescence windows

Shrink the finite-energy constant to the upper
endpoint of the dyadic window and cover by large windows. The large-window
statement is an additional input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- A countable cover by large windows for a smaller energy constant. -/
theorem Route.F650 (hF649 : Stmt.F649) : Stmt.F650 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ x₁ x₂ w₀ P₂ k hk Encl hEncl
  let ε : ℝ := (2 : ℝ) ^ (-k)
  have hε : 0 < ε := zpow_pos (by norm_num) _
  have hc' := AnchoredExcessRedrawAux.isA2Constants_of_le hc hε hk
  let W (j : ℕ) : Set Config := {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B₂ ∧
    (⨆ z ∈ range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)) ∈
      Ico (((j : ℝ) * ε / 8 : ℝ) : EReal) (((j : ℝ) * ε / 8 + ε / 8 : ℝ) : EReal)}
  have hnull (j : ℕ) : P (if 2 ≤ j then W j else ∅) = 0 := by
    split
    · exact hF649 P hP hμ hQ hC hJ hO hc' A₀ Ms hMs hA₀ x₁ x₂ w₀ P₂ j ‹2 ≤ j› Encl hEncl
    · exact measure_empty
  apply measure_mono_null (t := ⋃ j : ℕ, if 2 ≤ j then W j else ∅) ?_ (measure_iUnion_null hnull)
  intro ω hω
  obtain ⟨ρ, B₂, he₀, hB₂, hlo, hhi⟩ := hω
  let Φ : EReal := ⨆ z ∈ range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B₂ x₁ z : ℝ) : EReal)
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
  refine ⟨ρ, B₂, he₀, hB₂, ?_, ?_⟩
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
