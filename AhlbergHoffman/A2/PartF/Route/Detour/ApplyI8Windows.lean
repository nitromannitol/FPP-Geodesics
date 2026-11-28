/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartF.Stmt.DetourCost

/-!
# Countably many detour windows and translation

Cover the nonnegative finite values by
half-open windows, then pull the null event back by the lattice shift.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace DetourAux

theorem simplePathFrom_map_sub {x : Vertex} {Pstar : List Vertex}
    (h : IsSimplePathFrom x Pstar) :
    IsSimplePathFrom 0 (Pstar.map fun v => v - x) := by
  have hn := h.1.map (f := fun v => v - x) (sub_left_injective)
  have hc := List.isChain_map_of_isChain (fun v => v - x) (fun a b hab => by
    exact (gridTranslate (-x)).map_rel_iff.mpr hab) h.2
  simpa only [IsSimplePathFrom, List.map_cons, sub_self] using And.intro hn hc

theorem ereal_mem_window {d : EReal} (hd : d ∈ Ico (0 : EReal) ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ j : ℕ, d ∈ Ico (((j : ℝ) * δ / 4 : ℝ) : EReal)
      ((((j : ℝ) * δ / 4 + δ / 4 : ℝ)) : EReal) := by
  have hbot : d ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans_le hd.1)
  have heq := (EReal.coe_toReal (ne_of_lt hd.2) hbot).symm
  have hr : 0 ≤ d.toReal := by
    have hh := hd.1
    rw [heq] at hh
    exact EReal.coe_le_coe_iff.1 hh
  let j : ℕ := ⌊4 * d.toReal / δ⌋₊
  have hj₁ : (j : ℝ) ≤ 4 * d.toReal / δ := Nat.floor_le (by positivity)
  have hj₂ : 4 * d.toReal / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hδ] at hj₁
  rw [div_lt_iff₀ hδ] at hj₂
  refine ⟨j, ?_, ?_⟩
  · rw [heq]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · rw [heq]
    exact EReal.coe_lt_coe_iff.2 (by linarith)

end DetourAux

theorem Route.F423 (hF422 : Stmt.F422) (hF403 : Stmt.F403) : Stmt.F423 := by
  intro P _ hP μ hμ Q hQ J hJ α β hI x Pstar hPstar
  obtain ⟨t₀, δ₀, γ, hc⟩ := (hasDownwardFiniteEnergy_iff P).1 hP.downwardFiniteEnergy
  have hpath := DetourAux.simplePathFrom_map_sub hPstar
  have hnull : P {ω | detourMax ω 0 (J.openBin μ α β)
      (Pstar.map fun v => v - x) ∈ Ico (0 : EReal) ⊤} = 0 := by
    refine measure_mono_null (t := ⋃ j : ℕ, {ω | detourMax ω 0 (J.openBin μ α β)
      (Pstar.map fun v => v - x) ∈ Ico (((j : ℝ) * δ₀ / 4 : ℝ) : EReal)
        ((((j : ℝ) * δ₀ / 4 + δ₀ / 4 : ℝ)) : EReal)}) ?_ ?_
    · intro ω hω
      obtain ⟨j, hj⟩ := DetourAux.ereal_mem_window hω hc.2.1
      exact mem_iUnion.2 ⟨j, hj⟩
    · exact measure_iUnion_null fun j => hF422 P hP hμ hQ hJ hI _ hpath hc
        ((j : ℝ) * δ₀ / 4) (mul_nonneg (Nat.cast_nonneg j) hc.2.1.le |> fun h => div_nonneg h (by norm_num))
  have hpre := (hP.ergodic.1 x).quasiMeasurePreserving.preimage_null hnull
  simpa only [preimage_ofPred_eq, hF403] using hpre

end AhlbergHoffman.A2.PartF
