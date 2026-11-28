/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockCuts
public import AhlbergHoffman.Strict.Roads.BlockMeasurable
public import AhlbergHoffman.Strict.Roads.Measurable

/-! # Rescaling a nominal clock by a fixed positive integer -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Roads

def scaleClock (p : ParametrizedWalk) (m : ℕ+) : ParametrizedWalk := by
  have hm : (0 : ℝ) < m := by positivity
  let c : C(ℝ, ℝ) := ⟨fun u => p.1.2 u / m, by fun_prop⟩
  refine ⟨(p.1.1, c), p.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y h => (div_le_div_iff_of_pos_right hm).2 (p.2.2.1 h)
  · apply (show Monotone c from fun x y h => (div_le_div_iff_of_pos_right hm).2 (p.2.2.1 h)).tendsto_atBot_atBot
    intro b
    obtain ⟨u, hu⟩ := clock_surjective p (b * m)
    exact ⟨u, by change p.1.2 u / m ≤ b; rw [hu, mul_div_cancel_right₀ _ hm.ne']⟩
  · apply (show Monotone c from fun x y h => (div_le_div_iff_of_pos_right hm).2 (p.2.2.1 h)).tendsto_atTop_atTop
    intro b
    obtain ⟨u, hu⟩ := clock_surjective p (b * m)
    exact ⟨u, by change b ≤ p.1.2 u / m; rw [hu, mul_div_cancel_right₀ _ hm.ne']⟩
  · intro a b
    apply (p.2.2.2.2.2.1 (a * m) (b * m)).subset
    intro i hi
    exact ⟨(div_le_iff₀ hm).1 hi.1, (le_div_iff₀ hm).1 hi.2⟩
  · change p.1.2 (-1) / m < 0
    apply (div_lt_iff₀ hm).2
    simpa only [zero_mul] using p.2.2.2.2.2.2.1
  · exact div_nonneg p.2.2.2.2.2.2.2 hm.le

theorem scaleClock_cutParameter (p : ParametrizedWalk) (m : ℕ+) (t : ℝ) :
    cutParameter (scaleClock p m) t = cutParameter p (t * m) := by
  have hm : (0 : ℝ) < m := by positivity
  apply le_antisymm
  · apply (cutParameter_le_iff _ _ _).2
    change t ≤ p.1.2 (cutParameter p (t * m)) / m
    rw [clock_cutParameter, mul_div_cancel_right₀ _ hm.ne']
  · apply (cutParameter_le_iff _ _ _).2
    have hh := clock_cutParameter (scaleClock p m) t
    change p.1.2 (cutParameter (scaleClock p m) t) / m = t at hh
    exact ((div_eq_iff hm.ne').1 hh).ge

theorem measurable_scaleClock {Ω : Type*} [MeasurableSpace Ω] {R : Ω → ParametrizedWalk}
    (hR : Measurable (fun ω => (R ω).1)) (m : ℕ+) :
    Measurable (fun ω => (scaleClock (R ω) m).1) := by
  apply (measurable_fst.comp hR).prodMk
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact ((ContinuousMap.measurable_eval u).comp (measurable_snd.comp hR)).div_const _

theorem scaleClock_strictMono {p : ParametrizedWalk} (hp : StrictMono p.1.2) (m : ℕ+) :
    StrictMono (scaleClock p m).1.2 :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (show (0 : ℝ) < m by positivity)).2 (hp h)

end AhlbergHoffman.Strict.Roads
