/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Switches
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionHits

/-! # The transition switches

At a common physical vertex the calibrations of two marked roads cancel.

The transition world `(o, side, i)` has start `i • period`. Its entry and exit roads are the
common primary baseline (lift `0`) and the common spare baseline (lift `10 s`), which are their
own label roads in that world (`road_reuse`). On the event that both meetings are physical
common vertices (the transition meetings), the switch at a meeting of a label road `c` (lift `ℓ`)
with wall `j` is, as for the switches at the primary cuts, the label errors of the two enclosing
marked cuts, two partial defects and two fractions of corrected periods. The road's enclosing cut is
`j − 1` or `j` (road clock within `8r` of `j`); the wall's is one of `m − 2, …, m + 1` with
`m = ⌊ℓ⌋` (wall clock within `(1+s)8r` of `ℓ − φ_j/m`). The chain
`c_{j−1}, c_j, W_m, W_{m−1}, W_{m−2}` and `W_m, W_{m+1}` consists of phased neighbours of the
transition world: consecutive cuts, and `c_j ~ W_⌊ℓ⌋` (`wall_neighbours`, the road's label `j`
having mesh point `(j − i, ℓ)`). So each switch has mean at most
`(5K + 6 + 6(1 + K)) β = (12 + 11K) β` (the label comparison for the five increments, the period
defect mean `β`, the corrected period bound for the periods), and `C = 24 + 22K`. The label
comparison enters only through the explicit premise of `transitionSwitch_bound_of`.

`spelledTransitionSwitch` is `transitionSwitch` of `Closure/Improvement/Transitions.lean` with
`labelInterpolated`, `entryCopy`, `exitCopy`, `entryRoad`, `exitRoad`, `entryLift`, `exitLift`,
`firstMeeting` and `lastMeeting` unfolded; the two agree definitionally.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary

open Integrator Recipes Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

theorem floor_mem_four {x : ℝ} {m : ℤ} (h1 : (m : ℝ) - 2 ≤ x) (h2 : x < (m : ℝ) + 2) :
    ⌊x⌋ = m - 2 ∨ ⌊x⌋ = m - 1 ∨ ⌊x⌋ = m ∨ ⌊x⌋ = m + 1 := by
  have a : m - 2 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; exact h1)
  have b : ⌊x⌋ < m + 2 := Int.floor_lt.mpr (by push_cast; exact h2)
  omega

theorem le_four_of_mem {f : ℤ → ℝ} {k m : ℤ}
    (hk : k = m - 2 ∨ k = m - 1 ∨ k = m ∨ k = m + 1) (hf : ∀ k, 0 ≤ f k) :
    f k ≤ f (m - 2) + f (m - 1) + f m + f (m + 1) := by
  rcases hk with e | e | e | e <;> rw [e] <;>
    linarith [hf (m - 2), hf (m - 1), hf m, hf (m + 1)]

/-- The label-error chain `x ∈ {a0, a1}` to `y ∈ {a2, a3, a4, a5}` through
`a0, a1, a2, a3, a4` and `a2, a5`. -/
theorem abs_chain5_le {a0 a1 a2 a3 a4 a5 x y : ℝ} (hx : x = a0 ∨ x = a1)
    (hy : y = a4 ∨ y = a3 ∨ y = a2 ∨ y = a5) :
    |x - y| ≤ |a1 - a0| + |a2 - a1| + |a3 - a2| + |a4 - a3| + |a5 - a2| := by
  rcases hx with hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy, abs_le] <;>
    constructor <;>
    linarith [le_abs_self (a1 - a0), neg_abs_le (a1 - a0), le_abs_self (a2 - a1),
      neg_abs_le (a2 - a1), le_abs_self (a3 - a2), neg_abs_le (a3 - a2), le_abs_self (a4 - a3),
      neg_abs_le (a4 - a3), le_abs_self (a5 - a2), neg_abs_le (a5 - a2)]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The envelope of the switch between label road `c` (enclosing cuts `j − 1, j`) and wall `j`
(enclosing cuts `m − 2, …, m + 1`) of world `w`: five I1 increments, six period defects and six
corrected periods. -/
def meetEnvelope (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (j m : ℤ) (ω : I.Ω) : ℝ :=
  (|labelIncrement hPF hp hMoment hμ I (w, c, j - 1, 0) (w, c, j, 0) ω| +
      |labelIncrement hPF hp hMoment hμ I (w, c, j, 0) (w, Gauges.wallCopy I w j, m, 0) ω| +
      |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0)
        (w, Gauges.wallCopy I w j, m, 0) ω| +
      |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 2, 0)
        (w, Gauges.wallCopy I w j, m - 1, 0) ω| +
      |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0)
        (w, Gauges.wallCopy I w j, m + 1, 0) ω|) +
    (labelDefect hPF hp hMoment hμ I w c (j - 1) ω + labelDefect hPF hp hMoment hμ I w c j ω +
      labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w j) (m - 2) ω +
      labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w j) (m - 1) ω +
      labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w j) m ω +
      labelDefect hPF hp hMoment hμ I w (Gauges.wallCopy I w j) (m + 1) ω) +
    (|labelPeriod hPF hp hMoment hμ I w c (j - 1) ω| + |labelPeriod hPF hp hMoment hμ I w c j ω| +
      |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) (m - 2) ω| +
      |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) (m - 1) ω| +
      |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) m ω| +
      |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) (m + 1) ω|)

/-- Pathwise envelope of the switch between label road `c` and wall `j` of world `w` at a common
vertex: occurrence `a` of the road, occurrence `b` of the wall. -/
theorem abs_meetSwitch_le (I : Run P p S) (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize)
    (j m : ℤ) (ω : I.Ω) (a b : ℤ)
    (hv : (Gauges.road I w c ω).1.1 a = (Links.wall I w j ω).1.1 b)
    (hkR : ⌊(Gauges.road I w c ω).1.2 (a : ℝ)⌋ = j - 1 ∨ ⌊(Gauges.road I w c ω).1.2 (a : ℝ)⌋ = j)
    (hkW : ⌊(Links.wall I w j ω).1.2 (b : ℝ)⌋ = m - 2 ∨
      ⌊(Links.wall I w j ω).1.2 (b : ℝ)⌋ = m - 1 ∨ ⌊(Links.wall I w j ω).1.2 (b : ℝ)⌋ = m ∨
      ⌊(Links.wall I w j ω).1.2 (b : ℝ)⌋ = m + 1)
    (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I w ω) R a b) :
    |P2.interpolatedGauge I.f.h (Gauges.environment I w ω) (Gauges.road I w c ω)
        (fun k => phasedGauge hPF hp hMoment hμ I (w, c, k, 0) ω) (a : ℝ) -
      phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (b : ℝ)| ≤
      meetEnvelope hPF hp hMoment hμ I w c j m ω := by
  set RB := Gauges.road I w c ω with hRB
  set RW := Gauges.road I w (Gauges.wallCopy I w j) ω with hRW
  have hv' : RB.1.1 a = RW.1.1 b := hv
  have hkW' : ⌊RW.1.2 (b : ℝ)⌋ = m - 2 ∨ ⌊RW.1.2 (b : ℝ)⌋ = m - 1 ∨ ⌊RW.1.2 (b : ℝ)⌋ = m ∨
      ⌊RW.1.2 (b : ℝ)⌋ = m + 1 := hkW
  have hsw : phasedInterpolatedGauge hPF hp hMoment hμ I w j ω (b : ℝ) =
      P2.interpolatedGauge I.f.h (Gauges.environment I w ω) RW
        (fun k => phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, k, 0) ω) (b : ℝ) :=
    rfl
  have hpot : roadPotential hPF hp hMoment hμ I (Gauges.environment I w ω) RB (a : ℝ) =
      roadPotential hPF hp hMoment hμ I (Gauges.environment I w ω) RW (b : ℝ) := by
    rw [roadPotential_int, roadPotential_int, hv']
  rw [hsw, labelInterpolated_eq, labelInterpolated_eq, hpot]
  -- the pieces
  have hdB := partialDefect_le hPF hp hMoment hμ I w c ω (a : ℝ) hdom
  have hdW := partialDefect_le hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ω (b : ℝ) hdom
  have hDB := le_two_of_mem hkR (labelDefect_nonneg hPF hp hMoment hμ I w c ω hdom)
  have hDW := le_four_of_mem hkW'
    (labelDefect_nonneg hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ω hdom)
  have hCB := le_two_of_mem hkR (f := fun k =>
    |labelPeriod hPF hp hMoment hμ I w c k ω|) (fun _ => abs_nonneg _)
  have hCW := le_four_of_mem hkW' (f := fun k =>
    |labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) k ω|) (fun _ => abs_nonneg _)
  have hfB := abs_fract_mul_le (RB.1.2 (a : ℝ))
    (labelPeriod hPF hp hMoment hμ I w c ⌊RB.1.2 (a : ℝ)⌋ ω)
  have hfW := abs_fract_mul_le (RW.1.2 (b : ℝ))
    (labelPeriod hPF hp hMoment hμ I w (Gauges.wallCopy I w j) ⌊RW.1.2 (b : ℝ)⌋ ω)
  have hchain := abs_chain5_le
    (x := phasedGauge hPF hp hMoment hμ I (w, c, ⌊RB.1.2 (a : ℝ)⌋, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, c, ⌊RB.1.2 (a : ℝ)⌋, 0) ω)
    (y := phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, ⌊RW.1.2 (b : ℝ)⌋, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, ⌊RW.1.2 (b : ℝ)⌋, 0) ω)
    (a0 := phasedGauge hPF hp hMoment hμ I (w, c, j - 1, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, c, j - 1, 0) ω)
    (a1 := phasedGauge hPF hp hMoment hμ I (w, c, j, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, c, j, 0) ω)
    (a2 := phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω)
    (a3 := phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0) ω)
    (a4 := phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 2, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 2, 0) ω)
    (a5 := phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m + 1, 0) ω -
      Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m + 1, 0) ω)
    (by rcases hkR with e | e <;> rw [e] <;> simp)
    (by rcases hkW' with e | e | e | e <;> rw [e] <;> simp)
  have e1 : |labelIncrement hPF hp hMoment hμ I (w, c, j - 1, 0) (w, c, j, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, c, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, c, j, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, c, j - 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, c, j - 1, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  have e2 : |labelIncrement hPF hp hMoment hμ I (w, c, j, 0) (w, Gauges.wallCopy I w j, m, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, c, j, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, c, j, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  have e3 : |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0)
      (w, Gauges.wallCopy I w j, m, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω)| := by
    unfold labelIncrement
    rw [abs_sub_comm]
    ring_nf
  have e4 : |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 2, 0)
      (w, Gauges.wallCopy I w j, m - 1, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 2, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 2, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m - 1, 0) ω)| := by
    unfold labelIncrement
    rw [abs_sub_comm]
    ring_nf
  have e5 : |labelIncrement hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0)
      (w, Gauges.wallCopy I w j, m + 1, 0) ω| =
      |(phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m + 1, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m + 1, 0) ω) -
        (phasedGauge hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω -
          Gauges.potential hPF hp hMoment hμ I (w, Gauges.wallCopy I w j, m, 0) ω)| := by
    unfold labelIncrement
    ring_nf
  unfold meetEnvelope
  rw [e1, e2, e3, e4, e5]
  have key : ∀ (g₁ v₁ P r₁ f₁ c₁ g₂ v₂ r₂ f₂ c₂ : ℝ),
      |((g₁ - v₁) + P + r₁ - f₁ * c₁) - ((g₂ - v₂) + P + r₂ - f₂ * c₂)| ≤
        |(g₁ - v₁) - (g₂ - v₂)| + |r₁| + |r₂| + |f₁ * c₁| + |f₂ * c₂| := by
    intro g₁ v₁ P r₁ f₁ c₁ g₂ v₂ r₂ f₂ c₂
    rw [abs_le]
    constructor
    · linarith [neg_abs_le ((g₁ - v₁) - (g₂ - v₂)), neg_abs_le r₁, le_abs_self r₂,
        le_abs_self (f₁ * c₁), neg_abs_le (f₂ * c₂)]
    · linarith [le_abs_self ((g₁ - v₁) - (g₂ - v₂)), le_abs_self r₁, neg_abs_le r₂,
        neg_abs_le (f₁ * c₁), le_abs_self (f₂ * c₂)]
  refine (key _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith [hchain, hdB, hdW, hDB, hDW, hCB, hCW, hfB, hfW]

/-- The envelope has mean at most `(12 + 11 Kc) β` when `c_j` and `W_m` are phased neighbours,
with I1 at this run (constant `Kc`). -/
theorem meetEnvelope_bound (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
    (hK : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω -
          phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
          (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
          ∂I.Q F) ≤ Kc * I.β)
    (w : WorldKey) (c : RoadCopy I.periods I.plan.phaseSize) (j m : ℤ)
    (hn : ∀ a ω,
      |(phasedRegistration I a (w, c, j, 0) ω).1 -
          (phasedRegistration I a (w, Gauges.wallCopy I w j, m, 0) ω).1| +
        |(phasedRegistration I a (w, c, j, 0) ω).2 -
          (phasedRegistration I a (w, Gauges.wallCopy I w j, m, 0) ω).2| ≤ 1) :
    Integrable (meetEnvelope hPF hp hMoment hμ I w c j m) (I.Q F) ∧
      (∫ ω, meetEnvelope hPF hp hMoment hμ I w c j m ω ∂I.Q F) ≤ (12 + 11 * Kc) * I.β := by
  have inc : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => |labelIncrement hPF hp hMoment hμ I l l' ω|) (I.Q F) ∧
      (∫ ω, |labelIncrement hPF hp hMoment hμ I l l' ω| ∂I.Q F) ≤ Kc * I.β :=
    fun l l' hw hn => ⟨(hK l l' hw hn).1.abs, (hK l l' hw hn).2⟩
  have hE1 := inc (w, c, j - 1, 0) (w, c, j, 0) rfl
    (fun a ω => registration_succ' I _ _ (j - 1) j (by ring) a ω)
  have hE2 := inc (w, c, j, 0) (w, Gauges.wallCopy I w j, m, 0) rfl hn
  have hE3 := inc (w, Gauges.wallCopy I w j, m - 1, 0) (w, Gauges.wallCopy I w j, m, 0) rfl
    (fun a ω => registration_succ' I _ _ (m - 1) m (by ring) a ω)
  have hE4 := inc (w, Gauges.wallCopy I w j, m - 2, 0) (w, Gauges.wallCopy I w j, m - 1, 0) rfl
    (fun a ω => registration_succ' I _ _ (m - 2) (m - 1) (by ring) a ω)
  have hE5 := inc (w, Gauges.wallCopy I w j, m, 0) (w, Gauges.wallCopy I w j, m + 1, 0) rfl
    (fun a ω => registration_succ' I _ _ m (m + 1) rfl a ω)
  have dfe : ∀ (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (labelDefect hPF hp hMoment hμ I w c k) (I.Q F) ∧
      (∫ ω, labelDefect hPF hp hMoment hμ I w c k ω ∂I.Q F) ≤ I.β :=
    fun c k => ⟨(actualDefect_bound hPF hp hMoment hμ I hI w c k).1,
      (actualDefect_bound hPF hp hMoment hμ I hI w c k).2.1⟩
  have per : ∀ (c : RoadCopy I.periods I.plan.phaseSize) (k : ℤ),
      Integrable (fun ω => |labelPeriod hPF hp hMoment hμ I w c k ω|) (I.Q F) ∧
      (∫ ω, |labelPeriod hPF hp hMoment hμ I w c k ω| ∂I.Q F) ≤ (1 + Kc) * I.β :=
    fun c k => ⟨(labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK w c k).1.abs,
      (labelPeriod_bound_run hPF hp hMoment hμ I hI Kc hK w c k).2⟩
  have hchain := L1_add (L1_add (L1_add (L1_add hE1 hE2) hE3) hE4) hE5
  have hdef := L1_add (L1_add (L1_add (L1_add (L1_add (dfe c (j - 1)) (dfe c j))
    (dfe (Gauges.wallCopy I w j) (m - 2))) (dfe (Gauges.wallCopy I w j) (m - 1)))
    (dfe (Gauges.wallCopy I w j) m)) (dfe (Gauges.wallCopy I w j) (m + 1))
  have hper := L1_add (L1_add (L1_add (L1_add (L1_add (per c (j - 1)) (per c j))
    (per (Gauges.wallCopy I w j) (m - 2))) (per (Gauges.wallCopy I w j) (m - 1)))
    (per (Gauges.wallCopy I w j) m)) (per (Gauges.wallCopy I w j) (m + 1))
  have htot := L1_add (L1_add hchain hdef) hper
  exact ⟨htot.1, htot.2.trans_eq (by ring)⟩

/-! ### The transition meetings -/

/-- The switch at the canonical meeting of the label road `c` (physical road `R`, lift `ℓ`) with
wall `j` of the world of orientation `o` and start `i • period`, on the event that the meeting
window is nonempty. -/
theorem abs_transitionMeet_le (I : Run P p S) (hI : Closure.Improvement.Side I)
    (kind : WorldKind) (o : Fin 2) (i j : ℤ) (c : RoadCopy I.periods I.plan.phaseSize)
    (lift : ℝ) (R : ParametrizedWalk) (ω : I.Ω)
    (hroad : Gauges.road I (Gauges.worldKey kind o (i • I.periods o)) c ω = R)
    (hmeet : ∃ a b, P1.windowMeeting ((j : ℝ) - Recipes.Primary.cutRadius I)
      ((j : ℝ) + Recipes.Primary.cutRadius I)
      ((((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (Gauges.worldKey kind o (i • I.periods o)) j ω -
        Recipes.Primary.heightRadius I)
      ((((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) -
        wallHeight I (Gauges.worldKey kind o (i • I.periods o)) j ω +
        Recipes.Primary.heightRadius I)
      (R, Links.wall I (Gauges.worldKey kind o (i • I.periods o)) j ω) a b)
    (hdom : ∀ (R : ParametrizedWalk) (a b : ℝ), a ≤ b →
      0 ≤ Roads.intervalDefect (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I (Gauges.worldKey kind o (i • I.periods o)) ω) R a b) :
    |P2.interpolatedGauge I.f.h (Gauges.environment I (Gauges.worldKey kind o (i • I.periods o)) ω)
        (Gauges.road I (Gauges.worldKey kind o (i • I.periods o)) c ω)
        (fun k => phasedGauge hPF hp hMoment hμ I
          (Gauges.worldKey kind o (i • I.periods o), c, k, 0) ω)
        ((wallMeeting I (Gauges.worldKey kind o (i • I.periods o)) R (j : ℝ)
          (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) j ω).1 : ℝ) -
      phasedInterpolatedGauge hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) j ω
        ((wallMeeting I (Gauges.worldKey kind o (i • I.periods o)) R (j : ℝ)
          (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) j ω).2 : ℝ)| ≤
      meetEnvelope hPF hp hMoment hμ I (Gauges.worldKey kind o (i • I.periods o)) c j ⌊lift⌋ ω := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hs0 := slope_pos I
  have hs1 := slope_lt I
  have hm := Recipes.Primary.meetPair_spec hmeet
  set wk := Gauges.worldKey kind o (i • I.periods o) with hwk
  set mp := wallMeeting I wk R (j : ℝ) (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) j ω
    with hmp
  have hr1 : (j : ℝ) - Recipes.Primary.cutRadius I ≤ R.1.2 (mp.1 : ℝ) := hm.1
  have hr2 : R.1.2 (mp.1 : ℝ) ≤ (j : ℝ) + Recipes.Primary.cutRadius I := hm.2.1
  have hw1 : (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) - wallHeight I wk j ω -
      Recipes.Primary.heightRadius I ≤ (Links.wall I wk j ω).1.2 (mp.2 : ℝ) := hm.2.2.1
  have hw2 : (Links.wall I wk j ω).1.2 (mp.2 : ℝ) ≤
      (((j - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift) - wallHeight I wk j ω +
        Recipes.Primary.heightRadius I := hm.2.2.2.1
  have hv : R.1.1 mp.1 = (Links.wall I wk j ω).1.1 mp.2 := hm.2.2.2.2
  rw [hwk, wallHeight_eq I kind o i j h ω, ← hwk] at hw1 hw2
  push_cast at hw1 hw2
  have hφ := phase_div_mem I (Gauges.wallCopy I wk j) ω
  have hcR : Recipes.Primary.cutRadius I = 8 * ((I.plan.g.s : ℝ) / 1000) := rfl
  have hhR : Recipes.Primary.heightRadius I =
      (1 + (I.plan.g.s : ℝ)) * (8 * ((I.plan.g.s : ℝ) / 1000)) := rfl
  have hcR1 : Recipes.Primary.cutRadius I < 1 := by rw [hcR]; linarith
  have hhR1 : Recipes.Primary.heightRadius I < 1 := by rw [hhR]; nlinarith
  have hhR0 : 0 ≤ Recipes.Primary.heightRadius I := by rw [hhR]; positivity
  have hfl1 := Int.floor_le lift
  have hfl2 := Int.lt_floor_add_one lift
  have hkR : ⌊(Gauges.road I wk c ω).1.2 (mp.1 : ℝ)⌋ = j - 1 ∨
      ⌊(Gauges.road I wk c ω).1.2 (mp.1 : ℝ)⌋ = j := by
    rw [hroad]
    exact floor_mem_two (by linarith) (by linarith)
  have hkW : ⌊(Links.wall I wk j ω).1.2 (mp.2 : ℝ)⌋ = ⌊lift⌋ - 2 ∨
      ⌊(Links.wall I wk j ω).1.2 (mp.2 : ℝ)⌋ = ⌊lift⌋ - 1 ∨
      ⌊(Links.wall I wk j ω).1.2 (mp.2 : ℝ)⌋ = ⌊lift⌋ ∨
      ⌊(Links.wall I wk j ω).1.2 (mp.2 : ℝ)⌋ = ⌊lift⌋ + 1 :=
    floor_mem_four (by linarith [hφ.1, hφ.2]) (by linarith [hφ.1, hφ.2])
  have hv' : (Gauges.road I wk c ω).1.1 mp.1 = (Links.wall I wk j ω).1.1 mp.2 := by
    rw [hroad]
    exact hv
  exact abs_meetSwitch_le hPF hp hMoment hμ I wk c j ⌊lift⌋ ω mp.1 mp.2 hv' hkR hkW hdom

/-! ### The transition switches -/

/-- `transitionSwitch` of `Closure/Improvement/Transitions.lean`, spelled out. -/
def spelledTransitionSwitch (I : Run P p S) (o side : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  |P2.interpolatedGauge I.f.h (Gauges.environment I (transitionKey I o side i) ω)
      (Gauges.road I (transitionKey I o side i)
        (if side = 0 then baselineCopy I o else spareCopy I o) ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (transitionKey I o side i,
        (if side = 0 then baselineCopy I o else spareCopy I o), k, 0) ω)
      ((transitionMeeting I o side i (if side = 0 then baselineRoad I o ω else spareRoad I o ω)
        (if side = 0 then 0 else 10 * Recipes.Primary.slope I)
        (transitionStart side i + 1) ω).1 : ℝ) -
    phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i)
      (transitionStart side i + 1) ω
      ((transitionMeeting I o side i (if side = 0 then baselineRoad I o ω else spareRoad I o ω)
        (if side = 0 then 0 else 10 * Recipes.Primary.slope I)
        (transitionStart side i + 1) ω).2 : ℝ)| +
  |phasedInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i)
      (transitionStart side i + 63) ω
      ((transitionMeeting I o side i (if side = 0 then spareRoad I o ω else baselineRoad I o ω)
        (if side = 0 then 10 * Recipes.Primary.slope I else 0)
        (transitionStart side i + 63) ω).2 : ℝ) -
    P2.interpolatedGauge I.f.h (Gauges.environment I (transitionKey I o side i) ω)
      (Gauges.road I (transitionKey I o side i)
        (if side = 0 then spareCopy I o else baselineCopy I o) ω)
      (fun k => phasedGauge hPF hp hMoment hμ I (transitionKey I o side i,
        (if side = 0 then spareCopy I o else baselineCopy I o), k, 0) ω)
      ((transitionMeeting I o side i (if side = 0 then spareRoad I o ω else baselineRoad I o ω)
        (if side = 0 then 10 * Recipes.Primary.slope I else 0)
        (transitionStart side i + 63) ω).1 : ℝ)|

theorem measurable_ite_road (I : Run P p S) (o side : Fin 2) (b : Bool) :
    Measurable (fun ω => if side = 0 then (if b then baselineRoad I o ω else spareRoad I o ω)
      else (if b then spareRoad I o ω else baselineRoad I o ω)) := by
  by_cases hs : side = 0 <;> cases b <;>
    simp only [hs, ↓reduceIte, Bool.false_eq_true] <;>
    first
    | exact measurable_baselineRoad I o
    | exact measurable_spareRoad I o

theorem measurable_spelledTransitionSwitch (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Measurable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) := by
  have hE : Measurable (fun ω => if side = 0 then baselineRoad I o ω else spareRoad I o ω) := by
    have := measurable_ite_road I o side true
    simpa only [↓reduceIte] using this
  have hX : Measurable (fun ω => if side = 0 then spareRoad I o ω else baselineRoad I o ω) := by
    have := measurable_ite_road I o side false
    simpa only [Bool.false_eq_true, ↓reduceIte] using this
  have hmE := measurable_transitionMeeting I o side i hE
    (if side = 0 then 0 else 10 * Recipes.Primary.slope I) (transitionStart side i + 1)
  have hmX := measurable_transitionMeeting I o side i hX
    (if side = 0 then 10 * Recipes.Primary.slope I else 0) (transitionStart side i + 63)
  unfold spelledTransitionSwitch
  refine (continuous_abs.measurable.comp ?_).add (continuous_abs.measurable.comp ?_)
  · exact (Recipes.Primary.measurable_interpolatedGauge I.f.h (measurable_env I _)
      (Recipes.Integrator.measurable_road I _ _)
      (fun _ => measurable_phasedGauge hPF hp hMoment hμ I _)
      (measurable_intCast hmE.fst)).sub
      (measurable_phasedInterpolatedGauge hPF hp hMoment hμ I _ _ (measurable_intCast hmE.snd))
  · exact (measurable_phasedInterpolatedGauge hPF hp hMoment hμ I _ _
      (measurable_intCast hmX.snd)).sub
      (Recipes.Primary.measurable_interpolatedGauge I.f.h (measurable_env I _)
        (Recipes.Integrator.measurable_road I _ _)
        (fun _ => measurable_phasedGauge hPF hp hMoment hμ I _)
        (measurable_intCast hmX.fst))

/-- **The transition switches at one run.** With the label comparison at this run (constant `Kc`),
both switches of every transition have total mean at most `(24 + 22 Kc) β`. -/
theorem transitionSwitch_bound_run (I : Run P p S) (hI : Closure.Improvement.Side I) (Kc : ℝ)
    (hK : ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω -
          phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
          (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
          ∂I.Q F) ≤ Kc * I.β)
    (o side : Fin 2) (i : ℤ) :
    Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
      (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤
        (24 + 22 * Kc) * I.β := by
  have h := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  set kind : WorldKind := if side = 0 then WorldKind.incoming else WorldKind.outgoing with hkind
  have hw : transitionKey I o side i = Gauges.worldKey kind o (i • I.periods o) := rfl
  set cE := if side = 0 then baselineCopy I o else spareCopy I o with hcE
  set cX := if side = 0 then spareCopy I o else baselineCopy I o with hcX
  set ℓE : ℝ := if side = 0 then 0 else 10 * Recipes.Primary.slope I with hℓE
  set ℓX : ℝ := if side = 0 then 10 * Recipes.Primary.slope I else 0 with hℓX
  set jE := transitionStart side i + 1 with hjE
  set jX := transitionStart side i + 63 with hjX
  -- the label roads are the physical entry and exit roads (I3)
  have hroadE : ∀ ω, Gauges.road I (transitionKey I o side i) cE ω =
      (if side = 0 then baselineRoad I o ω else spareRoad I o ω) := by
    intro ω
    have hr := (road_reuse I hI o ω).2 side i
    by_cases hs : side = 0
    · simp only [hcE, hs, ↓reduceIte]
      rw [← hs]
      exact hr.1
    · simp only [hcE, hs, ↓reduceIte]
      exact hr.2
  have hroadX : ∀ ω, Gauges.road I (transitionKey I o side i) cX ω =
      (if side = 0 then spareRoad I o ω else baselineRoad I o ω) := by
    intro ω
    have hr := (road_reuse I hI o ω).2 side i
    by_cases hs : side = 0
    · simp only [hcX, hs, ↓reduceIte]
      rw [← hs]
      exact hr.2
    · simp only [hcX, hs, ↓reduceIte]
      exact hr.1
  -- the mesh points of their labels
  have hmeshE : ∀ ω, Gauges.meshPoint I (Gauges.worldKey kind o (i • I.periods o))
      (phasedNominalPoint I (Gauges.worldKey kind o (i • I.periods o), cE, jE, 0) ω) =
        ((jE : ℝ) - i, ℓE) := by
    intro ω
    by_cases hs : side = 0
    · simp only [hcE, hℓE, hs, ↓reduceIte]
      exact meshPoint_baselineLabel I kind o i jE ω
    · simp only [hcE, hℓE, hs, ↓reduceIte]
      exact meshPoint_spareLabel I hI kind o i jE ω
  have hmeshX : ∀ ω, Gauges.meshPoint I (Gauges.worldKey kind o (i • I.periods o))
      (phasedNominalPoint I (Gauges.worldKey kind o (i • I.periods o), cX, jX, 0) ω) =
        ((jX : ℝ) - i, ℓX) := by
    intro ω
    by_cases hs : side = 0
    · simp only [hcX, hℓX, hs, ↓reduceIte]
      exact meshPoint_spareLabel I hI kind o i jX ω
    · simp only [hcX, hℓX, hs, ↓reduceIte]
      exact meshPoint_baselineLabel I kind o i jX ω
  -- the two envelopes
  have hEnvE := meetEnvelope_bound hPF hp hMoment hμ I hI Kc hK (transitionKey I o side i) cE jE
    ⌊ℓE⌋ (fun a ω => wall_neighbours I kind o i jE h cE ℓE hmeshE a ω)
  have hEnvX := meetEnvelope_bound hPF hp hMoment hμ I hI Kc hK (transitionKey I o side i) cX jX
    ⌊ℓX⌋ (fun a ω => wall_neighbours I kind o i jX h cX ℓX hmeshX a ω)
  have htot := L1_add hEnvE hEnvX
  -- the pathwise bound on the meeting event
  have hbound : ∀ᵐ ω ∂I.Q F, ‖spelledTransitionSwitch hPF hp hMoment hμ I o side i ω‖ ≤
      meetEnvelope hPF hp hMoment hμ I (transitionKey I o side i) cE jE ⌊ℓE⌋ ω +
        meetEnvelope hPF hp hMoment hμ I (transitionKey I o side i) cX jX ⌊ℓX⌋ ω := by
    filter_upwards [ae_transitionHit I hPF hI o,
      ae_defect_nonneg hPF hp hMoment hμ I (transitionKey I o side i)] with ω hω hd
    have h1 := abs_transitionMeet_le hPF hp hMoment hμ I hI kind o i jE cE ℓE
      (if side = 0 then baselineRoad I o ω else spareRoad I o ω) ω (hroadE ω) (hω side i).1 hd
    have h2 := abs_transitionMeet_le hPF hp hMoment hμ I hI kind o i jX cX ℓX
      (if side = 0 then spareRoad I o ω else baselineRoad I o ω) ω (hroadX ω) (hω side i).2 hd
    have hnn : 0 ≤ spelledTransitionSwitch hPF hp hMoment hμ I o side i ω :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold spelledTransitionSwitch
    rw [abs_sub_comm (phasedInterpolatedGauge hPF hp hMoment hμ I _ _ ω _)]
    exact add_le_add h1 h2
  have hint : Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) :=
    htot.1.mono' (measurable_spelledTransitionSwitch hPF hp hMoment hμ I o side i
      ).aestronglyMeasurable hbound
  refine ⟨hint, ?_⟩
  calc (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F)
      ≤ _ := integral_mono_ae hint htot.1
        (hbound.mono fun ω hω => (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hω))
    _ ≤ _ := htot.2
    _ = (24 + 22 * Kc) * I.β := by ring

/-- **The transition switches.** Both switches of every transition have total mean at most
`(24 + 22K) β`, where `K` is the constant of the label comparison. -/
theorem transitionSwitch_bound_of
    (hI1 : ∃ K : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (l l' : I.Λ), labelWorld l = labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1 - (phasedRegistration I a l' ω).1| +
        |(phasedRegistration I a l ω).2 - (phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω -
          phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω))
          (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω - phasedGauge hPF hp hMoment hμ I l ω -
        (Gauges.potential hPF hp hMoment hμ I l' ω - Gauges.potential hPF hp hMoment hμ I l ω)|
          ∂I.Q F) ≤ K.at I * I.β) :
    ∃ C : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      Closure.Improvement.Side I → ∀ (o side : Fin 2) (i : ℤ),
        Integrable (spelledTransitionSwitch hPF hp hMoment hμ I o side i) (I.Q F) ∧
        (∫ ω, spelledTransitionSwitch hPF hp hMoment hμ I o side i ω ∂I.Q F) ≤ C.at I * I.β := by
  obtain ⟨K, hK⟩ := hI1
  refine ⟨fun f H Cnet => 24 + 22 * K f H Cnet, fun S I hI o side i => ?_⟩
  have h := transitionSwitch_bound_run hPF hp hMoment hμ I hI (K.at I) (hK S I hI) o side i
  exact ⟨h.1, h.2.trans_eq (by simp only [StructuralConstant.at])⟩

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary
