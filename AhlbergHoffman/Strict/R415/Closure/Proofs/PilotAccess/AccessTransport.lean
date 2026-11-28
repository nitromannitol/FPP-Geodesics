/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessEnvelope
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionGeometry
import Mathlib.Tactic

/-! # Transport of windowed costs and gauges along a window shift

Two roads related by a `WindowShift` on clock levels `[A, B]` have the same windows up to the index
shift (`windowShift_mem_iff`), the same walk points (`walkPoint_eq_of_windowShift`), and, in
environments that agree on the traversed edges, the same raw costs (`rawOccurrenceCost_env_congr`);
with marked gauges agreeing on the relevant levels they have the same interpolated gauges
(`interpolatedGauge_shift`). Suprema over the windows are then equal (`iSup_shift₂`). The
interpolation reads the two neighbouring cuts.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

/-! ### Raw costs read only the traversed edges -/

/-- The edge traversed between occurrences `k` and `k + 1`. -/
def edgeAt (R : ParametrizedWalk) (k : ℤ) : Edge := ⟨s(R.1.1 k, R.1.1 (k + 1)), R.2.1 k⟩

theorem costPrimitive_sub_congr (R : ParametrizedWalk) {env env' : Config} {i : ℤ} (n : ℕ)
    (h : ∀ k : ℤ, i ≤ k → k < i + n → env (edgeAt R k) = env' (edgeAt R k)) :
    Roads.costPrimitive env R (i + n) - Roads.costPrimitive env R i =
      Roads.costPrimitive env' R (i + n) - Roads.costPrimitive env' R i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk1 hk2 => h k hk1 (by push_cast; omega))
    have he := h (i + n) (by omega) (by push_cast; omega)
    have e1 := Roads.integerPrimitive_add_one
      (fun k => (env ⟨s(R.1.1 k, R.1.1 (k + 1)), R.2.1 k⟩ : ℝ)) (i + n)
    have e2 := Roads.integerPrimitive_add_one
      (fun k => (env' ⟨s(R.1.1 k, R.1.1 (k + 1)), R.2.1 k⟩ : ℝ)) (i + n)
    unfold Roads.costPrimitive
    push_cast
    rw [show i + ((n : ℤ) + 1) = i + n + 1 by ring, e1, e2]
    unfold Roads.costPrimitive at ih'
    have he' : (env ⟨s(R.1.1 (i + n), R.1.1 (i + n + 1)), R.2.1 (i + n)⟩ : ℝ) =
        (env' ⟨s(R.1.1 (i + n), R.1.1 (i + n + 1)), R.2.1 (i + n)⟩ : ℝ) := by
      simp only [edgeAt] at he
      rw [he]
    rw [he']
    linarith

theorem interpolateSequence_sub (f g : ℤ → ℝ) (x : ℝ) :
    Roads.interpolateSequence (fun i => f i - g i) x =
      Roads.interpolateSequence f x - Roads.interpolateSequence g x := by
  simp only [Roads.interpolateSequence]
  ring

theorem interpolateSequence_const_on (f : ℤ → ℝ) (c : ℝ) (x : ℝ) (h0 : f ⌊x⌋ = c)
    (h1 : f (⌊x⌋ + 1) = c) : Roads.interpolateSequence f x = c := by
  simp only [Roads.interpolateSequence, h0, h1]
  ring

/-- **Raw costs read only the traversed edges.** -/
theorem rawOccurrenceCost_env_congr (h : Plane →L[ℝ] ℝ) (R : ParametrizedWalk) {env env' : Config}
    {K₀ K₁ : ℤ} (hagree : ∀ k : ℤ, K₀ ≤ k → k ≤ K₁ → env (edgeAt R k) = env' (edgeAt R k))
    {u t : ℝ} (hu0 : (K₀ : ℝ) ≤ u) (hu1 : u ≤ K₁) (ht0 : (K₀ : ℝ) ≤ t) (ht1 : t ≤ K₁) :
    P2.rawOccurrenceCost h env R u t = P2.rawOccurrenceCost h env' R u t := by
  -- the difference of the two cost primitives is constant on `[K₀, K₁ + 1]`
  have hD : ∀ j : ℤ, K₀ ≤ j → j ≤ K₁ + 1 →
      Roads.costPrimitive env R j - Roads.costPrimitive env' R j =
        Roads.costPrimitive env R K₀ - Roads.costPrimitive env' R K₀ := by
    intro j hj0 hj1
    have e := costPrimitive_sub_congr R (env := env) (env' := env') (i := K₀) (j - K₀).toNat
      (fun k hk1 hk2 => hagree k hk1 (by omega))
    rw [show K₀ + ((j - K₀).toNat : ℤ) = j by omega] at e
    linarith
  have hprim : ∀ x : ℝ, (K₀ : ℝ) ≤ x → x ≤ K₁ →
      P2.signedOccurrencePrimitive h env R x - P2.signedOccurrencePrimitive h env' R x =
        Roads.costPrimitive env R K₀ - Roads.costPrimitive env' R K₀ := by
    intro x hx0 hx1
    have hf0 : K₀ ≤ ⌊x⌋ := Int.le_floor.mpr hx0
    have hf1 : ⌊x⌋ ≤ K₁ := Int.floor_le_iff.mpr (by linarith)
    rw [P2.signedOccurrencePrimitive_eq_interpolateSequence,
      P2.signedOccurrencePrimitive_eq_interpolateSequence, ← interpolateSequence_sub]
    apply interpolateSequence_const_on
    · rw [← hD ⌊x⌋ hf0 (by omega)]; ring
    · rw [← hD (⌊x⌋ + 1) (by omega) (by omega)]; ring
  have e1 := hprim u hu0 hu1
  have e2 := hprim t ht0 ht1
  simp only [P2.rawOccurrenceCost]
  linarith

/-! ### Windows, walk points and gauges along a window shift -/

theorem lastParameter_eq_of_windowShift {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {t : ℝ} (htA : A ≤ t) (htB : t ≤ B) :
    P1.lastParameter R' t = P1.lastParameter R t + d := by
  have hva : cutParameter R A ≤ P1.lastParameter R t := P1.cutParameter_le_lastParameter R htA
  have hvb : P1.lastParameter R t ≤ P1.lastParameter R B :=
    (P1.le_lastParameter_iff R B _).mpr ((P1.clock_lastParameter R t).trans_le htB)
  have hge : P1.lastParameter R t + d ≤ P1.lastParameter R' t := by
    apply (P1.le_lastParameter_iff R' t _).mpr
    rw [hw.clock _ hva hvb, P1.clock_lastParameter]
  apply le_antisymm _ hge
  have hup : P1.lastParameter R' t ≤ P1.lastParameter R' B :=
    (P1.le_lastParameter_iff R' B _).mpr ((P1.clock_lastParameter R' t).trans_le htB)
  rw [hw.right] at hup
  have hv1 : cutParameter R A ≤ P1.lastParameter R' t - d := by linarith
  have hv2 : P1.lastParameter R' t - d ≤ P1.lastParameter R B := by linarith
  have hc := hw.clock (P1.lastParameter R' t - d) hv1 hv2
  rw [sub_add_cancel, P1.clock_lastParameter] at hc
  have hle : P1.lastParameter R' t - d ≤ P1.lastParameter R t :=
    (P1.le_lastParameter_iff R t _).mpr hc.symm.le
  linarith

/-- **Windows correspond under the index shift.** -/
theorem windowShift_mem_iff {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {α β : ℝ} (hAα : A ≤ α) (hαβ : α ≤ β) (hβB : β ≤ B) (u : ℝ) :
    R'.1.2 u ∈ Icc α β ↔ R.1.2 (u - d) ∈ Icc α β := by
  rw [mem_Icc, mem_Icc, ← P1.cutParameter_le_iff, ← P1.le_lastParameter_iff,
    ← P1.cutParameter_le_iff, ← P1.le_lastParameter_iff, hw.cutParameter_eq hAα (hαβ.trans hβB),
    lastParameter_eq_of_windowShift hw (hAα.trans hαβ) hβB]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem walkPoint_eq_of_windowShift {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {u : ℝ} (hu1 : ⌊cutParameter R A⌋ ≤ ⌊u⌋)
    (hu2 : ⌊u⌋ + 1 ≤ ⌈P1.lastParameter R B⌉) : walkPoint R' (u + d) = walkPoint R u := by
  have hfl : ⌊u + d⌋ = ⌊u⌋ + d := Int.floor_add_intCast u d
  have hfr : u + d - ((⌊u⌋ + d : ℤ) : ℝ) = u - ⌊u⌋ := by push_cast; ring
  simp only [walkPoint, hfl, hfr]
  rw [show ⌊u⌋ + d + 1 = (⌊u⌋ + 1) + d by ring, hw.pos _ hu1 (by omega), hw.pos _ (by omega) hu2]

/-- Raw costs of window-shifted roads in environments agreeing on the traversed edges. -/
theorem rawOccurrenceCost_shift (h : Plane →L[ℝ] ℝ) {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {env env' : Config}
    (henv : ∀ k : ℤ, ⌊cutParameter R A⌋ ≤ k → k ≤ ⌈P1.lastParameter R B⌉ →
      env' (edgeAt R k) = env (edgeAt R k))
    {u t : ℝ} (hu1 : (⌊cutParameter R A⌋ : ℝ) ≤ u) (hu2 : u ≤ ⌈P1.lastParameter R B⌉)
    (ht1 : (⌊cutParameter R A⌋ : ℝ) ≤ t) (ht2 : t ≤ ⌈P1.lastParameter R B⌉) :
    P2.rawOccurrenceCost h env' R' (u + d) (t + d) = P2.rawOccurrenceCost h env R u t := by
  rw [hw.rawOccurrenceCost_eq h env' hu1 hu2 ht1 ht2]
  exact rawOccurrenceCost_env_congr h R henv hu1 hu2 ht1 ht2

theorem mem_shiftRange {R : ParametrizedWalk} {A B : ℝ} {x : ℝ} (hA : cutParameter R A ≤ x)
    (hB : x ≤ P1.lastParameter R B) :
    (⌊cutParameter R A⌋ : ℝ) ≤ x ∧ x ≤ ⌈P1.lastParameter R B⌉ :=
  ⟨(Int.floor_le _).trans hA, hB.trans (Int.le_ceil _)⟩

/-- **Interpolated gauges of window-shifted roads.** -/
theorem interpolatedGauge_shift (h : Plane →L[ℝ] ℝ) {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {env env' : Config}
    (henv : ∀ k : ℤ, ⌊cutParameter R A⌋ ≤ k → k ≤ ⌈P1.lastParameter R B⌉ →
      env' (edgeAt R k) = env (edgeAt R k))
    {G G' : ℤ → ℝ} {u : ℝ} (hA : A ≤ (⌊R.1.2 u⌋ : ℝ)) (hB : (⌊R.1.2 u⌋ : ℝ) + 1 ≤ B)
    (hG0 : G' ⌊R.1.2 u⌋ = G ⌊R.1.2 u⌋) (hG1 : G' (⌊R.1.2 u⌋ + 1) = G (⌊R.1.2 u⌋ + 1)) :
    P2.interpolatedGauge h env' R' G' (u + d) = P2.interpolatedGauge h env R G u := by
  set i := ⌊R.1.2 u⌋ with hi
  have hcu : A ≤ R.1.2 u := hA.trans (Int.floor_le _)
  have hcu' : R.1.2 u ≤ B := by linarith [Int.lt_floor_add_one (R.1.2 u)]
  have huA : cutParameter R A ≤ u := (P1.cutParameter_le_iff R A u).mpr hcu
  have huB : u ≤ P1.lastParameter R B := (P1.le_lastParameter_iff R B u).mpr hcu'
  have hclock : R'.1.2 (u + d) = R.1.2 u := hw.clock u huA huB
  have hiB : (i : ℝ) ≤ B := by linarith
  have hi1A : A ≤ ((i : ℝ) + 1) := by linarith
  have hc0 := hw.cutParameter_eq hA hiB
  have hc1 := hw.cutParameter_eq hi1A hB
  have hcut0A : cutParameter R A ≤ cutParameter R i := P1.cutParameter_mono R hA
  have hcut0B : cutParameter R i ≤ P1.lastParameter R B := P1.cutParameter_le_lastParameter R hiB
  have hcut1A : cutParameter R A ≤ cutParameter R ((i : ℝ) + 1) := P1.cutParameter_mono R hi1A
  have hcut1B : cutParameter R ((i : ℝ) + 1) ≤ P1.lastParameter R B :=
    P1.cutParameter_le_lastParameter R hB
  have m0 := mem_shiftRange hcut0A hcut0B
  have m1 := mem_shiftRange hcut1A hcut1B
  have mu := mem_shiftRange huA huB
  have hr0 := rawOccurrenceCost_shift h hw henv m0.1 m0.2 mu.1 mu.2
  have hr1 := rawOccurrenceCost_shift h hw henv m0.1 m0.2 m1.1 m1.2
  simp only [P2.interpolatedGauge, P2.gaugeInPeriod, P2.correctedPeriod, hclock]
  rw [← hi, hc0, hc1, hr0, hr1, hG0, hG1]

/-! ### Reindexing suprema -/

theorem iSup_shift₂ {P P' : ℝ → ℝ → Prop} {F F' : ℝ → ℝ → ℝ≥0∞} (d₁ d₂ : ℝ)
    (hP : ∀ u v, P' u v ↔ P (u - d₁) (v - d₂)) (hF : ∀ u v, P u v → F' (u + d₁) (v + d₂) = F u v) :
    ⨆ (u : ℝ) (v : ℝ) (_ : P' u v), F' u v = ⨆ (u : ℝ) (v : ℝ) (_ : P u v), F u v := by
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
    have h := (hP u v).mp huv
    have e := hF (u - d₁) (v - d₂) h
    rw [sub_add_cancel, sub_add_cancel] at e
    rw [e]
    exact le_iSup_of_le (u - d₁) (le_iSup_of_le (v - d₂) (le_iSup_of_le h le_rfl))
  · refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
    have h : P' (u + d₁) (v + d₂) := (hP _ _).mpr (by rwa [add_sub_cancel_right, add_sub_cancel_right])
    rw [← hF u v huv]
    exact le_iSup_of_le (u + d₁) (le_iSup_of_le (v + d₂) (le_iSup_of_le h le_rfl))

theorem iSup_shift₁ {P P' : ℝ → Prop} {F F' : ℝ → ℝ≥0∞} (d : ℝ)
    (hP : ∀ u, P' u ↔ P (u - d)) (hF : ∀ u, P u → F' (u + d) = F u) :
    ⨆ (u : ℝ) (_ : P' u), F' u = ⨆ (u : ℝ) (_ : P u), F u := by
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun hu => ?_
    have h := (hP u).mp hu
    have e := hF (u - d) h
    rw [sub_add_cancel] at e
    rw [e]
    exact le_iSup_of_le (u - d) (le_iSup_of_le h le_rfl)
  · refine iSup_le fun u => iSup_le fun hu => ?_
    have h : P' (u + d) := (hP _).mpr (by rwa [add_sub_cancel_right])
    rw [← hF u hu]
    exact le_iSup_of_le (u + d) (le_iSup_of_le h le_rfl)

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
