/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CrossingInverse
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.CocycleOrbit

/-!
# Covariance of the crossing orbit

Translation of a fixed-environment contour commutes
with both contour steps. Recentring its integer orbit gives the iterates of
the crossing shifts. Only the cocycle properties are needed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace OneCornerCrossingAux

/-- Translate a state, retaining its cell rather than resetting it to zero. -/
noncomputable def translateState (A : Config → Vertex → ℝ) (z : Vertex) (ξ : State) : State :=
  ⟨latticeShift z ξ.ω, ξ.s - A ξ.ω z, ξ.q - z, ξ.i⟩

theorem next_translateState {A : Config → Vertex → ℝ} {ξ : State} (z : Vertex)
    (hc : ∀ x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    crossNext A (translateState A z ξ) = translateState A z (crossNext A ξ) := by
  have h := predData_cov (f := A ξ.ω) (f' := A (latticeShift z ξ.ω))
    (s := ξ.s) (s' := ξ.s - A ξ.ω z) (φ := fun t => t - A ξ.ω z)
    (fun a b hab => sub_lt_sub_right hab _) z hc rfl (ξ.q - z) ξ.i
  simp only [sub_add_cancel] at h
  dsimp [crossNext, translateState]
  rw [h]

theorem prev_translateState {A : Config → Vertex → ℝ} {ξ : State} (z : Vertex)
    (hc : ∀ x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    crossPrev A (translateState A z ξ) = translateState A z (crossPrev A ξ) := by
  have h := succData_cov (f := A ξ.ω) (f' := A (latticeShift z ξ.ω))
    (s := ξ.s) (s' := ξ.s - A ξ.ω z) (φ := fun t => t - A ξ.ω z)
    (fun a b hab => sub_lt_sub_right hab _) z hc rfl (ξ.q - z) ξ.i
  simp only [sub_add_cancel] at h
  dsimp [crossPrev, translateState]
  rw [h]

theorem at_translateState {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ) (z : Vertex)
    (hc : ∀ x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) (n : ℤ) :
    crossAt A (translateState A z ξ) n = translateState A z (crossAt A ξ n) := by
  have hn (k : ℕ) : (crossNext A)^[k] (translateState A z ξ) =
      translateState A z ((crossNext A)^[k] ξ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply next_translateState
      simpa only [(next_iterate_structure hξ k).2.1] using hc
  have hp (k : ℕ) : (crossPrev A)^[k] (translateState A z ξ) =
      translateState A z ((crossPrev A)^[k] ξ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply prev_translateState
      simpa only [(prev_iterate_structure hξ k).2.1] using hc
  cases n with
  | ofNat n => exact hn n
  | negSucc n => exact hp (n + 1)

theorem at_next {A : Config → Vertex → ℝ} {ξ : State} (hξ : IsCrossing A ξ) (n : ℤ) :
    crossAt A (crossNext A ξ) n = crossAt A ξ (n + 1) := by
  cases n with
  | ofNat n => exact (Function.iterate_succ_apply _ _ _).symm
  | negSucc n =>
    cases n with
    | zero => exact prev_next hξ
    | succ n =>
      change (crossPrev A)^[n + 2] (crossNext A ξ) = (crossPrev A)^[n + 1] ξ
      rw [Function.iterate_succ_apply, prev_next hξ]

theorem at_prev {A : Config → Vertex → ℝ} {ξ : State} (hξ : IsCrossing A ξ) (n : ℤ) :
    crossAt A (crossPrev A ξ) n = crossAt A ξ (n - 1) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n + 1) - 1 = Int.ofNat n by change ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ); omega]
      change (crossNext A)^[n + 1] (crossPrev A ξ) = (crossNext A)^[n] ξ
      rw [Function.iterate_succ_apply, next_prev hξ]
  | negSucc n => exact (Function.iterate_succ_apply _ _ _).symm

theorem at_at {A : Config → Vertex → ℝ} {ξ : State} (hξ : IsCrossing A ξ) (m n : ℤ) :
    crossAt A (crossAt A ξ m) n = crossAt A ξ (n + m) := by
  have hn (k : ℕ) : ∀ n : ℤ, crossAt A ((crossNext A)^[k] ξ) n = crossAt A ξ (n + k) := by
    intro n
    induction k generalizing n with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', at_next (next_iterate_structure hξ k).1, ih]
      congr 1
      push_cast
      omega
  have hp (k : ℕ) : ∀ n : ℤ, crossAt A ((crossPrev A)^[k] ξ) n = crossAt A ξ (n - k) := by
    intro n
    induction k generalizing n with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', at_prev (prev_iterate_structure hξ k).1, ih]
      congr 1
      push_cast
      omega
  cases m with
  | ofNat m => exact hn m n
  | negSucc m =>
    change crossAt A ((crossPrev A)^[m + 1] ξ) n = _
    rw [hp]
    congr 1

theorem moveBack_translateState {A : Config → Vertex → ℝ} {ξ : State} (z : Vertex)
    (hc : ∀ x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    moveBack A (translateState A z ξ) = moveBack A ξ := by
  dsimp [moveBack, translateState]
  simp only [latticeShift_latticeShift, sub_add_cancel, hc, sub_sub_sub_cancel_right]
  rw [show z + (ξ.q - z) = ξ.q by abel]

theorem step_moveBack {A : Config → Vertex → ℝ} {ξ : State}
    (hc : ∀ z x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    crossStep A (moveBack A ξ) = moveBack A (crossNext A ξ) := by
  have he : moveBack A ξ = translateState A ξ.q ξ := by
    simp only [moveBack, translateState, sub_self]
  rw [crossStep, he, next_translateState ξ.q (hc ξ.q)]
  exact moveBack_translateState ξ.q (hc ξ.q)

theorem back_moveBack {A : Config → Vertex → ℝ} {ξ : State}
    (hc : ∀ z x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    crossBack A (moveBack A ξ) = moveBack A (crossPrev A ξ) := by
  have he : moveBack A ξ = translateState A ξ.q ξ := by
    simp only [moveBack, translateState, sub_self]
  rw [crossBack, he, prev_translateState ξ.q (hc ξ.q)]
  exact moveBack_translateState ξ.q (hc ξ.q)

theorem shift_iterates {A : Config → Vertex → ℝ} {ξ : State}
    (hq : ξ.q = 0) (hξ : IsCrossing A ξ) (hz : A ξ.ω 0 = 0)
    (hc : ∀ z x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) :
    (∀ j : ℕ, (crossStep A)^[j] ξ = moveBack A (crossAt A ξ j)) ∧
    (∀ j : ℕ, (crossBack A)^[j] ξ = moveBack A (crossAt A ξ (-(j : ℤ)))) := by
  have hbase : moveBack A ξ = ξ := by
    cases ξ
    simp_all [moveBack, latticeShift_zero]
  constructor
  · intro j
    induction j with
    | zero => exact hbase.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, step_moveBack]
      · congr 1
        exact (at_add_one hξ j).symm.trans (congrArg (crossAt A ξ) (by omega))
      · simpa only [(at_structure hξ j).2.1] using hc
  · intro j
    induction j with
    | zero => exact hbase.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, back_moveBack]
      · congr 1
        have hh := at_at hξ (-(j : ℤ)) (-1)
        change crossAt A (crossAt A ξ (-(j : ℤ))) (-1) = _
        rw [hh]
        congr 1
        omega
      · simpa only [(at_structure hξ (-(j : ℤ))).2.1] using hc

theorem at_moveBack {A : Config → Vertex → ℝ} {ξ : State}
    (hξ : IsCrossing A ξ)
    (hc : ∀ z x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) (m n : ℤ) :
    crossAt A (moveBack A (crossAt A ξ m)) n =
      translateState A (crossAt A ξ m).q (crossAt A ξ (n + m)) := by
  have he : moveBack A (crossAt A ξ m) =
      translateState A (crossAt A ξ m).q (crossAt A ξ m) := by
    simp only [moveBack, translateState, sub_self]
  rw [he, at_translateState (at_structure hξ m).1, at_at hξ]
  simpa only [(at_structure hξ m).2.1] using hc (crossAt A ξ m).q

theorem moveBack_coordinates {A : Config → Vertex → ℝ} {ξ : State}
    (hq : ξ.q = 0) (hξ : IsCrossing A ξ)
    (hc : ∀ z x, A (latticeShift z ξ.ω) x = A ξ.ω (x + z) - A ξ.ω z) (m : ℤ) :
    (moveBack A (crossAt A ξ m)).ω = latticeShift (zPos A ξ m) ξ.ω ∧
      ∀ n : ℤ,
        zPos A (moveBack A (crossAt A ξ m)) n = zPos A ξ (n + m) - zPos A ξ m ∧
        xMinus A (moveBack A (crossAt A ξ m)) n = xMinus A ξ (n + m) - zPos A ξ m ∧
        xPlus A (moveBack A (crossAt A ξ m)) n = xPlus A ξ (n + m) - zPos A ξ m := by
  constructor
  · simp only [moveBack, zPos, hq, sub_zero, (at_structure hξ m).2.1]
  · intro n
    simp only [zPos, xMinus, xPlus, at_moveBack hξ hc, translateState, moveBack_q,
      hq, sub_zero]
    constructor
    · trivial
    · constructor <;> simp only [corner] <;> abel

end OneCornerCrossingAux

theorem Route.F108 (hF101 : Stmt.F101) : Stmt.F108 := by
  intro P inst hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [OneCornerCrossingAux.ae_mem_crossSet
    (OneCornerCrossingAux.aemeasurable_level_coordinate hC hr₁ hr₂),
    OneCornerCrossingAux.ae_crossMeasure_environment
      (OneCornerCrossingAux.ae_level_covariance hF101 P hP hC hr₁ hr₂)] with ξ hξ hc
  have hi := OneCornerCrossingAux.shift_iterates hξ.1 hξ.2 hc.1 hc.2
  constructor
  · intro j
    rw [hi.1 j]
    exact OneCornerCrossingAux.moveBack_coordinates hξ.1 hξ.2 hc.2 j
  · intro j
    rw [hi.2 j]
    simpa only [sub_eq_add_neg] using
      OneCornerCrossingAux.moveBack_coordinates hξ.1 hξ.2 hc.2 (-(j : ℤ))

end AhlbergHoffman.A2.PartF
