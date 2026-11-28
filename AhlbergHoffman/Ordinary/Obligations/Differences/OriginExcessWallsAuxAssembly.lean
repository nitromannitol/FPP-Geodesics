/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Ordinary.Obligations.Differences.TwoTailsHit
public import AhlbergHoffman.Ordinary.Obligations.Differences.ExcessOfWalksHittingTails
public import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessWallsAuxGeometry
public import AhlbergHoffman.Ordinary.Obligations.Differences.OriginExcessWallsAuxEstimate

/-!
# Helper lemmas: assembly of the lower bound of (7.3) for a bracket of two walls

Source: Part I, Section 7 ((7.3), lower bound: the path `p → z` hits one tail,
cancellation at the hit vertex with (W), then (M) for `T(p,0)`, `T(w,0)`, `T(p,w)`).

`passExcess_le_of_two_walls_main` is the statement of `eventually_passExcess_le_of_two_walls`: the tails of the two walls are the two tails of
the hit theorem (their directions are those of the periods, `p n` and `z n` go to infinity in the directions `-u`
and `u`); the hit vertex is cancelled using (W) at `s i = -⌊R n / |Q i|⌋ Q i`, and the three passage times are
estimated by (M).
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.OriginExcessWallsAux

open AhlbergHoffman

/-- **The lower bound of (7.3) for a bracket of two walls** (Part I, Section 7): the proof of `eventually_passExcess_le_of_two_walls`. -/
theorem passExcess_le_of_two_walls_main (ω : Config) (μ : PlaneNorm)
    (hM : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ x y : ℤ × ℤ, Shape.supNorm x ≤ A * R →
      Shape.supNorm y ≤ A * R → |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * R)
    (w : Fin 2 → ℤ → ℤ × ℤ) (N : Fin 2 → ℕ+) (Q : Fin 2 → ℤ × ℤ) (v : Fin 2 → Plane)
    (hadj : ∀ i n, grid.Adj (w i n) (w i (n + 1))) (hinj : ∀ i, Function.Injective (w i)) (h0 : ∀ i, w i 0 = 0)
    (hper : ∀ i (j : ℤ), w i (j * N i) = j • Q i) (hv : ∀ i, v i = ‖toPlane (Q i)‖⁻¹ • toPlane (Q i))
    (hW : ∀ i, ∀ lam : ℝ, lam < 1 → ∃ C : ℝ, ∀ s t : ℤ, s < 0 → 0 ≤ t →
      lam * passageTime ω (w i s) (w i 0) - C ≤ (passageTime ω (w i s) (w i t) : ℝ) - passageTime ω (w i 0) (w i t))
    (hne : v 0 ≠ v 1) (harc : 0 < inner ℝ (v 0) (v 1)) (u : Plane) (hu : ‖u‖ = 1)
    (hbr : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ u = c₁ • v 0 + c₂ • v 1) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (p z : ℕ → ℤ × ℤ) (hp : ∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C)
    (hz : Tendsto (fun n => ‖toPlane (z n)‖ / R n) atTop atTop)
    (hzu : Tendsto (fun n => unitDir (z n)) atTop (𝓝 u)) (lam ε : ℝ) (hlam : lam < 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, passExcess ω 0 (p n) (z n) ≤
      (max (μ.1 u - lam * μ.1 (v 0) + μ.1 (u - v 0)) (μ.1 u - lam * μ.1 (v 1) + μ.1 (u - v 1)) + ε) * R n := by
  have hQ : ∀ i, Q i ≠ 0 := fun i => wall_period_ne_zero (hinj i) (h0 i) (hper i)
  have hQp : ∀ i, toPlane (Q i) ≠ 0 := fun i => Shape.toPlane_ne_zero (hQ i)
  have hqpos : ∀ i, 0 < ‖toPlane (Q i)‖ := fun i => norm_pos_iff.2 (hQp i)
  have hv1 : ∀ i, ‖v i‖ = 1 := fun i => by
    rw [hv i, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hqpos i).ne']
  -- the two tails and the points `p n`, `z n`
  have hdir : ∀ i, Tendsto (fun k : ℕ => unitDir (w i (k : ℤ))) atTop (𝓝 (v i)) := fun i => by
    rw [hv i]
    exact tendsto_unitDir_wall (hadj i) (hper i) (hQ i)
  obtain ⟨hpu, hpn⟩ := tendsto_unitDir_of_approx hR hu hp
  have hzn : Tendsto (fun n => ‖toPlane (z n)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hz
    filter_upwards [hR.eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) ≤ R n := by exact_mod_cast hn
    exact div_le_self (norm_nonneg _) this
  have hhit := eventually_exists_mem_support_of_two_tails (fun i (k : ℕ) => w i (k : ℤ))
    (fun i n => by
      have := hadj i (n : ℤ)
      push_cast
      exact this)
    (fun i => (hinj i).comp Nat.cast_injective) (fun i => by simpa using h0 i) v hv1 hdir hne harc u hbr p z hpn
    hpu hzn hzu
  -- the constants of (W)
  choose C hC using fun i => hW i lam hlam
  -- the asymptotics
  have hest : ∀ i, ∀ᶠ n in atTop,
      (passageTime ω (p n) 0 : ℝ) -
          lam * passageTime ω ((-(⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ)) • Q i) 0 + C i +
        passageTime ω (p n) ((-(⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ)) • Q i) ≤
      (μ.1 u - lam * μ.1 (v i) + μ.1 (u - v i) + ε) * R n := fun i => by
    rw [hv i]
    exact eventually_wall_term_le ω μ hM (Q i) (hQp i) u hu R hR p hp (fun n => ⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊)
      (fun n => (floor_facts (hqpos i) (R n)).1) (fun n => (floor_facts (hqpos i) (R n)).2) lam (C i) ε hε
  have hbig : ∀ i, ∀ᶠ n in atTop, ‖toPlane (Q i)‖ ≤ R n := fun i => by
    filter_upwards [hR.eventually_ge_atTop ⌈‖toPlane (Q i)‖⌉₊] with n hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  filter_upwards [hhit, hest 0, hest 1, hbig 0, hbig 1] with n hn e0 e1 hb0 hb1
  have hjpos : ∀ i, ‖toPlane (Q i)‖ ≤ R n → 1 ≤ ⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ := fun i hi =>
    (Nat.one_le_floor_iff _).2 ((one_le_div (hqpos i)).2 hi)
  have hb : ∀ i, ‖toPlane (Q i)‖ ≤ R n := fun i => by fin_cases i <;> assumption
  -- cancellation at the hit vertex
  have hWs : ∀ (i : Fin 2) (k : ℕ),
      lam * passageTime ω ((-(⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ)) • Q i) 0 - C i ≤
        (passageTime ω ((-(⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ)) • Q i) (w i (k : ℤ)) : ℝ) -
          passageTime ω 0 (w i (k : ℤ)) := fun i k => by
    have hj : (1 : ℤ) ≤ (⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ) := by exact_mod_cast hjpos i (hb i)
    have hNpos : (0 : ℤ) < ((N i : ℕ) : ℤ) := by exact_mod_cast (N i).pos
    have hneg : (-(⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ)) * ((N i : ℕ) : ℤ) < 0 :=
      mul_neg_of_neg_of_pos (by omega) hNpos
    have := hC i _ (k : ℤ) hneg (Int.natCast_nonneg k)
    rwa [hper i, h0 i] at this
  have key := passExcess_le_of_forall_walk_mem_tails ω (fun i (k : ℕ) => w i (k : ℤ)) (p n) (z n) hn
    (fun i => (-(⌊(R n : ℝ) / ‖toPlane (Q i)‖⌋₊ : ℤ)) • Q i) lam C hWs
  refine key.trans (max_le ?_ ?_)
  · refine e0.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact add_le_add_left (le_max_left _ _) ε
  · refine e1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact add_le_add_left (le_max_right _ _) ε

end AhlbergHoffman.Ordinary.OriginExcessWallsAux
