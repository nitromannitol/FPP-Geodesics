/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Maps

/-!
# Translated orbits and crossing orbits have the same edge indices

For a map `F` (successor or predecessor) with covariance, and its translated version `T`, the
`n`-th iterates of a reference state under `T` and under `F` have the same edge index, provided
the translated profile law holds at each step.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartB.CornerFlux

open Contour CrossingState Cur

variable {L : Config → ℝ} {B : Config → ℝ → Cocycle}

/-- `ζ` is `η` seen from `z` through an increasing change of values. -/
def SeenFrom (η ζ : CrossingState L B) (z : Vertex) : Prop :=
  ∃ φ : ℝ → ℝ, StrictMono φ ∧ (∀ x, Profile B ζ.ω ζ.t x = φ (Profile B η.ω η.t (x + z))) ∧
    ζ.s = φ η.s

theorem orbit_edge_corr (F T : CrossingState L B → CrossingState L B)
    (hFω : ∀ ξ, (F ξ).ω = ξ.ω) (hFt : ∀ ξ, (F ξ).t = ξ.t) (hFs : ∀ ξ, (F ξ).s = ξ.s)
    (hFo : ∀ ξ, IsOutgoing (Profile B ξ.ω ξ.t) ξ.s (F ξ).q (F ξ).i)
    (hcov : ∀ {ξ ξ' : CrossingState L B} {φ : ℝ → ℝ}, StrictMono φ → ∀ z : Vertex,
      (∀ x, Profile B ξ'.ω ξ'.t x = φ (Profile B ξ.ω ξ.t (x + z))) → ξ'.s = φ ξ.s →
      ξ.q = ξ'.q + z → ξ.i = ξ'.i → (F ξ').q = (F ξ).q - z ∧ (F ξ').i = (F ξ).i)
    (hT : ∀ (ζ : CrossingState L B) (h : TransAt L B (F ζ).q ζ.ω ζ.t),
      T ζ = translateState (F ζ).q ζ (F ζ).i h (hFo ζ))
    (ξ : CrossingState L B) (hq : ξ.q = 0)
    (hG : ∀ n, TransAt L B (F (T^[n] ξ)).q (T^[n] ξ).ω (T^[n] ξ).t) :
    ∀ n, (T^[n] ξ).q = 0 ∧ (T^[n] ξ).i = (F^[n] ξ).i ∧
      SeenFrom (F^[n] ξ) (T^[n] ξ) (F^[n] ξ).q := by
  intro n
  induction n with
  | zero =>
    refine ⟨hq, rfl, id, strictMono_id, fun x => ?_, rfl⟩
    simp [hq]
  | succ n ih =>
    obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := ih
    have hTr := hG n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize T^[n] ξ = ζ at *
    generalize F^[n] ξ = η at *
    have hTz := hT _ hTr
    have hc := hcov hφ η.q hf hs (by rw [hq0, zero_add]) hi.symm
    have hwη : (F ζ).q + η.q = (F η).q := by rw [hc.1]; abel
    have hm := hTr.1
    rw [hTz]
    refine ⟨rfl, hc.2, ?_⟩
    refine ⟨fun u => (φ u - φ (Profile B η.ω η.t (F η).q)) / mShift B ζ.ω (F ζ).q ζ.t, ?_, fun x => ?_, ?_⟩
    · exact (strictMono_affinePhase (a := φ (Profile B η.ω η.t (F η).q)) hm).comp hφ
    · show Profile B (latticeShift (F ζ).q ζ.ω) (rParam L B ζ.ω (F ζ).q ζ.t) x = _
      rw [hTr.2.2.2 x, hf (x + (F ζ).q), hf (F ζ).q, hFω, hFt, add_assoc, hwη]
    · show (ζ.s - Profile B ζ.ω ζ.t (F ζ).q) / mShift B ζ.ω (F ζ).q ζ.t = _
      rw [hs, hf (F ζ).q, hFs, hwη]

end AhlbergHoffman.A2.PartB.CornerFlux
