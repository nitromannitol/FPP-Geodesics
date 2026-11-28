/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart
public import AhlbergHoffman.Infra.Convex.Chart

/-!
# Countable chart cover: frames and the order coordinate (P1-24)

The four quarter-turn frames and the estimate that, near a label with a singleton contact arc pointing
into the open upper half-plane, a small window of the order coordinate `r(ρ) = ρ(e₁)` on the open upper
arc forces norm closeness.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

/-- The four quarter turns of the standard frame. -/
noncomputable def fourFrames : Set R418.Frame :=
  {R418.Frame.std, R418.Frame.std.turn, R418.Frame.std.turn.turn, R418.Frame.std.turn.turn.turn}

theorem fourFrames_countable : fourFrames.Countable :=
  ((((Set.finite_singleton _).insert _).insert _).insert _).countable

theorem exists_fourFrames_pos {d : Plane} (hd : d ≠ 0) :
    ∃ F ∈ fourFrames, 0 < inner ℝ F.e₂ d := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon R418.Frame.std (by simp [fourFrames])
  have h2 := hcon R418.Frame.std.turn (by simp [fourFrames])
  have h3 := hcon R418.Frame.std.turn.turn (by simp [fourFrames])
  have h4 := hcon R418.Frame.std.turn.turn.turn (by simp [fourFrames])
  simp [R418.Frame.turn, R418.Frame.std, Convex.inner_eq] at h1 h2 h3 h4
  apply hd
  rw [Convex.eq_iff]
  constructor <;> simp <;> linarith

end AhlbergHoffman.Bigeo.Part1
