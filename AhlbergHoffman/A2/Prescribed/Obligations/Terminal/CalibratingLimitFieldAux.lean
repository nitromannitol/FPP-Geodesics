/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.PartA.NonAlternationAux
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Basic.Geodesic
public import Mathlib.Topology.Sequences

/-!
# Helpers for the calibrating limit field

Deterministic facts used to pass to a limit of the differences `T(·, z_n) - T(·, z_n)`:

* `calibratingLimit_abs_sub_le`: `|T(a, z) - T(a', z)| ≤ T(a, a')`;
* `calibratingLimit_exists_subseq`: a sequence of terminals has a subsequence along which all the
  differences `T(a, z_n) - T(a', z_n)` converge (compactness of a countable product of intervals);
* `calibratingLimit_sub_eq_of_isGeodesic`: along a geodesic walk the difference of the passage times to
  its endpoint at two of its vertices is the passage time between them.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The differences of passage times to a common endpoint are dominated by the passage time between
the starting points. -/
theorem calibratingLimit_abs_sub_le (ω : Config) (a a' z : ℤ × ℤ) :
    |(passageTime ω a z : ℝ) - passageTime ω a' z| ≤ passageTime ω a a' := by
  have h1 := R418.passageTime_tri ω a a' z
  have h2 := R418.passageTime_tri ω a' a z
  have h3 := R418.passageTime_comm ω a' a
  rw [abs_le]
  constructor <;> linarith

/-- A sequence of terminals has a subsequence along which every difference
`T(a, z_n) - T(a', z_n)` converges. -/
theorem calibratingLimit_exists_subseq (ω : Config) (z : ℕ → ℤ × ℤ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ a a' : ℤ × ℤ,
      Tendsto (fun n => (passageTime ω a (z (φ n)) : ℝ) - passageTime ω a' (z (φ n))) atTop
        (𝓝 (b a a')) := by
  let d : ℕ → (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun n q =>
    (passageTime ω q.1 (z n) : ℝ) - passageTime ω q.2 (z n)
  let s : Set ((ℤ × ℤ) × (ℤ × ℤ) → ℝ) :=
    Set.pi univ fun q => Icc (-(passageTime ω q.1 q.2 : ℝ)) (passageTime ω q.1 q.2)
  have hs : IsCompact s := isCompact_univ_pi fun q => isCompact_Icc
  have hd : ∀ n, d n ∈ s := fun n q _ => by
    have := calibratingLimit_abs_sub_le ω q.1 q.2 (z n)
    exact abs_le.1 this
  obtain ⟨c, -, φ, hφ, hc⟩ := hs.tendsto_subseq hd
  refine ⟨φ, hφ, fun a a' => c (a, a'), fun a a' => ?_⟩
  exact (tendsto_pi_nhds.1 hc) (a, a')

/-- Along a geodesic walk `p` from `x` to `z`, for `i ≤ k`, the difference
`T(p_i, z) - T(p_k, z)` is the passage time `T(p_i, p_k)`. -/
theorem calibratingLimit_sub_eq_of_isGeodesic {ω : Config} {x z : ℤ × ℤ} {p : grid.Walk x z}
    (hp : IsGeodesic ω p) {i k : ℕ} (hik : i ≤ k) :
    (passageTime ω (p.getVert i) z : ℝ) - passageTime ω (p.getVert k) z =
      passageTime ω (p.getVert i) (p.getVert k) := by
  have hd := R418.Trap.isGeodesic_drop hp i
  have hw : p.getVert k ∈ (p.drop i).support := by
    have := SimpleGraph.Walk.getVert_mem_support (p.drop i) (k - i)
    rwa [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hik] at this
  have := PartA.passageTime_add_of_mem_support (p.drop i) hd hw
  linarith

end AhlbergHoffman.A2.Prescribed
