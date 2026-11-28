/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic

/-!
# Helpers for the excess of a line (B2-excess)

Additivity of the passage time along a bigeodesic, and the splitting of the excess
`e_N(y) = T(q_{-N}, y) + T(y, q_N) - T(q_{-N}, q_N)` into a forward and a backward half.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Passage times add along a bigeodesic, for consecutive segments starting at index `i`. -/
theorem excess_aux_ray_add (ω : Config) {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q) (i : ℤ)
    {a b : ℕ} (hab : a ≤ b) :
    (passageTime ω (q i) (q (i + (b : ℤ))) : ℝ) =
      passageTime ω (q i) (q (i + (a : ℤ))) + passageTime ω (q (i + (a : ℤ))) (q (i + (b : ℤ))) := by
  have hg : (fun k : ℕ => q (i + (k : ℤ))) ∈ rays ω (q i) := ⟨by simp, hbi i⟩
  have := R418.passageTime_ray_add hg (i := 0) (j := a) (k := b) (Nat.zero_le _) hab
  simpa using this

/-- The forward half of the excess: `T(y, q_N) - T(q_0, q_N)`. -/
noncomputable def excessAuxFwd (ω : Config) (q : ℤ → ℤ × ℤ) (y : ℤ × ℤ) (N : ℕ) : ℝ :=
  (passageTime ω y (q (N : ℤ)) : ℝ) - passageTime ω (q 0) (q (N : ℤ))

/-- The backward half of the excess: `T(q_{-N}, y) - T(q_{-N}, q_0)`. -/
noncomputable def excessAuxBwd (ω : Config) (q : ℤ → ℤ × ℤ) (y : ℤ × ℤ) (N : ℕ) : ℝ :=
  (passageTime ω (q (-(N : ℤ))) y : ℝ) - passageTime ω (q (-(N : ℤ))) (q 0)

/-- The excess splits as the sum of its forward and backward halves. -/
theorem excess_aux_eq_fwd_add_bwd (ω : Config) {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (y : ℤ × ℤ) (N : ℕ) :
    (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
        passageTime ω (q (-(N : ℤ))) (q (N : ℤ)) =
      excessAuxFwd ω q y N + excessAuxBwd ω q y N := by
  have h := excess_aux_ray_add ω hbi (-(N : ℤ)) (a := N) (b := 2 * N) (by omega)
  have e1 : -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) := by push_cast; ring
  have e2 : -(N : ℤ) + ((N : ℕ) : ℤ) = 0 := by ring
  rw [e1, e2] at h
  unfold excessAuxFwd excessAuxBwd
  linarith

/-- The excess is nonnegative (triangle inequality). -/
theorem excess_aux_nonneg (ω : Config) (q : ℤ → ℤ × ℤ) (y : ℤ × ℤ) (N : ℕ) :
    0 ≤ (passageTime ω (q (-(N : ℤ))) y : ℝ) + passageTime ω y (q (N : ℤ)) -
        passageTime ω (q (-(N : ℤ))) (q (N : ℤ)) := by
  have := R418.passageTime_tri ω (q (-(N : ℤ))) y (q (N : ℤ))
  linarith

/-- The forward half is antitone in `N`. -/
theorem excess_aux_fwd_succ_le (ω : Config) {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (y : ℤ × ℤ) (N : ℕ) : excessAuxFwd ω q y (N + 1) ≤ excessAuxFwd ω q y N := by
  have h := excess_aux_ray_add ω hbi 0 (a := N) (b := N + 1) (by omega)
  have e1 : (0 : ℤ) + ((N + 1 : ℕ) : ℤ) = ((N : ℕ) : ℤ) + 1 := by push_cast; ring
  have e2 : (0 : ℤ) + ((N : ℕ) : ℤ) = ((N : ℕ) : ℤ) := by ring
  rw [e2] at h
  have e3 : (0 : ℤ) + ((N + 1 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) := by ring
  rw [e3] at h
  have htri := R418.passageTime_tri ω y (q (N : ℤ)) (q ((N + 1 : ℕ) : ℤ))
  unfold excessAuxFwd
  linarith

/-- The backward half is antitone in `N`. -/
theorem excess_aux_bwd_succ_le (ω : Config) {q : ℤ → ℤ × ℤ} (hbi : IsBigeodesic ω q)
    (y : ℤ × ℤ) (N : ℕ) : excessAuxBwd ω q y (N + 1) ≤ excessAuxBwd ω q y N := by
  have h := excess_aux_ray_add ω hbi (-((N + 1 : ℕ) : ℤ)) (a := 1) (b := N + 1) (by omega)
  have e1 : -((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ) = 0 := by ring
  have e2 : -((N + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = -(N : ℤ) := by push_cast; ring
  rw [e1, e2] at h
  have htri := R418.passageTime_tri ω (q (-((N + 1 : ℕ) : ℤ))) (q (-(N : ℤ))) y
  unfold excessAuxBwd
  linarith

/-- The forward half converges to `B⁺(y, q_0)`. -/
theorem excess_aux_fwd_tendsto (ω : Config) (q : ℤ → ℤ × ℤ) (y : ℤ × ℤ)
    (Bp : ℤ × ℤ → ℤ × ℤ → ℝ) (hBp : IsBusemann ω (fun k : ℕ => q (k : ℤ)) Bp) :
    Tendsto (fun N : ℕ => excessAuxFwd ω q y N) atTop (𝓝 (Bp y (q 0))) :=
  hBp y (q 0)

/-- The backward half converges to `B⁻(y, q_0)`. -/
theorem excess_aux_bwd_tendsto (ω : Config) (q : ℤ → ℤ × ℤ) (y : ℤ × ℤ)
    (Bm : ℤ × ℤ → ℤ × ℤ → ℝ) (hBm : IsBusemann ω (fun k : ℕ => q (-(k : ℤ))) Bm) :
    Tendsto (fun N : ℕ => excessAuxBwd ω q y N) atTop (𝓝 (Bm y (q 0))) := by
  refine (hBm y (q 0)).congr fun N => ?_
  unfold excessAuxBwd
  rw [R418.passageTime_comm ω y (q (-(N : ℤ))), R418.passageTime_comm ω (q 0) (q (-(N : ℤ)))]

end AhlbergHoffman.A2.EndBoundary
