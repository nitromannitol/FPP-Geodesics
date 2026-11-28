/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Opposite slopes on a line: the two arms and their excess

Source: Part I, Section 7.

For a bigeodesic `q`, the forward arm `j ↦ q j` and the backward arm `j ↦ q (-j)` are rays from `q 0`, and the
excess `L_{q 0}(q n, q (-m)) = T(q n, q 0) + T(q 0, q (-m)) - T(q n, q (-m))` vanishes for every `n, m` (every finite
segment of `q` is a minimizer). The Busemann functions of the two arms re-based at `q 0` are shifted by a constant.
-/

public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.LineSlopesAux

variable {ω : Config} {q : ℤ → ℤ × ℤ}

/-- The forward arm of a bigeodesic is a ray from `q 0`. -/
theorem forward_mem_rays (hq : IsBigeodesic ω q) : (fun j : ℕ => q j) ∈ rays ω (q 0) :=
  ⟨by simp, by simpa using hq 0⟩

/-- The backward arm of a bigeodesic is a ray from `q 0`. -/
theorem backward_mem_rays (hq : IsBigeodesic ω q) :
    (fun j : ℕ => q (-(j : ℤ))) ∈ rays ω (q 0) :=
  ⟨by simp, by simpa using R418.Sector.isBigeodesic_neg hq 0⟩

/-- Passage times add along a bigeodesic: `T(q (-m), q n) = T(q (-m), q 0) + T(q 0, q n)`. -/
theorem passageTime_line_add (hq : IsBigeodesic ω q) (m n : ℕ) :
    (passageTime ω (q (-(m : ℤ))) (q (n : ℤ)) : ℝ) =
      passageTime ω (q (-(m : ℤ))) (q 0) + passageTime ω (q 0) (q (n : ℤ)) := by
  have hg : (fun k : ℕ => q (-(m : ℤ) + k)) ∈ rays ω (q (-(m : ℤ))) := ⟨by simp, hq (-(m : ℤ))⟩
  have h := R418.passageTime_ray_add hg (i := 0) (j := m) (k := m + n) (Nat.zero_le _)
    (Nat.le_add_right _ _)
  have e0 : -(m : ℤ) + ((0 : ℕ) : ℤ) = -(m : ℤ) := by simp
  have e1 : -(m : ℤ) + (m : ℤ) = 0 := by simp
  have e2 : -(m : ℤ) + ((m + n : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
  simp only [Nat.cast_zero, add_zero, e1, e2] at h
  exact h

/-- The excess through `q 0` of the two arms of a bigeodesic vanishes. -/
theorem passExcess_line (hq : IsBigeodesic ω q) (n m : ℕ) :
    passExcess ω (q 0) (q (n : ℤ)) (q (-(m : ℤ))) = 0 := by
  have h := passageTime_line_add hq m n
  have e1 : (passageTime ω (q (n : ℤ)) (q 0) : ℝ) = passageTime ω (q 0) (q (n : ℤ)) :=
    R418.passageTime_comm ω _ _
  have e2 : (passageTime ω (q 0) (q (-(m : ℤ))) : ℝ) = passageTime ω (q (-(m : ℤ))) (q 0) :=
    R418.passageTime_comm ω _ _
  have e3 : (passageTime ω (q (n : ℤ)) (q (-(m : ℤ))) : ℝ) = passageTime ω (q (-(m : ℤ))) (q (n : ℤ)) :=
    R418.passageTime_comm ω _ _
  unfold passExcess
  linarith

/-- Re-basing a Busemann function at `w`: `B 0 y = B 0 w + B w y`. -/
theorem busemann_rebase {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (w y : ℤ × ℤ) : B 0 y = B 0 w + B w y :=
  R418.isBusemann_add hB 0 w y

end AhlbergHoffman.Ordinary.LineSlopesAux
