/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.Statements.IsBigeodesic

/-!
# Part 1 shift helpers

Transport of semi-infinite geodesics and bigeodesics under the lattice action on environments.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

theorem isRay_envAct_iff (z : ℤ × ℤ) (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsRay (R418.envAct z ω) g ↔ IsRay ω (fun n => g n + z) := by
  have h := R418.Trap.mem_rays_envAct_iff z ω (g 0) g
  simp only [rays, Set.mem_ofPred_eq, true_and] at h
  exact h

theorem isBigeodesic_envAct_iff_aux (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ) :
    IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v) := by
  unfold IsBigeodesic
  exact forall_congr' fun i => isRay_envAct_iff v ω _

end AhlbergHoffman.Bigeo.Part1
