/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Stability.Raise
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.Statements.IsBigeodesic

/-!
# Part 1 raising helpers

Geodesics, rays and bigeodesics survive an increase of the weights off their edges.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

theorem isGeodesic_raise {ω ω' : Config} (hle : ∀ e, ω e ≤ ω' e) {u v : ℤ × ℤ} (p : grid.Walk u v)
    (hp : IsGeodesic ω p) (heq : walkCost ω' p = walkCost ω p) : IsGeodesic ω' p := by
  unfold IsGeodesic at *
  refine le_antisymm ?_ (Glue.passageTime_le ω' p |> fun h => ?_)
  · rw [heq, hp]; exact R418.Trap.passageTime_mono hle u v
  · exact h

theorem isRay_raise {ω ω' : Config} (hle : ∀ e, ω e ≤ ω' e) {g : ℕ → ℤ × ℤ} (hg : IsRay ω g)
    (h : ∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) :
    IsRay ω' g := by
  obtain ⟨hadj, hgeo⟩ := hg
  refine ⟨hadj, fun i n => isGeodesic_raise hle _ (hgeo i n) ?_⟩
  apply NNReal.coe_injective
  rw [R418.Exist.walkCost_raySegment, R418.Exist.walkCost_raySegment]
  exact Finset.sum_congr rfl fun k _ => by rw [h (i + k) _ rfl]

end AhlbergHoffman.Bigeo.Part1
