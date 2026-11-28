/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.RayGlue

/-!
# Rays with positive weights are self-avoiding

Helper for P1-32: a ray (every segment a geodesic) of a configuration with positive weights is injective.
-/

@[expose] public section

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem injective_of_isRay_of_pos {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {g : ℕ → ℤ × ℤ}
    (hr : IsRay ω g) : Function.Injective g := by
  obtain ⟨hg, -⟩ := id hr
  have key : ∀ a b : ℕ, a ≤ b → g a = g b → a = b := by
    intro a b hab h
    have hp := Glue.isPath_raySegment hpos hr hg 0 b
    have hnd := hp.support_nodup
    rw [Glue.support_raySegment] at hnd
    exact List.inj_on_of_nodup_map hnd (List.mem_range.2 (by omega)) (List.mem_range.2 (by omega))
      (by simpa using h)
  intro a b h
  rcases le_total a b with hab | hab
  · exact key a b hab h
  · exact (key b a hab h.symm).symm

end AhlbergHoffman.Bigeo.Part1
