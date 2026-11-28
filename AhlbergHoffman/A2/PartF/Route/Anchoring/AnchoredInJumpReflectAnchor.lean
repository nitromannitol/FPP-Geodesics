/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.Anchoring.AnchoredInJumpReflect

/-!
# Right anchoring is left anchoring of the reflection

* `Route.F603`: the reflected objects are given by the equations, `Hs` and `Hc` are involutions, so the slope and
  chart clauses of anchoring correspond (`D` and `int(J')` are the images of `D` and `int(J)`), the rays
  `G'_{ρ'±}(w'; ω') = H G_{ρ∓}(w; ω)` differ iff `G_{ρ+}(w; ω) ≠ G_{ρ-}(w; ω)`, and the jump of the cocycles is
  `B'_{ρ'+}(w', x') - B'_{ρ'-}(w', x') = B_{ρ-}(w, x) - B_{ρ+}(w, x) = B_{ρ+}(x, w) - B_{ρ-}(x, w)` by the
  antisymmetry of the cocycles `B_{ρ±}`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace AnchoringAux

/-- A cocycle is antisymmetric. -/
theorem cocycle_antisymm_of_isCocycle {b : Vertex → Vertex → ℝ} (hb : IsCocycle b) (x y : Vertex) :
    b y x = -b x y := by
  have h0 : b x x = 0 := by
    have h := hb x x x
    linarith
  have h1 := hb x y x
  linarith

end AnchoringAux

open AnchoringAux TwoSidedAux in
/-- **Right anchoring is left anchoring of the reflection.** -/
theorem Route.F603 (hF219 : Stmt.F219) : Stmt.F603 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Hv hHv Hr hHr Hc hHc Hs hHs J' O' hJ'l hJ'r hGp hGm hBp hBm Ms
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  have hHH := Hs_Hs hHs'
  filter_upwards [hF219 P hP hμ hQ hC hJ hO] with ω h219 x ρ
  have hint := mem_int_Hs_iff hsym hHs' hJ'l hJ'r (Hs ρ)
  rw [hHH] at hint
  unfold IsAnchoredRight IsAnchoredLeft
  rw [Hs_mem_slopeSet_iff hHs' hP ρ, hint]
  refine and_congr_right fun hDρ => and_congr_right fun hIρ => ?_
  have hcp : IsCocycle (O.Bp ρ ω) :=
    (h219 ρ ⟨hDρ, hIρ⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).1
  have hcm : IsCocycle (O.Bm ρ ω) :=
    (h219 ρ ⟨hDρ, hIρ⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).1
  have e1 : ∀ w', O'.Gp (Hs ρ) (Hc ω) w' = Hr (O.Gm ρ ω (Hv w')) := fun w' => by
    rw [hGp, hHH, Hc_Hc hHc]
  have e2 : ∀ w', O'.Gm (Hs ρ) (Hc ω) w' = Hr (O.Gp ρ ω (Hv w')) := fun w' => by
    rw [hGm, hHH, Hc_Hc hHc]
  have e3 : ∀ w', O'.Bp (Hs ρ) (Hc ω) w' (Hv x) = O.Bm ρ ω (Hv w') x := fun w' => by
    rw [hBp, hHH, Hc_Hc hHc, Hv_Hv hHv]
  have e4 : ∀ w', O'.Bm (Hs ρ) (Hc ω) w' (Hv x) = O.Bp ρ ω (Hv w') x := fun w' => by
    rw [hBm, hHH, Hc_Hc hHc, Hv_Hv hHv]
  constructor
  · rintro ⟨w, hne, hB⟩
    refine ⟨Hv w, ?_, ?_⟩
    · rw [e1, e2, Hv_Hv hHv]
      exact fun h => hne (Hr_injective hHv hHr h).symm
    · rw [e3, e4, Hv_Hv hHv]
      have := cocycle_antisymm_of_isCocycle hcp x w
      have := cocycle_antisymm_of_isCocycle hcm x w
      linarith
  · rintro ⟨w', hne, hB⟩
    refine ⟨Hv w', ?_, ?_⟩
    · rw [e1, e2] at hne
      exact fun h => hne (by rw [h])
    · rw [e3, e4] at hB
      have := cocycle_antisymm_of_isCocycle hcp x (Hv w')
      have := cocycle_antisymm_of_isCocycle hcm x (Hv w')
      linarith

end AhlbergHoffman.A2.PartF
