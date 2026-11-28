/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Confine
public import AhlbergHoffman.A2.PartB.LateAux.West
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyCone

/-!
# The deterministic setting of the late-witness assembly

For a fixed environment, the two reference families, a frame `A` and the end data they satisfy.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The pointwise data of the late-witness lemma for one environment: references are rays at every root,
their ends do not coalesce, the direction sets lie in the frame quadrants, and the upper one is the
quarter turn of the lower one. -/
structure Setup (ω : Config) (FL FU : ℤ × ℤ → ℕ → ℤ × ℤ) (A : Plane ≃ₗᵢ[ℝ] Plane) : Prop where
  metric : IsMetricConfig ω
  rayL : ∀ x, FL x ∈ rays ω x
  rayU : ∀ x, FU x ∈ rays ω x
  coalL : ∀ x y, Coalesce (FL x) (FL y)
  coalU : ∀ x y, Coalesce (FU x) (FU y)
  noncoal : ∀ x, ¬ Coalesce (FL x) (FU x)
  det : LinearMap.det A.toLinearMap = 1
  dirL : ∀ x, ∀ u ∈ dir (FL x), 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0
  dirU : ∀ x, ∀ u ∈ dir (FU x), 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1
  dirRot : ∀ x, dir (FU x) = planeRot '' dir (FL x)

theorem Setup.confine {ω : Config} {FL FU : ℤ × ℤ → ℕ → ℤ × ℤ} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (h : Setup ω FL FU A) {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω v)
    (hsect : EndsIcc (FL v) (FU v) g) {c : ℝ} (hc : -1 < c ∧ c < 1) {m : ℕ}
    (hcutL : Set.ncard {i : ℕ | (A (toPlane (FL v i - v))) 0 <
        c * |(A (toPlane (FL v i - v))) 1|} ≤ m)
    (hfinL : Set.Finite {i : ℕ | (A (toPlane (FL v i - v))) 0 <
        c * |(A (toPlane (FL v i - v))) 1|})
    (hcutU : Set.ncard {i : ℕ | (A (toPlane (FU v i - v))) 0 <
        c * |(A (toPlane (FU v i - v))) 1|} ≤ m)
    (hfinU : Set.Finite {i : ℕ | (A (toPlane (FU v i - v))) 0 <
        c * |(A (toPlane (FU v i - v))) 1|}) :
    ∀ i, ∃ p : Plane, c * |(A p) 1| ≤ (A p) 0 ∧
      ‖toPlane (g i - v) - p‖ ≤ (m : ℝ) + 1 :=
  sector_subset_cone_neighborhood_of_west h.metric (h.rayL v) (h.rayU v) hg (h.noncoal v) hsect A
    (fun _ hwb => not_endsCCW_west_of_rot h.metric (h.rayL v) (h.rayU v) (h.noncoal v) A
      h.det (h.dirL v) (h.dirU v) (h.dirRot v) hwb) hc hcutL hfinL hcutU hfinU

end AhlbergHoffman.A2.PartB.Late
