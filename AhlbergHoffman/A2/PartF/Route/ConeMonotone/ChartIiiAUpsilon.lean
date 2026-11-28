/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Tail
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement

/-!
# The curve `Υ`

`Route.F251`: the rays `a = G_{-ρ_ℓ}(x)` and `b = G_{q₂}(x)` are geodesic rays from `x`
of a metric configuration, hence tree-like (unique finite geodesics) and planar rays. They are distinct: all
vertices of `a` lie in `Q⁻(x, H)` and all vertices of `b` in `Q⁺(x, H)`, and `Q⁺(x, H) ∩ Q⁻(x, H)` is finite while a
ray is injective. `isLine_lineOfRays` gives the line, whose vertices are vertices of `a` or `b`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeMonotoneAux

/-- The intersection of the two cones of one apex is finite. -/
theorem finite_cones_inter_apex (x : Vertex) (H : ℝ) : (Qplus x H ∩ Qminus x H).Finite := by
  refine ((Set.finite_Icc (x.1 - ⌈3 * H⌉) (x.1 + ⌈3 * H⌉)).prod
    (Set.finite_Icc (x.2 - ⌈H⌉) (x.2 + ⌈H⌉))).subset ?_
  rintro w ⟨h1, h2⟩
  rw [mem_Qplus] at h1
  rw [mem_Qminus] at h2
  have e1 : sJ * |(w.1 : ℝ) - x.1| ≤ H := by
    have := abs_nonneg ((w.2 : ℝ) - x.2)
    have := neg_abs_le ((w.2 : ℝ) - x.2)
    have := le_abs_self ((w.2 : ℝ) - x.2)
    linarith
  have e2 : |(w.2 : ℝ) - x.2| ≤ H := by
    have := abs_nonneg ((w.1 : ℝ) - x.1)
    have hs : 0 < sJ := by unfold sJ; norm_num
    rw [abs_le]
    constructor <;> nlinarith
  have e3 : |(w.1 : ℝ) - x.1| ≤ 3 * H := by
    unfold sJ at e1
    linarith
  have c1 := Int.le_ceil (3 * H)
  have c2 := Int.le_ceil H
  rw [abs_le] at e2 e3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : ((x.1 - ⌈3 * H⌉ : ℤ) : ℝ) ≤ (w.1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (w.1 : ℝ) ≤ ((x.1 + ⌈3 * H⌉ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((x.2 - ⌈H⌉ : ℤ) : ℝ) ≤ (w.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (w.2 : ℝ) ≤ ((x.2 + ⌈H⌉ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- A ray in the upper cone and in the lower cone of its root is impossible (it is injective, the intersection
is finite). -/
theorem ray_ne_of_cones {ω : Config} (hω : IsMetricConfig ω) {x : Vertex} {a b : Ray} (ha : a ∈ rays ω x)
    {H : ℝ} (hA : ∀ k, a k ∈ Qminus x H) (hB : ∀ k, b k ∈ Qplus x H) : a ≠ b := by
  rintro rfl
  have hinj := (Glue.isRay_planar hω.1 ha.2).injective
  refine (Set.infinite_range_of_injective hinj) ((finite_cones_inter_apex x H).subset ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨hB k, hA k⟩

end ConeMonotoneAux

/-- **The curve `Υ`**: `Υ = lineOfRays (G_{-ρ_ℓ}(x)) (G_{q₂}(x))` is a simple line confined to the two cones. -/
theorem Route.F251 (hF238 : Stmt.F238) (hF239 : Stmt.F239) : Stmt.F251 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  filter_upwards [ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    NonCoalescenceAux.ae_canon_net hQ hC, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ] with
    ω hω hrays hnet h238 h239
  intro x H hH q₂ hq₂
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  have ha : C.G (-J.ρl) ω x ∈ rays ω x := hrays _ hnegl x
  have hb : C.G q₂ ω x ∈ rays ω x := hrays _ hq₂.1 x
  have hA : ∀ k, C.G (-J.ρl) ω x k ∈ Qminus x H :=
    h239 x H hH _ ha (-J.ρl) (hQ.1 hnegl) (by rw [neg_neg]; exact ⟨hJ.2.2.2.1, Or.inl rfl⟩)
      ((hnet _ hnegl).2 x)
  have hB : ∀ k, C.G q₂ ω x k ∈ Qplus x H :=
    h238 x H hH _ hb q₂ ⟨hQ.1 hq₂.1, hq₂.2⟩ ((hnet _ hq₂.1).2 x)
  have hne := ConeMonotoneAux.ray_ne_of_cones hω ha hA hB
  have htree := Glue.treeLike_of_mem_rays hω.2.2 ha hb
  refine ⟨hne, htree, Planar.isLine_lineOfRays (Glue.isRay_planar hω.1 ha.2)
    (Glue.isRay_planar hω.1 hb.2) (ha.1.trans hb.1.symm) htree hne, ?_⟩
  rintro _ hz
  rcases Planar.range_lineOfRays_subset _ _ hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl (hA k)
  · exact Or.inr (hB k)

end AhlbergHoffman.A2.PartF
