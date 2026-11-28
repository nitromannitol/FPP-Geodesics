/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeMonotone.ChartIiiA
public import AhlbergHoffman.A2.PartF.Route.ConeMonotone.ChartIiiAEast
public import AhlbergHoffman.A2.PartF.Route.ConeMonotone.ChartIiiAUpsilon
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Topology

/-!
# The two sides of `Υ`

`Route.F252`, with `a = G_{-ρ_ℓ}(x)`, `b = G_{q₂}(x)`, `Υ = lineOfRays a b`:

* `y` is right of `Υ`: the vertices of `a` lie in `Q⁻(x, H₀)` and those of `b` in `Q⁺(x, H₀)`, so the eastward
  ray `y + (j, 0)` avoids both (`s_J (y₁ - x₁) - H₀ > 0` because `ℓ(H₀) s_J ≥ 2 H₀ + 10`) and is strictly between them in
  the order of ends (`endsCCW_east`); `endsCCW_iff_isRightOf_of_disjoint` gives that its first vertex `y` is on the right.
* the tail of `G_{q₁}(y)` is left of `Υ`: `G_{q₁}(y)` lies in `Q⁺(y, H₀)`, disjoint from `Q⁻(x, H₀) ∋ a`, and does
  not coalesce with `b` (different slopes), so the end order `(a, b, G_{q₁}(y))` (`G_{q₂} ≺ G_{q₁} ≺ G_{-ρ_ℓ}` in the
  cut order at `x`) gives the eventual left side.
* `G_{q₁}(y)` misses `Q⁻(x, H₀)` since it lies in `Q⁺(y, H₀)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeMonotoneAux

/-- Rays with disjoint ranges do not coalesce (the common tail would be infinite; here a common vertex suffices). -/
theorem not_coalesce_of_disjoint {g h : Ray} (hd : Disjoint (range g) (range h)) : ¬ Coalesce g h := by
  rintro ⟨i, j, hij⟩
  have h0 := hij 0
  rw [add_zero, add_zero] at h0
  exact Set.disjoint_left.1 hd ⟨i, rfl⟩ ⟨j, h0.symm⟩

/-- The left-hand side criterion of the line of two rays: a ray `k` not coalescing with `a`, `b`, with `EndsCCW a b k`, is
eventually on the left of `lineOfRays a b` (the right-hand criterion for `(b, a)`). -/
theorem eventually_isLeftOf_of_endsCCW {ω : Config} (hω : IsMetricConfig ω) {v x : Vertex} {a b k : Ray}
    (ha : a ∈ rays ω v) (hb : b ∈ rays ω v) (hab : a ≠ b) (hk : k ∈ rays ω x)
    (hka : ¬ Coalesce k a) (hkb : ¬ Coalesce k b) (h : EndsCCW a b k) :
    ∀ᶠ j in atTop, Planar.IsLeftOf (Planar.lineOfRays a b) (k j) := by
  have h0 : a 0 = b 0 := ha.1.trans hb.1.symm
  have hswap : Planar.lineOfRays b a = fun n => Planar.lineOfRays a b (-n) :=
    funext (PartC.OuterConeArcs.lineOfRays_swap h0 hab)
  have key := PartB.Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays hω hb ha hab.symm hk hkb hka
  rw [hswap] at key
  simp only [Planar.isRightOf_neg_iff] at key
  exact key.1 h.rotate

/-- The eastward ray from a vertex is a simple lattice ray. -/
theorem east_isRay (y : Vertex) :
    Planar.IsRay Planar.squareLattice (fun j : ℕ => ((y.1 + (j : ℤ), y.2) : Vertex)) := by
  refine ⟨fun n => ?_, fun i j h => ?_⟩
  · rw [Planar.squareLattice_adj_iff]
    left
    simp only [Nat.cast_add, Nat.cast_one, and_true]
    ring
  · have := congrArg Prod.fst h
    simp only at this
    omega

/-- The eastward ray from `y` avoids the upper and the lower cone of `x`, if `y₂ = x₂` and `y₁ - x₁ ≥ ℓ(H₀)`. -/
theorem east_notMem_cones {H₀ : ℝ} {x y : Vertex} (hy : y.2 = x.2) (hℓ : (ell H₀ : ℤ) ≤ y.1 - x.1) (j : ℕ) :
    ((y.1 + (j : ℤ), y.2) : Vertex) ∉ Qminus x H₀ ∧ ((y.1 + (j : ℤ), y.2) : Vertex) ∉ Qplus x H₀ := by
  have hge := ell_ge H₀
  have hℓ' : ((ell H₀ : ℕ) : ℝ) ≤ (y.1 : ℝ) - x.1 := by
    have h : (((ell H₀ : ℕ) : ℤ) : ℝ) ≤ ((y.1 - x.1 : ℤ) : ℝ) := Int.cast_le.2 hℓ
    push_cast at h
    exact h
  have hyr : (y.2 : ℝ) = x.2 := by rw [hy]
  have hs : sJ = 1 / 3 := rfl
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hab := le_abs_self (((y.1 : ℝ) + j) - x.1)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_Qminus, hs] at h
    simp only at h
    push_cast at h
    rw [hyr] at h
    linarith
  · rw [mem_Qplus, hs] at h
    simp only at h
    push_cast at h
    rw [hyr] at h
    linarith

end ConeMonotoneAux

/-- **The two sides of `Υ`**: `y` is right of `Υ`, the remote tail of `G_{q₁}(y)` is left of `Υ`, and `G_{q₁}(y)` misses `Q⁻(x, H₀)`. -/
theorem Route.F252 (hF250 : Stmt.F250) (hF251 : Stmt.F251) (hF238 : Stmt.F238) (hF239 : Stmt.F239)
    (hF210 : Stmt.F210) : Stmt.F252 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  filter_upwards [ae_isMetricConfig P hP, NonCoalescenceAux.ae_canon_net_mem_rays hQ hC,
    NonCoalescenceAux.ae_canon_net hQ hC, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ,
    hF251 P hP hμ hQ hC hJ, hF210 P hP hμ hQ hC hJ.isChartArc] with
    ω hω hrays hnet h238 h239 h251 h210
  intro H₀ hH₀ x y hy hℓ hHx hHy q₁ hq₁ q₂ hq₂ hr
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  have ha : C.G (-J.ρl) ω x ∈ rays ω x := hrays _ hnegl x
  have hb : C.G q₂ ω x ∈ rays ω x := hrays _ hq₂.1 x
  have hk : C.G q₁ ω y ∈ rays ω y := hrays _ hq₁.1 y
  have hA : ∀ k, C.G (-J.ρl) ω x k ∈ Qminus x H₀ :=
    h239 x H₀ hHx _ ha (-J.ρl) (hQ.1 hnegl) (by rw [neg_neg]; exact ⟨hJ.2.2.2.1, Or.inl rfl⟩)
      ((hnet _ hnegl).2 x)
  have hB : ∀ k, C.G q₂ ω x k ∈ Qplus x H₀ :=
    h238 x H₀ hHx _ hb q₂ ⟨hQ.1 hq₂.1, hq₂.2⟩ ((hnet _ hq₂.1).2 x)
  have hK : ∀ k, C.G q₁ ω y k ∈ Qplus y H₀ :=
    h238 y H₀ hHy _ hk q₁ ⟨hQ.1 hq₁.1, hq₁.2⟩ ((hnet _ hq₁.1).2 y)
  obtain ⟨hne, htree, -, -⟩ := h251 x H₀ hHx q₂ hq₂
  have hsep := (hF250 hH₀ hy hℓ).1
  have hdisK : Disjoint (range (C.G q₁ ω y)) (Qminus x H₀) := by
    refine Set.disjoint_left.2 ?_
    rintro w ⟨k, rfl⟩ hw
    have h : C.G q₁ ω y k ∈ Qplus y H₀ ∩ Qminus x H₀ := ⟨hK k, hw⟩
    rw [hsep] at h
    exact h
  have hdisKA : Disjoint (range (C.G q₁ ω y)) (range (C.G (-J.ρl) ω x)) := by
    refine Set.disjoint_left.2 ?_
    rintro w hw ⟨k, rfl⟩
    exact Set.disjoint_left.1 hdisK hw (hA k)
  have hap := Glue.isRay_planar hω.1 ha.2
  have hbp := Glue.isRay_planar hω.1 hb.2
  refine ⟨?_, ?_, hdisK⟩
  · have hroot : C.G q₂ ω x 0 = C.G (-J.ρl) ω x 0 := hb.1.trans ha.1.symm
    have hyx : x.1 ≤ y.1 := by
      have := ConeMonotoneAux.ell_ge H₀
      have h2 : (0 : ℤ) ≤ (ell H₀ : ℤ) := Int.natCast_nonneg _
      omega
    have hdisA : Disjoint (range (fun j : ℕ => ((y.1 + (j : ℤ), y.2) : Vertex)))
        (range (C.G (-J.ρl) ω x)) := by
      refine Set.disjoint_left.2 ?_
      rintro w ⟨j, rfl⟩ ⟨k, hk'⟩
      have := hA k
      rw [hk'] at this
      exact (ConeMonotoneAux.east_notMem_cones hy hℓ j).1 this
    have hdisB : Disjoint (range (fun j : ℕ => ((y.1 + (j : ℤ), y.2) : Vertex)))
        (range (C.G q₂ ω x)) := by
      refine Set.disjoint_left.2 ?_
      rintro w ⟨j, rfl⟩ ⟨k, hk'⟩
      have := hB k
      rw [hk'] at this
      exact (ConeMonotoneAux.east_notMem_cones hy hℓ j).2 this
    have hE := ConeMonotoneAux.endsCCW_east hap.injective hbp.injective hA hB hy hyx
    have h := (PartB.Late.endsCCW_iff_isRightOf_of_disjoint hap hbp (ConeMonotoneAux.east_isRay y)
      hroot htree hne hdisA hdisB).1 hE
    simpa using h
  · have hnca : ¬ Coalesce (C.G q₁ ω y) (C.G (-J.ρl) ω x) :=
      ConeMonotoneAux.not_coalesce_of_disjoint hdisKA
    have hncb : ¬ Coalesce (C.G q₁ ω y) (C.G q₂ ω x) := fun hc => by
      have := PartA.slope_eq_of_busemannLinearTo_coalesce ((hnet q₁ hq₁.1).2 y) ((hnet q₂ hq₂.1).2 x) hc
      rw [this] at hr
      exact lt_irrefl _ hr
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h210 x q₁ hq₁ q₂ hq₂ hr
    have hposr : ¬ Coalesce (C.G J.ρr ω x) (C.G J.rStar ω x) := NonCoalescenceAux.not_coalesce_of_endsLT c1
    have hq₂E : ¬ Coalesce (C.G q₂ ω x) (C.G J.rStar ω x) :=
      NonCoalescenceAux.not_coalesce_of_endsLE c2 hposr
    have hq₁E : ¬ Coalesce (C.G q₁ ω x) (C.G J.rStar ω x) :=
      NonCoalescenceAux.not_coalesce_of_endsLE (PartD.EndsLT.endsLE c3) hq₂E
    have hnc : ¬ Coalesce (C.G q₁ ω x) (C.G (-J.ρl) ω x) := fun hc =>
      hnca (PartA.coalesce_trans ((hnet q₁ hq₁.1).1 y x) hc)
    have m1 : PartD.EndsLT (C.G J.rStar ω x) (C.G q₁ ω x) (C.G (-J.ρr) ω x) :=
      PartD.EndsLE.trans_endsLT c4 c5
    have m2 := PartD.EndsLE.trans (PartD.EndsLT.endsLE m1) c6
    have m3 := PartD.EndsLE.trans_endsLT m2 c7
    have m4 := PartD.EndsLE.trans (PartD.EndsLT.endsLE m3) c8
    have Ta : EndsCCW (C.G J.rStar ω x) (C.G q₂ ω x) (C.G q₁ ω x) :=
      NonCoalescenceAux.endsCCW_of_endsLT c3 hq₂E
    have Tb : EndsCCW (C.G J.rStar ω x) (C.G q₁ ω x) (C.G (-J.ρl) ω x) :=
      NonCoalescenceAux.endsCCW_of_endsLE m4 hnc hq₁E
    have h4 := (PartB.B10.inner Ta Tb).rotate.rotate
    have h6 : EndsCCW (C.G (-J.ρl) ω x) (C.G q₂ ω x) (C.G q₁ ω y) :=
      (PartB.GapSetAux.endsCCW_congr_coalesce_all ⟨0, 0, fun _ => rfl⟩ ⟨0, 0, fun _ => rfl⟩
        ((hnet q₁ hq₁.1).1 x y)).1 h4
    exact ConeMonotoneAux.eventually_isLeftOf_of_endsCCW hω ha hb hne hk hnca hncb h6

end AhlbergHoffman.A2.PartF
