/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.Sides
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartB.GapSetAux.B10Order
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartA.LabelAuxOrder

/-!
# The non-coalescence bound: the end order of `G_q(z)` and `G_{ρ+}(z)` against `G_{-ρ_ℓ}(x₂)` and `g₂`

All statements are in the cut order at `Γ⋆ = end(G_{r⋆})`. Two almost sure facts (`ae_curve_order`) carry the argument,
for `ρ ∈ D ∩ int(J)`, every root `x` and every cut base `Γ⋆(y)` (the rays `G_{r⋆}(y)` coalesce, `r⋆ ∈ Q`):

* `Γ⋆ ≺ G_{ρ+}(x) ≺ G_{-ρ_ℓ}(x)` in strict counterclockwise order of ends: `G_{ρ+}(x)` has label `ρ ∈ [ρ_ℓ, ρ_r]_J`,
  so `G_{ρ_r} ⪯ G_{ρ+} ⪯ G_{ρ_ℓ}`, and the canonical cut-order chain gives
  `G_{ρ_ℓ} ≺ G_{-ρ_r} ≺ G_{-ρ_ℓ}`; `G_{ρ_r} ≻ Γ⋆` makes the order strict at `Γ⋆`;
* `Γ⋆ ≺ G_q(x) ≺ G_{ρ+}(x)` for `q ∈ Q ∩ J` with `r(q) > r(ρ)`: the label characterization of closed cut intervals with the bin `[ρ_ℓ, q]_J ∋ ρ` gives
  `G_q ⪯ G_{ρ+}`, the two rays have different slopes `q ≠ ρ`, so they do not coalesce.

`Route.F466` combines them at `x = x₂` by the four-point lemma `PartB.B10.inner`, and moves `G_q(x₂)` to `G_q(z)` along the
coalescence of the canonical family. `Route.F467` combines the fact at `x = z` with the disjointness of `g₁` and `g₂` (the order `g₂ ≺ G_{ρ+}(z)`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace NonCoalescenceAux

/-- In the cut order, an end strictly above something is not the minimum. -/
theorem not_coalesce_of_endsLT {E g h : Ray} (H : PartD.EndsLT E g h) : ¬ Coalesce h E := by
  rcases H with ⟨-, h2⟩ | H
  · exact h2
  · exact fun hc => PartB.B10.not_coalesce_outer H (PartA.coalesce_symmetric hc)

/-- In the cut order, an end weakly above a non-minimal end is not the minimum. -/
theorem not_coalesce_of_endsLE {E g h : Ray} (H : PartD.EndsLE E g h) (hg : ¬ Coalesce g E) :
    ¬ Coalesce h E := by
  rcases H with H | H | H
  · exact fun hc => hg (PartA.coalesce_trans H hc)
  · exact absurd H hg
  · exact fun hc => PartB.B10.not_coalesce_outer H (PartA.coalesce_symmetric hc)

/-- A strictly smaller end of the cut order that is not the minimum is in strict counterclockwise order. -/
theorem endsCCW_of_endsLT {E g h : Ray} (H : PartD.EndsLT E g h) (hg : ¬ Coalesce g E) : EndsCCW E g h := by
  rcases H with ⟨h1, -⟩ | H
  · exact absurd h1 hg
  · exact H

/-- A weakly smaller end of the cut order with a different end that is not the minimum is in strict
counterclockwise order. -/
theorem endsCCW_of_endsLE {E g h : Ray} (H : PartD.EndsLE E g h) (hgh : ¬ Coalesce g h)
    (hg : ¬ Coalesce g E) : EndsCCW E g h := by
  rcases H with H | H | H
  · exact absurd H hgh
  · exact absurd H hg
  · exact H

/-- The net is closed under `q ↦ -q`. -/
theorem neg_mem_net {D Q : Set Slope} (hQ : IsSlopeNet D Q) {q : Slope} (hq : q ∈ Q) : -q ∈ Q := by
  obtain ⟨q', hq', h'⟩ := (hQ.2.2.2.2 q hq).1
  obtain ⟨q'', hq'', h''⟩ := (hQ.2.2.2.2 q' hq').1
  convert hq'' using 1
  ext x
  rw [h'' x, h' (planeRot x), PartA.planeRot_planeRot]
  simp

/-- The slope `r⋆ = ρ_ℓ ∘ Rot` of the net is in the net. -/
theorem rStar_mem_net {D Q : Set Slope} (hQ : IsSlopeNet D Q) {J : Chart} (hl : J.ρl ∈ Q) : J.rStar ∈ Q := by
  obtain ⟨q', hq', h'⟩ := (hQ.2.2.2.2 J.ρl hl).1
  convert hq' using 1
  ext x
  rw [h' x]
  rfl

/-- The canonical rays of every slope of the net coalesce, and are Busemann linear to their slope, almost surely
and simultaneously. -/
theorem ae_canon_net {P : Measure Config} {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon}
    (hC : IsCanon P C) :
    ∀ᵐ ω ∂P, ∀ q ∈ Q, (∀ x y : Vertex, Coalesce (C.G q ω x) (C.G q ω y)) ∧
      ∀ x : Vertex, BusemannLinearTo ω (C.G q ω x) q := by
  rw [ae_ball_iff hQ.2.1]
  intro q hq
  filter_upwards [(hC q (hQ.1 hq)).1.1.2.2.2, PartA.ae_busemannLinearTo_all_roots (hC q (hQ.1 hq)).1]
    with ω h1 h2
  exact ⟨h1, h2⟩

/-- **The two almost sure order facts.** For `ρ ∈ D ∩ int(J)`, every root `x` and every base `Γ⋆(y)`:
`Γ⋆ ≺ G_{ρ+}(x) ≺ G_{-ρ_ℓ}(x)` and `Γ⋆ ≺ G_q(x) ≺ G_{ρ+}(x)` for `q ∈ Q ∩ J` with `r(q) > r(ρ)`, as strict
counterclockwise triples of ends. -/
theorem ae_curve_order (hF210 : Stmt.F210) (hF211 : Stmt.F211) (hF220 : Stmt.F220) (hF230 : Stmt.F230)
    {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA2 P) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q) {C : Canon} (hC : IsCanon P C)
    {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided} (hO : IsOneSided P μ Q J C O) :
    ∀ᵐ ω ∂P, ∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ x y : Vertex,
      EndsCCW (C.G J.rStar ω y) (O.Gp ρ ω x) (C.G (-J.ρl) ω x) ∧
        ∀ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q →
          EndsCCW (C.G J.rStar ω y) (C.G q ω x) (O.Gp ρ ω x) := by
  filter_upwards [hF210 P hP hμ hQ hC hJ.isChartArc, hF211 P hP hμ hQ hC hJ.isChartArc,
    hF220 P hP hμ hQ hC hJ hO, ae_canon_net hQ hC] with ω h210 h211 h220 hnet
  intro ρ hρ x y
  have hρlQ : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hρrQ : J.ρr ∈ Q ∩ J.arc μ := ⟨hJ.2.1, hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hint := hρ.2
  have hρarc : ρ ∈ J.arc μ := Chart.int_subset_arc μ J hint
  have hne := PartA.slopeCCW_pairwise_ne hint.2
  have hC1 := hJ.2.2.2.2.2.1
  have hr1 : Chart.r J.ρl < Chart.r ρ := hF230 hC1 _ hρlQ.2 _ hρarc (Or.inl ⟨rfl, hne.2.1⟩)
  have hr2 : Chart.r ρ < Chart.r J.ρr := hF230 hC1 _ hρarc _ hρrQ.2 (Or.inr hint.2)
  have hr3 : Chart.r J.ρl < Chart.r J.ρr := hr1.trans hr2
  have hlab := (h220 ρ hρ x).1.1
  have hbase : (∀ x y : Vertex, Coalesce (C.G J.rStar ω x) (C.G J.rStar ω y)) :=
    (hnet J.rStar (NonCoalescenceAux.rStar_mem_net hQ hJ.1)).1
  have hrefl : ∀ g : Ray, Coalesce g g := fun g => ⟨0, 0, fun _ => rfl⟩
  have hshift : ∀ {a b : Ray}, EndsCCW (C.G J.rStar ω x) a b → EndsCCW (C.G J.rStar ω y) a b :=
    fun H => (PartB.GapSetAux.endsCCW_congr_coalesce_all (hbase x y) (hrefl _) (hrefl _)).1 H
  have h210r := h210 x J.ρl hρlQ J.ρr hρrQ hr3
  have h211r := (h211 x J.ρl hρlQ J.ρr hρrQ hr3 (O.Gp ρ ω x) hlab.1).2
    ⟨ρ, ⟨hρ.1, hρarc, hr1.le, hr2.le⟩, hlab.2⟩
  have hposr : ¬ Coalesce (C.G J.ρr ω x) (C.G J.rStar ω x) :=
    NonCoalescenceAux.not_coalesce_of_endsLT h210r.1
  have hposg : ¬ Coalesce (O.Gp ρ ω x) (C.G J.rStar ω x) :=
    NonCoalescenceAux.not_coalesce_of_endsLE h211r.1 hposr
  refine ⟨?_, fun q hq hrq => ?_⟩
  · have l1 : cutLT C J ω x (O.Gp ρ ω x) (C.G (-J.ρr) ω x) :=
      PartD.EndsLE.trans_endsLT h211r.2 h210r.2.2.2.2.1
    have l2 : cutLT C J ω x (O.Gp ρ ω x) (C.G (-J.ρl) ω x) :=
      PartD.EndsLE.trans_endsLT (PartD.EndsLT.endsLE l1) h210r.2.2.2.2.2.2.1
    exact hshift (NonCoalescenceAux.endsCCW_of_endsLT l2 hposg)
  · have hrq' : Chart.r J.ρl < Chart.r q := hr1.trans hrq
    have h210q := h210 x J.ρl hρlQ q hq hrq'
    have h211q := ((h211 x J.ρl hρlQ q hq hrq' (O.Gp ρ ω x) hlab.1).2
      ⟨ρ, ⟨hρ.1, hρarc, hr1.le, hrq.le⟩, hlab.2⟩).1
    have hposq : ¬ Coalesce (C.G q ω x) (C.G J.rStar ω x) :=
      NonCoalescenceAux.not_coalesce_of_endsLE h210q.2.1 hposr
    have hnc : ¬ Coalesce (C.G q ω x) (O.Gp ρ ω x) := fun hc => by
      have hqρ := PartA.slope_eq_of_busemannLinearTo_coalesce ((hnet q hq.1).2 x) hlab.2 hc
      rw [hqρ] at hrq
      exact lt_irrefl _ hrq
    exact hshift (NonCoalescenceAux.endsCCW_of_endsLE h211q hnc hposq)

end NonCoalescenceAux

/-- **The end order of the approximating geodesics** against `Υ`. -/
theorem Route.F466 (hF210 : Stmt.F210) (hF211 : Stmt.F211) (hF220 : Stmt.F220) (hF230 : Stmt.F230) :
    Stmt.F466 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [NonCoalescenceAux.ae_curve_order hF210 hF211 hF220 hF230 hP hμ hQ hC hJ hO,
    NonCoalescenceAux.ae_canon_net hQ hC] with ω h hnet
  intro ρ hρ x₁ x₂ _
  obtain ⟨T1, T2⟩ := h ρ hρ x₂ x₂
  refine ⟨fun heq => T1.distinct.2.1 heq.symm, fun z _ q hq hrq => ?_⟩
  have h4 : EndsCCW (C.G (-J.ρl) ω x₂) (C.G q ω x₂) (O.Gp ρ ω x₂) :=
    (PartB.B10.inner (T2 q hq hrq) T1).rotate.rotate
  have h5 : EndsCCW (C.G (-J.ρl) ω x₂) (C.G q ω z) (O.Gp ρ ω x₂) :=
    PartB.GapSetAux.endsCCW_congr_coalesce_all ⟨0, 0, fun _ => rfl⟩ ((hnet q hq.1).1 x₂ z)
      ⟨0, 0, fun _ => rfl⟩ |>.1 h4
  exact ⟨h5, fun hc => PartB.B10.not_coalesce_left h5 (PartA.coalesce_symmetric hc),
    PartB.B10.not_coalesce_right h5⟩

/-- **The end order of `G_{ρ+}(z)`** against `Υ`. -/
theorem Route.F467 (hF445 : Stmt.F445) (hF210 : Stmt.F210) (hF211 : Stmt.F211) (hF220 : Stmt.F220)
    (hF230 : Stmt.F230) : Stmt.F467 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF445 P hP hμ hQ hC hJ hO,
    NonCoalescenceAux.ae_curve_order hF210 hF211 hF220 hF230 hP hμ hQ hC hJ hO,
    NonCoalescenceAux.ae_canon_net hQ hC] with ω h445 h hnet
  intro ρ hρ x₁ x₂ hlt z hz
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨T1₂, -⟩ := h ρ hρ x₂ x₂
  obtain ⟨T1z, -⟩ := h ρ hρ (O.Gp ρ ω x₁ k) x₂
  have hlt' := (h445 ρ hρ x₁ x₂ hlt).2 k |>.2
  have h1 : EndsCCW (C.G J.rStar ω x₂) (O.Gp ρ ω x₂) (O.Gp ρ ω (O.Gp ρ ω x₁ k)) :=
    NonCoalescenceAux.endsCCW_of_endsLT hlt'
      (fun hc => PartB.B10.not_coalesce_left T1₂ (PartA.coalesce_symmetric hc))
  have h4 : EndsCCW (C.G (-J.ρl) ω (O.Gp ρ ω x₁ k)) (O.Gp ρ ω x₂) (O.Gp ρ ω (O.Gp ρ ω x₁ k)) :=
    (PartB.B10.inner h1 T1z).rotate.rotate
  have hnegl : -J.ρl ∈ Q := NonCoalescenceAux.neg_mem_net hQ hJ.1
  have h5 : EndsCCW (C.G (-J.ρl) ω x₂) (O.Gp ρ ω x₂) (O.Gp ρ ω (O.Gp ρ ω x₁ k)) :=
    PartB.GapSetAux.endsCCW_congr_coalesce_all ((hnet _ hnegl).1 _ _) ⟨0, 0, fun _ => rfl⟩
      ⟨0, 0, fun _ => rfl⟩ |>.1 h4
  exact ⟨h5, fun hc => PartB.B10.not_coalesce_outer h5 (PartA.coalesce_symmetric hc),
    fun hc => PartB.B10.not_coalesce_left h5.rotate (PartA.coalesce_symmetric hc)⟩

end AhlbergHoffman.A2.PartF
