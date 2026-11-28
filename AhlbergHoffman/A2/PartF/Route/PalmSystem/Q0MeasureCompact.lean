/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Qbi.BinIntersectionSlopes
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Qbi.BinIntersectionProjection

/-!
# Edge-constrained compact bin intersections

The compact intersection proof for the Borel Palm space retains a fixed incident edge.
All conclusions are conditional on the explicit statement inputs.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem usesEdge_iff_adjacent_root {q : ℤ → Vertex} {x : Vertex} {e : Edge}
    (hi : Function.Injective q) (h0 : q 0 = x) (he : x ∈ (e : Sym2 Vertex)) :
    UsesEdge q e ↔ s(x, q 1) = (e : Sym2 Vertex) ∨ s(q (-1), x) = (e : Sym2 Vertex) := by
  constructor
  · rintro ⟨n, hn⟩
    have hx : x = q n ∨ x = q (n + 1) := Sym2.mem_iff.mp (hn ▸ he)
    rcases hx with hx | hx
    · have hn0 : n = 0 := hi (hx.symm.trans h0.symm)
      subst n
      exact Or.inl (by simpa only [h0, zero_add] using hn)
    · have hn0 : n + 1 = 0 := hi (hx.symm.trans h0.symm)
      have hn1 : n = -1 := by omega
      subst n
      exact Or.inr (by simpa only [neg_add_cancel, h0] using hn)
  · rintro (h | h)
    · exact ⟨0, by simpa only [h0, zero_add] using h⟩
    · exact ⟨-1, by simpa only [neg_add_cancel, h0] using h⟩

theorem ae_heavy_bin_characterization (hF301 : Stmt.F301) (hF304 : Stmt.F304)
    (hF138 : Stmt.F138) (hF231 : Stmt.F231)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChartArc μ Q J) :
    ∀ᵐ ω ∂P, ∀ (x : Vertex) (ρ : Slope), ρ ∈ J.int μ → ∀ e : Edge,
      x ∈ (e : Sym2 Vertex) →
      ((∃ q ∈ Qbi₀ ω x (J.int μ), BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧ UsesEdge q e) ↔
        ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
          Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
            ∃ q ∈ Qbi₀ ω x (J.openBin μ a b), UsesEdge q e) := by
  have hcompact : ∀ᵐ ω ∂P, ∀ α ∈ Q, ∀ β ∈ Q,
      IsRationalBin μ Q J α β → ∀ x : Vertex, IsCompact (Qbi₀ ω x (J.openBin μ α β)) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro α hα
    apply (ae_ball_iff hQ.2.1).mpr
    intro β hβ
    apply ae_all_iff.mpr
    intro hab
    filter_upwards [hF301 P hP hμ hQ hC hJ hab] with ω hh x
    exact hh x [] ⟨by simp, by simp⟩
  filter_upwards [hcompact, hF138 P hP hμ hQ] with ω hc hs x ρ hρ e he
  let W : Set (ℤ → Vertex) := {q | s(x, q 1) = (e : Sym2 Vertex) ∨
    s(q (-1), x) = (e : Sym2 Vertex)}
  have hW : IsClosed W := by
    exact ((isClosed_discrete {y : Vertex | s(x, y) = (e : Sym2 Vertex)}).preimage
      (continuous_apply (1 : ℤ) : Continuous (fun q : ℤ → Vertex => q 1))).union
      ((isClosed_discrete {y : Vertex | s(y, x) = (e : Sym2 Vertex)}).preimage
        (continuous_apply (-1 : ℤ) : Continuous (fun q : ℤ → Vertex => q (-1))))
  constructor
  · rintro ⟨q, hq, hl, hu⟩ a ha b hb h₁ h₂
    exact ⟨q, ⟨hq.1, hq.2.1, hq.2.2.1,
      ⟨ρ, ⟨J.int_subset_arc μ hρ, h₁, h₂⟩, hl⟩, rfl⟩, hu⟩
  · intro hn
    let B := {ab : Slope × Slope // ab.1 ∈ Q ∩ J.arc μ ∧ ab.2 ∈ Q ∩ J.arc μ ∧
      Chart.r ab.1 < Chart.r ρ ∧ Chart.r ρ < Chart.r ab.2}
    have hlJ : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
    have hrJ : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
    have hbounds := QbiAux.chart_int_coord_bounds hF231 hJ hρ
    let b₀ : B := ⟨(J.ρl, J.ρr), ⟨hJ.1, hlJ⟩, ⟨hJ.2.1, hrJ⟩, hbounds⟩
    have : Nonempty B := ⟨b₀⟩
    let T (b : B) := Qbi₀ ω x (J.openBin μ b.1.1 b.1.2) ∩ W
    have hdir : Directed (· ⊇ ·) T := by
      intro a b
      let l := if Chart.r a.1.1 ≤ Chart.r b.1.1 then b.1.1 else a.1.1
      let r := if Chart.r a.1.2 ≤ Chart.r b.1.2 then a.1.2 else b.1.2
      have hl : l ∈ Q ∩ J.arc μ ∧ Chart.r l < Chart.r ρ := by
        dsimp [l]
        split
        · exact ⟨b.2.1, b.2.2.2.1⟩
        · exact ⟨a.2.1, a.2.2.2.1⟩
      have hr : r ∈ Q ∩ J.arc μ ∧ Chart.r ρ < Chart.r r := by
        dsimp [r]
        split
        · exact ⟨a.2.2.1, a.2.2.2.2⟩
        · exact ⟨b.2.2.1, b.2.2.2.2⟩
      have hla : Chart.r a.1.1 ≤ Chart.r l := by
        dsimp [l]
        split
        · assumption
        · exact le_rfl
      have hlb : Chart.r b.1.1 ≤ Chart.r l := by
        dsimp [l]
        split
        · exact le_rfl
        · exact le_of_not_ge (by assumption)
      have hra : Chart.r r ≤ Chart.r a.1.2 := by
        dsimp [r]
        split
        · exact le_rfl
        · exact le_of_not_ge (by assumption)
      have hrb : Chart.r r ≤ Chart.r b.1.2 := by
        dsimp [r]
        split
        · assumption
        · exact le_rfl
      refine ⟨⟨(l, r), hl.1, hr.1, hl.2, hr.2⟩, ?_, ?_⟩
      · intro q hq
        refine ⟨?_, hq.2⟩
        exact Qbi_mono (I' := J.openBin μ a.1.1 a.1.2) (fun σ (hσ : σ ∈ J.openBin μ l r) => ⟨hσ.1, hla.trans_lt hσ.2.1, hσ.2.2.trans_le hra⟩) hq.1
      · intro q hq
        refine ⟨?_, hq.2⟩
        exact Qbi_mono (I' := J.openBin μ b.1.1 b.1.2) (fun σ (hσ : σ ∈ J.openBin μ l r) => ⟨hσ.1, hlb.trans_lt hσ.2.1, hσ.2.2.trans_le hrb⟩) hq.1
    have hcomp (b : B) : IsCompact (T b) :=
      (hc _ b.2.1.1 _ b.2.2.1.1
        ⟨b.2.1.1, b.2.1.2, b.2.2.1.1, b.2.2.1.2, b.2.2.2.1.trans b.2.2.2.2⟩ x).inter_right hW
    obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
      (fun b => by
        obtain ⟨q, hq, hu⟩ := hn _ b.2.1 _ b.2.2.1 b.2.2.2.1 b.2.2.2.2
        exact ⟨q, hq, (usesEdge_iff_adjacent_root hq.2.1 hq.1 he).mp hu⟩) hcomp (fun b => (hcomp b).isClosed)
    have hq₀ := (mem_iInter.mp hq b₀).1
    obtain ⟨σ, hσ, hl⟩ := hq₀.2.2.2.1
    have hσD := (hs q hq₀.2.1 hq₀.2.2.1 σ hl).1.1
    have hall : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
        Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b := by
      intro a ha b hb h₁ h₂
      have hqb := (mem_iInter.mp hq (⟨(a, b), ha, hb, h₁, h₂⟩ : B)).1
      obtain ⟨σ', hσ', hl'⟩ := hqb.2.2.2.1
      have he := PartA.busemannLinearTo_unique hl' hl
      exact he ▸ hσ'
    have hσρ : σ = ρ := by
      by_cases hρD : ρ ∈ slopeSet P
      · have hh := (hF304 P hP hμ hQ hJ hρ).1 hρD
        have hm : σ ∈ {τ | τ ∈ slopeSet P ∧ ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
            Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → τ ∈ J.openBin μ a b} := ⟨hσD, hall⟩
        rw [hh] at hm
        exact mem_singleton_iff.mp hm
      · have hh := (hF304 P hP hμ hQ hJ hρ).2 hρD
        have hm : σ ∈ {τ | τ ∈ slopeSet P ∧ ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
            Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → τ ∈ J.openBin μ a b} := ⟨hσD, hall⟩
        rw [hh] at hm
        exact False.elim (notMem_empty σ hm)
    exact ⟨q, ⟨hq₀.1, hq₀.2.1, hq₀.2.2.1, ⟨ρ, hρ, hσρ ▸ hl⟩, rfl⟩,
      hσρ ▸ hl, (usesEdge_iff_adjacent_root hq₀.2.1 hq₀.1 he).mpr (mem_iInter.mp hq b₀).2⟩

end PalmSystemAux
end AhlbergHoffman.A2.PartF
