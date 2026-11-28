/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Qbi.BinIntersection

/-!
# Slopes characterized by nonempty rational bins

Intersect the directed family of compact bin
sections, then apply the separation of slopes to the unique slope of a path in the intersection.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace QbiAux

theorem chart_int_coord_bounds (hF231 : Stmt.F231) {μ : PlaneNorm} {Q : Set Slope}
    {J : Chart} (hJ : IsChartArc μ Q J) {ρ : Slope} (hρ : ρ ∈ J.int μ) :
    Chart.r J.ρl < Chart.r ρ ∧ Chart.r ρ < Chart.r J.ρr := by
  obtain ⟨e, he⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2
  have hρJ := J.int_subset_arc μ hρ
  have hinj {a b : Slope} (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ)
      (hh : Chart.r a = Chart.r b) : a = b := by
    have hab : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Subtype.ext (by rw [he, he, hh])
    exact congrArg Subtype.val (e.injective hab)
  have bounds : Chart.r ρ ∈ Icc (Chart.r J.ρl) (Chart.r J.ρr) := by
    simpa only [he] using (e ⟨ρ, hρJ⟩).property
  have hlJ : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hrJ : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  exact ⟨lt_of_le_of_ne bounds.1 (fun hh => (PartA.slopeCCW_pairwise_ne hρ.2).2.1
    (hinj hlJ hρJ hh).symm),
    lt_of_le_of_ne bounds.2 (fun hh => (PartA.slopeCCW_pairwise_ne hρ.2).1
      (hinj hρJ hrJ hh).symm)⟩

end QbiAux

theorem Route.F305 (hF301 : Stmt.F301) (hF304 : Stmt.F304) (hF138 : Stmt.F138)
    (hF231 : Stmt.F231) : Stmt.F305 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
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
  filter_upwards [hcompact, hF138 P hP hμ hQ] with ω hc hs x ρ hρ
  constructor
  · rintro ⟨q, hi, hbi, h0, hl⟩ α hα β hβ h₁ h₂
    exact ⟨q, h0, hi, hbi, ⟨ρ, ⟨J.int_subset_arc μ hρ, h₁, h₂⟩, hl⟩, rfl⟩
  · intro hn
    let B := {ab : Slope × Slope // ab.1 ∈ Q ∩ J.arc μ ∧ ab.2 ∈ Q ∩ J.arc μ ∧
      Chart.r ab.1 < Chart.r ρ ∧ Chart.r ρ < Chart.r ab.2}
    have hlJ : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
    have hrJ : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
    have hbounds := QbiAux.chart_int_coord_bounds hF231 hJ hρ
    let b₀ : B := ⟨(J.ρl, J.ρr), ⟨hJ.1, hlJ⟩, ⟨hJ.2.1, hrJ⟩, hbounds⟩
    have : Nonempty B := ⟨b₀⟩
    let T (b : B) := Qbi₀ ω x (J.openBin μ b.1.1 b.1.2)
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
      · exact Qbi_mono (fun σ hσ => ⟨hσ.1, hla.trans_lt hσ.2.1, hσ.2.2.trans_le hra⟩)
      · exact Qbi_mono (fun σ hσ => ⟨hσ.1, hlb.trans_lt hσ.2.1, hσ.2.2.trans_le hrb⟩)
    have hcomp (b : B) : IsCompact (T b) :=
      hc _ b.2.1.1 _ b.2.2.1.1
        ⟨b.2.1.1, b.2.1.2, b.2.2.1.1, b.2.2.1.2, b.2.2.2.1.trans b.2.2.2.2⟩ x
    obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
      (fun b => hn _ b.2.1 _ b.2.2.1 b.2.2.2.1 b.2.2.2.2) hcomp (fun b => (hcomp b).isClosed)
    have hq₀ := mem_iInter.mp hq b₀
    obtain ⟨σ, hσ, hl⟩ := hq₀.2.2.2.1
    have hσD := (hs q hq₀.2.1 hq₀.2.2.1 σ hl).1.1
    have hall : ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
        Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b := by
      intro a ha b hb h₁ h₂
      have hqb := mem_iInter.mp hq (⟨(a, b), ha, hb, h₁, h₂⟩ : B)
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
    exact ⟨q, hq₀.2.1, hq₀.2.2.1, hq₀.1, hσρ ▸ hl⟩

end AhlbergHoffman.A2.PartF
