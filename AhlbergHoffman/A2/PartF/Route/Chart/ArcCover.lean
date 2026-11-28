/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Route.SmoothReduction.CountableReduction

/-!
# The countable arc cover and the existence of the chart

The arcs with endpoints in the countable net `Q` are countably many; almost surely a bigeodesic
exists, its forward ray has a slope (the existence of slopes for all rays), which lies in `Sbi(0; ω)`, hence in
`D_sm` and in the interior of a narrow arc. So the full event is covered, up to a null set,
by the countable union of the events `{Sbi(ω) ∩ int J ≠ ∅}`, and one has positive outer measure.

Existence of the chart: the arc above, turned to satisfy (C1) with the same positive probability, has full
probability by the zero-one law; the clauses of `IsChart` are the outputs.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ChartAux

/-- The arcs with both endpoints in a countable set are countably many. -/
theorem countable_chart_endpoints_mem {Q : Set Slope} (hQ : Q.Countable) :
    {J : Chart | J.ρl ∈ Q ∧ J.ρr ∈ Q}.Countable := by
  refine ((hQ.prod hQ).image fun p : Slope × Slope => (⟨p.1, p.2⟩ : Chart)).mono ?_
  intro J hJ
  exact ⟨(J.ρl, J.ρr), ⟨hJ.1, hJ.2⟩, rfl⟩

end ChartAux

theorem Route.F205 (hF203 : Stmt.F203) (hF204 : Stmt.F204) : Stmt.F205 := by
  intro P _ hP μ hμ Q hQ hE
  let Good : Chart → Prop := fun J => J.ρl ∈ Q ∧ J.ρr ∈ Q ∧ J.ρl ≠ J.ρr ∧ IsSupporting μ J.ρl ∧
    IsSupporting μ J.ρr ∧ (∃ c : Plane, ‖c‖ = 1 ∧ ∃ w : ℝ, w < Real.pi / 9 ∧
      ∀ ρ ∈ J.arc μ, ∀ d ∈ contactArc μ ρ, InnerProductGeometry.angle d c < w / 2)
  let A : Chart → Set Config := fun J =>
    {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ}
  have hcount : {J : Chart | Good J}.Countable := by
    refine (ChartAux.countable_chart_endpoints_mem hQ.2.1).mono ?_
    intro J hJ
    exact ⟨hJ.1, hJ.2.1⟩
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ J ∈ {J : Chart | Good J}, A J := by
    filter_upwards [hE, hF203 P hP hμ hQ, SmoothReductionAux.ae_exists_ray_slope P hP]
      with ω hω hsm hlin
    obtain ⟨g, hgi, hg⟩ := hω
    obtain ⟨ρ, -, hρ⟩ := hlin (g 0) (fun n : ℕ => g n) ⟨rfl, by simpa using hg 0⟩
    have hρS : ρ ∈ bigeoSlopes ω (g 0) := ⟨g, hgi, hg, rfl, hρ⟩
    obtain ⟨J, hl, hr, hne, hsl, hsr, hρJ, hnarrow⟩ := hF204 P hP hμ hQ (hsm (g 0) hρS)
    exact mem_iUnion₂.2 ⟨J, ⟨hl, hr, hne, hsl, hsr, hnarrow⟩, g 0, ρ, hρS, hρJ⟩
  obtain ⟨J, hJ, hpos⟩ : ∃ J, Good J ∧ 0 < P (A J) := by
    by_contra hcon
    have hnull : ∀ J ∈ {J : Chart | Good J}, P (A J) = 0 := fun J hJ => by
      by_contra h
      exact hcon ⟨J, hJ, pos_iff_ne_zero.2 h⟩
    have hU : P (⋃ J ∈ {J : Chart | Good J}, A J) = 0 :=
      (measure_biUnion_null_iff hcount).2 hnull
    have hall : P (⋃ J ∈ {J : Chart | Good J}, A J)ᶜ = 0 := ae_iff.1 hcover
    have hu : P univ = 0 := by
      rw [← union_compl_self (⋃ J ∈ {J : Chart | Good J}, A J)]
      exact measure_union_null hU hall
    exact absurd hu (by simp)
  exact ⟨J, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1, hJ.2.2.2.2.2, hpos⟩

theorem Route.F209 (hF205 : Stmt.F205) (hF206 : Stmt.F206) (hF207 : Stmt.F207) : Stmt.F209 := by
  intro P _ hP μ hμ Q hQ hE
  obtain ⟨J, hl, hr, hne, hsl, hsr, hnarrow, hpos⟩ := hF205 P hP hμ hQ hE
  obtain ⟨J', hJ', heq⟩ := hF207 P hP hμ hQ hl hr hne hsl hsr hnarrow
  exact ⟨J', hJ'.1, hJ'.2.1, hJ'.2.2.1, hJ'.2.2.2.1, hJ'.2.2.2.2.1, hJ'.2.2.2.2.2,
    hF206 P hP hμ hQ hJ' (heq ▸ hpos)⟩

end AhlbergHoffman.A2.PartF
