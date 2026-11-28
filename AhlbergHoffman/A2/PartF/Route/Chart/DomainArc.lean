/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Chart.DomainNet
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# A narrow arc around each smooth slope

Upper semicontinuity at the
singleton contact set and the two-sided net approximation produce the arc.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartA

theorem Route.F204 (hF135 : Stmt.F135) : Stmt.F204 := by
  intro P _ hP μ hμ Q hQ ρ hρ
  have hDs : slopeSet P ⊆ {r | IsSupporting μ r} := by
    rintro r ⟨G, hG⟩
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hρD : ρ ∈ slopeSet P := hρ.1
  have hρQ : ρ ∉ Q := fun h => hρ.2 (Or.inr h)
  have hρs := hDs hρD
  obtain ⟨u, hu, -, -⟩ := hF135 P hP hμ hρ
  have hucontact : u ∈ contactArc μ ρ := hu.symm ▸ mem_singleton u
  obtain ⟨δ, hδ, hcontact⟩ := ChartAux.exists_contact_angle_neighborhood hu hucontact.1
    (show 0 < Real.pi / 20 by positivity)
  obtain ⟨q, -, hqQ⟩ := mem_closure_iff.mp (hQ.2.2.1 hρD) univ isOpen_univ (mem_univ ρ)
  obtain ⟨η, hη, hηall⟩ := ChartAux.exists_slopeAngle_neighborhood (q := q) hρs
    Metric.isOpen_ball (Metric.mem_ball_self hδ)
  obtain ⟨⟨a, haQ, ha₁, ha₂⟩, b, hbQ, hb₁, hb₂⟩ := ChartAux.exists_net_both_sides
    (isCompact_slopeSet P hP) hDs hQ hqQ hρD hρQ (half_pos hη)
  have has := hDs (hQ.1 haQ)
  have hbs := hDs (hQ.1 hbQ)
  have hab : slopeAngle q a < slopeAngle q b := ha₂.trans hb₁
  have hne : b ≠ a := by
    intro he
    rw [he] at hab
    exact (lt_irrefl _ hab)
  let J : Chart := ⟨b, a⟩
  refine ⟨J, hbQ, haQ, hne, hbs, has, ?_, u, hucontact.1, Real.pi / 10, ?_, ?_⟩
  · refine ⟨hρs, ?_⟩
    rw [slopeCCW_iff_cyclic_slopeAngle (q := q) has hρs hbs]
    exact Or.inl ⟨ha₂, hb₁⟩
  · linarith only [Real.pi_pos]
  · intro σ hσ d hd
    have hcoord : slopeAngle q a ≤ slopeAngle q σ ∧ slopeAngle q σ ≤ slopeAngle q b := by
      rcases hσ.2 with he | he | ho
      · exact he ▸ ⟨hab.le, le_rfl⟩
      · exact he ▸ ⟨le_rfl, hab.le⟩
      · have hc := (slopeCCW_iff_cyclic_slopeAngle (q := q) has hσ.1 hbs).mp ho
        rcases hc with hc | hc | hc
        · exact ⟨hc.1.le, hc.2.le⟩
        · linarith only [hc.2, hab]
        · linarith only [hc.1, hab]
    have hdist : |slopeAngle q σ - slopeAngle q ρ| < η := by
      rw [abs_lt]
      constructor <;> linarith only [hcoord.1, hcoord.2, ha₁, hb₂, hη]
    have hσball := hηall σ hσ.1 hdist
    have hdu := hcontact σ hσball d hd
    linarith only [hdu]

end AhlbergHoffman.A2.PartF
