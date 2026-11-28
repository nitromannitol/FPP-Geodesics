/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments

/-!
# Two bigeodesics cannot coalesce at both ends

Uniqueness identifies the finite segments between
common vertices on the two tails, forcing the second root onto the first line.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Two common tails force the root of one bigeodesic onto the other. -/
theorem root_mem_range_of_coalesce_both
    {ω : Config} (hω : IsMetricConfig ω) {q r : ℤ → Vertex}
    (hq : IsBigeodesic ω q) (hr : IsBigeodesic ω r)
    (hp : Coalesce (fun n : ℕ => q n) (fun n : ℕ => r n))
    (hn : Coalesce (fun n : ℕ => q (-(n : ℤ))) (fun n : ℕ => r (-(n : ℤ)))) :
    r 0 ∈ range q := by
  obtain ⟨i, j, hij⟩ := hp
  obtain ⟨a, b, hab⟩ := hn
  have hpos : q (i : ℤ) = r (j : ℤ) := by simpa only [add_zero] using hij 0
  have hneg : q (-(a : ℤ)) = r (-(b : ℤ)) := by simpa only [add_zero] using hab 0
  let p := PartC.RowVelocity.segment hq (-(a : ℤ)) (i : ℤ) (by omega)
  let t := PartC.RowVelocity.segment hr (-(b : ℤ)) (j : ℤ) (by omega)
  have he : p.copy hneg hpos = t :=
    (hω.2.2 _ _).unique
      (PartC.RowVelocity.geodesic_copy _ _
        (PartC.RowVelocity.segment_isGeodesic hq _ _ (by omega)))
      (PartC.RowVelocity.segment_isGeodesic hr _ _ (by omega))
  have hlen := congrArg SimpleGraph.Walk.length he
  simp only [SimpleGraph.Walk.length_copy, p, t, PartC.RowVelocity.segment_length] at hlen
  have hbound : (b : ℤ) ≤ (i : ℤ) - -(a : ℤ) := by omega
  have hv := congrArg (fun w => w.getVert b) he
  simp only [SimpleGraph.Walk.getVert_copy] at hv
  rw [PartC.RowVelocity.segment_getVert hq _ _ (by omega) hbound,
    PartC.RowVelocity.segment_getVert hr _ _ (by omega) (by omega)] at hv
  rw [neg_add_cancel] at hv
  exact ⟨-(a : ℤ) + b, hv⟩

end NoExtremalAux

/-- The exclusion of other roots rules out coalescence at both ends. -/
theorem Route.F521 (hF519 : Stmt.F519) (hF520 : Stmt.F520) : Stmt.F521 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
  filter_upwards [ae_isMetricConfig P hP,
    hF519 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀,
    hF520 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀]
    with ω hω hq hd ρ hz m n hmn hh
  exact hd ρ hz m n hmn (NoExtremalAux.root_mem_range_of_coalesce_both hω
    (hq ρ hz m).1.2.2.1 (hq ρ hz n).1.2.2.1 hh.1 hh.2)

end AhlbergHoffman.A2.PartF
