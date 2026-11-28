/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParam.EndpointValues
public import AhlbergHoffman.A2.Core.Metric

/-!
# Countability of the variation family

The cylinder extrema are indexed by a vertex, a finite path, and a choice of
minimum or maximum. Uniqueness follows from uniqueness of coalescing rooted rays.
This is the countability assertion of the lattice covariance of the variation family.
-/

@[expose] public section
open MeasureTheory Set
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamAux

theorem subsingleton_cutMin {C : Canon} {J : Chart} {ω : Config} {v : Vertex} {S : Set Ray}
    (hmet : IsMetricConfig ω) (hS : S ⊆ rays ω v) :
    {g | IsCutMin C J ω v S g}.Subsingleton := by
  intro g hg h hh
  exact eq_of_coalesce_of_mem_rays hmet (hS hg.1) (hS hh.1)
    (PartD.coalesce_of_endsLE_of_endsLE (hg.2 h hh.1) (hh.2 g hg.1))

theorem subsingleton_cutMax {C : Canon} {J : Chart} {ω : Config} {v : Vertex} {S : Set Ray}
    (hmet : IsMetricConfig ω) (hS : S ⊆ rays ω v) :
    {g | IsCutMax C J ω v S g}.Subsingleton := by
  intro g hg h hh
  exact eq_of_coalesce_of_mem_rays hmet (hS hg.1) (hS hh.1)
    (PartD.coalesce_of_endsLE_of_endsLE (hh.2 g hg.1) (hg.2 h hh.1))

theorem countable_varFamily {C : Canon} {J : Chart} {O : OneSided} {ω : Config}
    (hmet : IsMetricConfig ω) (ρ : Slope) : (varFamily C J O ω ρ).Countable := by
  have hmin : ∀ v : Vertex, ∀ p : List Vertex,
      {g | IsCutMin C J ω v (PartD.cyl ω v p ∩ endInterval C J O ω v ρ) g}.Countable := by
    intro v p
    exact (subsingleton_cutMin hmet (fun _ hg => hg.1.1)).countable
  have hmax : ∀ v : Vertex, ∀ p : List Vertex,
      {g | IsCutMax C J ω v (PartD.cyl ω v p ∩ endInterval C J O ω v ρ) g}.Countable := by
    intro v p
    exact (subsingleton_cutMax hmet (fun _ hg => hg.1.1)).countable
  have hc := ((countable_range (O.Gp ρ ω)).union (countable_range (O.Gm ρ ω))).union
    (countable_iUnion fun v => countable_iUnion fun p => (hmin v p).union (hmax v p))
  apply hc.mono
  intro g hg
  rcases hg.2 with ⟨y, h | h⟩ | ⟨y, p, _, _, _, h⟩
  · exact Or.inl (Or.inl ⟨y, h.symm⟩)
  · exact Or.inl (Or.inr ⟨y, h.symm⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨p, h⟩⟩)

end VarParamAux
end AhlbergHoffman.A2.PartF
