/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Multiplicity.FiniteSlopesAnnuli

/-!
# Finite vertex slope multiplicity

Use good annuli to prove vertex
finiteness from heavy-edge finiteness, then assemble the expectation estimate and the
simultaneous almost-sure finiteness statement. The statements are conditional
on precisely the inputs displayed in their signatures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-- Conditional on the finiteness of the slope set of every heavy edge, all vertex slope sets are simultaneously finite and
 their union is countable. -/
theorem Route.F341 (hF340 : Stmt.F340) : Stmt.F341 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  obtain ⟨t₀, δ₀, γ, hc⟩ := (hasDownwardFiniteEnergy_iff P).mp hP.downwardFiniteEnergy
  have hann := MultiplicityAux.ae_exists_mem_after
    (PartB.Transfer.measurableSet_heavyEvent t₀ γ) hc.2.2.2.2
  filter_upwards [ae_isMetricConfig P hP, hF340 P hP hμ hQ hC hJ hc, hann]
    with ω hω hfin hann
  have hxfin : ∀ x : Vertex, (bigeoSlopes ω x ∩ J.int μ).Finite := by
    intro x
    obtain ⟨n, hn, hgood⟩ := hann ((max |x.1| |x.2|).toNat + 1)
    apply MultiplicityAux.finite_slopes_in_annulus hω hc.2.2.1 hfin
      (by omega) hgood
    omega
  refine ⟨hxfin, ?_⟩
  have heq : bigeoSlopesAll ω ∩ J.int μ = ⋃ x : Vertex, bigeoSlopes ω x ∩ J.int μ := by
    simp only [bigeoSlopesAll, iUnion_inter]
  rw [heq]
  exact countable_iUnion fun x => (hxfin x).countable

theorem Route.F342 (hF339 : Stmt.F339) (hF341 : Stmt.F341) : Stmt.F342 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc
  refine ⟨?_, hF341 P hP hμ hQ hC hJ⟩
  intro H₀ hH₀ e₀ he₀
  have h := hF339 P hP hμ hQ hC hJ hc hH₀ he₀
  exact ⟨h, h.trans_lt ENNReal.ofReal_lt_top⟩

end AhlbergHoffman.A2.PartF
