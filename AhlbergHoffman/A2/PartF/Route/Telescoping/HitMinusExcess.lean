/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainHit
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic

/-!
# The crossing excess is nonnegative and given by the identity

Off `B_I(x)` the crossing excess is `0`. On `B_I(x)` its value is `crossingSum` at the first return `y = y_I(x)`
(unique, since `Λ` lies on the horizontal axis); the realized slope in `I` gives a `q ∈ Qbi_{x,I}(ω)`, the two hitting statements
give the meeting vertices `w^±`, and the pathwise identity gives `v = Δ + d + d ≥ 0` at every admissible
`(q, w^±)`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- The first return is unique: both candidates lie on the horizontal axis and have the same first coordinate. -/
theorem isFirstReturn_unique {H₀ : ℝ} {B : Vertex → Set Config} {x : Vertex} {ω : Config} {y y' : Vertex}
    (hy : IsFirstReturn H₀ B x ω y) (hy' : IsFirstReturn H₀ B x ω y') : y = y' := by
  have h1 : y.1 ≤ y'.1 := hy.2.2.2 y' hy'.1 hy'.2.1 hy'.2.2.1
  have h2 : y'.1 ≤ y.1 := hy'.2.2.2 y hy.1 hy.2.1 hy.2.2.1
  exact Prod.ext (le_antisymm h1 h2)
    ((snd_eq_zero_of_mem_horizLattice hy.1).trans (snd_eq_zero_of_mem_horizLattice hy'.1).symm)

/-- A realized forward slope in `I` gives a bigeodesic of `Qbi_{x,I}(ω)`. -/
theorem exists_mem_Qbi₀ {ω : Config} {x : Vertex} {I : Set Slope} (h : (bigeoSlopes ω x ∩ I).Nonempty) :
    (Qbi₀ ω x I).Nonempty := by
  obtain ⟨ρ, ⟨q, hqi, hqb, hq0, hlin⟩, hρI⟩ := h
  exact ⟨q, hq0, hqi, hqb, ⟨ρ, hρI, hlin⟩, rfl⟩

end TelescopingAux

open TelescopingAux

/-- **The crossing excess is nonnegative and given by the identity.** -/
theorem Route.F314 (hF311 : Stmt.F311) (hF312 : Stmt.F312) (hF313 : Stmt.F313) : Stmt.F314 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  have hα : α ∈ slopeSet P := hQ.1 hαβ.1
  have hβ : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  filter_upwards [hF311 P hP hμ hQ hC hJ hαβ hH₀ hB, hF312 P hP hμ hQ hC hJ hαβ hH₀ hB,
    hF313 P hP hC hα hβ] with ω h311 h312 h313
  intro x hx v hv
  by_cases hωB : ω ∈ B x
  · obtain ⟨y₀, hy₀, hv₀⟩ := hv.1 hωB
    obtain ⟨q₀, hq₀⟩ := exists_mem_Qbi₀ ((hB x hx).2.1 hωB).2
    obtain ⟨wp₀, hwp₀G, hwp₀q, -⟩ := h311 x hx hωB y₀ hy₀ q₀ hq₀
    obtain ⟨wm₀, hwm₀G, hwm₀q, -⟩ := h312 x hx hωB y₀ hy₀ q₀ hq₀
    obtain ⟨hid₀, hΔ, hdp, hdm⟩ := h313 x y₀ q₀ hq₀.1 hq₀.2.2.1 wp₀ wm₀ hwp₀G hwp₀q hwm₀G hwm₀q
    refine ⟨?_, fun _ y hy q hq wp wm hwp hwpq hwm hwmq => ?_⟩
    · rw [hv₀, hid₀]
      linarith
    · obtain rfl := isFirstReturn_unique hy hy₀
      rw [hv₀]
      exact (h313 x y q hq.1 hq.2.2.1 wp wm hwp hwpq hwm hwmq).1
  · rw [hv.2 hωB]
    exact ⟨le_rfl, fun h => absurd h hωB⟩

end AhlbergHoffman.A2.PartF
