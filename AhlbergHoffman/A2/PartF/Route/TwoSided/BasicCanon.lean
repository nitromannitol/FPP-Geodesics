/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Route.TwoSided.Basic
public import AhlbergHoffman.A2.PartF.Route.TwoSided.BasicSlopes

/-!
# The cocycles of the reflected canonical data

Proof of `ae_isBusemann_reflected`. For `r ∈ D` the slope `Hs r`
lies in `D` (`TwoSidedAux.Hs_mem_slopeSet`, the closure of `D` under the quarter turn and the
reflection), so `hC` gives almost surely `IsBusemann ω' (C.G (Hs r) ω' x') (C.B (Hs r) ω')` for all
`x'`. The map `Hc` preserves `P` (stationarity) and is an involution, and the Busemann clause of the exactness of the reflection
at `Hc ω` carries the statement at `Hc ω` to the one at `ω` for the reflected rays and cocycle.
The proof does not need the reflection of slopes, arcs and bins: the closure of `D` is proved directly, since that statement asks for a net
and a chart that this one does not have.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

open TwoSidedAux in
/-- **The reflected Busemann cocycles.** -/
theorem Route.F462 (hF458 : Stmt.F458) : Stmt.F462 := by
  intro P _ hP C hC Hv hHv Hr hHr Hc hHc Hs hHs C' hC'G hC'B r hr
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  obtain ⟨-, hB⟩ := hC (Hs r) (Hs_mem_slopeSet hHs' P hP hr)
  have hmp : MeasurePreserving Hc P P := by
    have h : Hc = fun ω => AhlbergHoffman.A2.reflectConfig
        (AhlbergHoffman.A2.rotateConfig (AhlbergHoffman.A2.rotateConfig ω)) := funext hHc
    rw [h]
    exact hP.symmetric.2.comp (hP.symmetric.1.comp hP.symmetric.1)
  have hcc : ∀ ω, Hc (Hc ω) = ω := fun ω => by
    rw [hHc, hHc, reflectConfig_rotateConfig_rotateConfig, reflectConfig_rotateConfig_rotateConfig,
      configMap_gridHRefl_gridHRefl]
  filter_upwards [hmp.quasiMeasurePreserving.ae hB] with ω hω x
  have h4 := (hF458 Hv hHv Hr hHr Hc hHc Hs hHs (Hc ω)).2.2.2.1
    (C.G (Hs r) (Hc ω) (Hv x)) (C.B (Hs r) (Hc ω))
  rw [hcc] at h4
  have hB' : C'.B r ω = fun x y => C.B (Hs r) (Hc ω) (Hv x) (Hv y) :=
    funext fun x => funext fun y => hC'B r ω x y
  rw [hC'G, hB']
  exact h4.2 (hω (Hv x))

end AhlbergHoffman.A2.PartF
