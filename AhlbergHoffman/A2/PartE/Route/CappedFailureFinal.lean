/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.CappedFailureNull
public import AhlbergHoffman.A2.PartE.Route.CappedClassBorel
public import AhlbergHoffman.A2.PartE.Route.CappedOutput

/-!
# The capped failure event is null

`Route.CappedFailureNull` proves this from the Borel lexicographically least member of the capped class
(`exists_borel_lexLeast_cappedClass_route`), the Borel failure event (`measurableSet_cappedFailure_route`) and the
measurable output paths (`exists_cappedOutput_paths_route`). With these inputs it holds as stated:

* `measure_cappedFailure_eq_zero_route`: `P(A) = 0` for the capped failure event `A`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- The capped failure event
is null for every root, prefix path, list of caps, list of connectors and source. -/
theorem measure_cappedFailure_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector) (x : Vertex) :
    P {ω : Config | CappedFailure ω v Q caps C x} = 0 :=
  measure_cappedFailure_eq_zero_route_of_paths P hP v Q caps C x exists_borel_lexLeast_cappedClass_route
    measurableSet_cappedFailure_route exists_cappedOutput_paths_route

end AhlbergHoffman.A2.PartE
