/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.P1.Coding.Records
public import AhlbergHoffman.Strict.R415.P1.Geometry.RoadMeeting
public import AhlbergHoffman.Strict.R415.P2.Gauge.Interpolation
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.EntryLookup
public import AhlbergHoffman.Strict.R415.P1.Geometry.AnchorSelection

/-! # Actual signed occurrence costs computed from a finite record

Full weights in the initial
cropped entry cancel between the two prefix sums. The retained interval
between eligible vertex occurrences is charged with its multiplicities.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordData

open AhlbergHoffman.Strict.R415.P1

theorem continuous_list_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) : Continuous (List.map f) := by
  apply continuous_iff_continuousAt.mpr
  apply List.tendsto_nhds
  · exact tendsto_pure_nhds _ _
  · intro xs x ih
    exact (Filter.Tendsto.comp hf.continuousAt tendsto_fst).cons (Filter.Tendsto.comp ih tendsto_snd)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordData
