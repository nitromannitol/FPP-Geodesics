/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Covariance
public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelCollectionActual

/-! # Joint coarse translations with wall-position phase indices

Spatial inputs translate by the full
lattice displacement. A wall phase is indexed by its transverse position
class, so an integer longitudinal translation keeps its phase key.
These statements concern the product action, not gauge covariance.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def phaseSiteIndex (I : Run P p S) (v : WorldKey → ℤ × ℤ) : I.Coord → I.Coord
  | .inl q => .inl q
  | .inr (.inl q) => .inr (.inl q)
  | .inr (.inr (w,x)) => .inr (.inr (w,x+v w))

def phaseSiteCast (I : Run P p S) (v : WorldKey → ℤ × ℤ) (i : I.Coord) :
    Sample I.U (phaseSiteIndex I v i) ≃ᵐ Sample I.U i := by
  rcases i with q | q | q <;> exact MeasurableEquiv.refl _

def phaseSiteShift (I : Run P p S) (v : WorldKey → ℤ × ℤ) (ω : I.Ω) : I.Ω :=
  fun i => phaseSiteCast I v i (ω (phaseSiteIndex I v i))

theorem phaseSiteIndex_injective (I : Run P p S) (v : WorldKey → ℤ × ℤ) :
    Function.Injective (phaseSiteIndex I v) := by
  rintro (q | q | ⟨w,x⟩) (q' | q' | ⟨w',x'⟩) h <;>
    simp only [phaseSiteIndex, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact h
  · obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext rfl (add_right_cancel h)

theorem measurePreserving_phaseSiteShift (I : Run P p S) (v : WorldKey → ℤ × ℤ) :
    MeasurePreserving (phaseSiteShift I v) (I.Q F) (I.Q F) := by
  have hm (i : I.Coord) : Measurable (fun ω : I.Ω => phaseSiteShift I v ω i) :=
    (phaseSiteCast I v i).measurable.comp (measurable_pi_apply _)
  have hi := (iIndepFun_infinitePi
    (P := World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    (X := fun _ x => x) (fun _ => measurable_id)).precomp (phaseSiteIndex_injective I v)
  have hc := hi.comp (fun i => phaseSiteCast I v i) (fun i => (phaseSiteCast I v i).measurable)
  refine ⟨measurable_pi_iff.mpr hm, ?_⟩
  have he : (I.Q F).map (phaseSiteShift I v) =
      Measure.infinitePi (fun i => (I.Q F).map (fun ω => phaseSiteShift I v ω i)) :=
    hc.map_fun_eq_infinitePi_map hm
  rw [he]
  change Measure.infinitePi _ = Measure.infinitePi _
  congr 1
  funext i
  rcases i with q | q | ⟨w,x⟩
  · change (I.Q F).map (fun ω => ω (.inl q)) =
      World.coordinateLaw I.U I.periods I.plan.phaseSize F (.inl q)
    exact Measure.infinitePi_map_eval _ _
  · change (I.Q F).map (fun ω => ω (.inr (.inl q))) =
      World.coordinateLaw I.U I.periods I.plan.phaseSize F (.inr (.inl q))
    exact Measure.infinitePi_map_eval _ _
  · change (I.Q F).map (fun ω => ω (.inr (.inr (w,x+v w)))) = World.phaseLaw I.plan.phaseSize
    exact Measure.infinitePi_map_eval _ _

/-- Microscopic displacement of an integer site in the common (A,B) frame. -/
def siteDisplacement (I : Run P p S) (c : Access.Site) : ℤ × ℤ :=
  Access.siteCoord c 0 • I.periods 0 + Access.siteCoord c 1 • I.periods 1

def wallLongitudinalDisplacement (I : Run P p S) (c : Access.Site) (w : WorldKey) : ℤ × ℤ :=
  Access.siteCoord c (Gauges.transverse (Gauges.orientation w)) •
    I.periods (Gauges.transverse (Gauges.orientation w))

end AhlbergHoffman.Strict.R415.Integrator
