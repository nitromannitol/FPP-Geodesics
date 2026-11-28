/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
import Mathlib.Tactic

/-! # Physical input tubes under period grouping

`U.location` and `U.shift` stay in physical
lattice coordinates. Radius `L` in old space units becomes `L/D` in the new
units; no environmental or private shift is multiplied by `D` here.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Strict.R415.P10

/-- The literal observation tube of an old or new finite nominal window. -/
def roadTube (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (L a b : ℝ) : Set Plane :=
  {x | ∃ t ∈ Icc a b, ‖frame (x-t • d)‖ ≤ L}

def tubeEdges (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (L a b : ℝ) : Set Edge :=
  {e | ∃ x y : ℤ × ℤ, e.1 = s(x,y) ∧ ∃ t : unitInterval,
    (1/(n : ℝ)) • ((1-(t : ℝ)) • toPlane x+(t : ℝ) • toPlane y) ∈ roadTube frame d L a b}

def tubePrivate (U : PrivateField) (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) (L a b : ℝ) : Set U.Index := {i | (1/(n : ℝ)) • U.location i ∈ roadTube frame d L a b}

abbrev roadInputSigma (U : PrivateField) (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) (L a b : ℝ) : MeasurableSpace (Config × (U.Index → U.Sample)) :=
  letI := U.sampleMeasurable
  MeasurableSpace.comap (fun q : Config × (U.Index → U.Sample) =>
    ((fun e : tubeEdges n frame d L a b => q.1 e.1),fun i : tubePrivate U n frame d L a b => q.2 i.1)) inferInstance

/-- Coordinate restriction between two literal weight/private observation sets. -/
theorem observationSigma_mono (U : PrivateField) {E E' : Set Edge} {J J' : Set U.Index}
    (hE : E ⊆ E') (hJ : J ⊆ J') :
    letI := U.sampleMeasurable
    MeasurableSpace.comap (fun q : Config × (U.Index → U.Sample) =>
      ((fun e : E => q.1 e.val),fun i : J => q.2 i.val)) inferInstance ≤
    MeasurableSpace.comap (fun q : Config × (U.Index → U.Sample) =>
      ((fun e : E' => q.1 e.val),fun i : J' => q.2 i.val)) inferInstance := by
  let := U.sampleMeasurable
  let f (x : (E' → ℝ≥0) × (J' → U.Sample)) :=
    ((fun e : E => x.1 ⟨e.val,hE e.property⟩),fun i : J => x.2 ⟨i.val,hJ i.property⟩)
  have hf : Measurable f :=
    (measurable_pi_iff.2 (fun _ => (measurable_pi_apply _).comp measurable_fst)).prodMk
      (measurable_pi_iff.2 (fun _ => (measurable_pi_apply _).comp measurable_snd))
  let obs (q : Config × (U.Index → U.Sample)) :=
    ((fun e : E' => q.1 e.val),fun i : J' => q.2 i.val)
  have ho : Measurable[MeasurableSpace.comap obs inferInstance] obs := measurable_iff_comap_le.2 le_rfl
  exact (hf.comp ho).comap_le

/-- Old physical positions in the radius-L tube lie in the new radius-ten
window when L≤10D. D groups time periods, and n remains microscopic. -/
theorem roadTube_rescale (D n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) (L a b : ℝ) (hL : L ≤ 10*(D : ℝ)) {x : Plane}
    (hx : (1/(n : ℝ)) • x ∈ roadTube frame d L (a*(D : ℝ)) (b*(D : ℝ))) :
    (1/((D*n : ℕ+) : ℝ)) • x ∈ roadTube frame d 10 a b := by
  obtain ⟨t,ht,ht'⟩ := hx
  have hD : (0 : ℝ) < D := by positivity
  refine ⟨t/(D : ℝ),⟨(le_div_iff₀ hD).2 ht.1,(div_le_iff₀ hD).2 ht.2⟩,?_⟩
  have he : (1/((D*n : ℕ+) : ℝ)) • x-(t/(D : ℝ)) • d =
      (1/(D : ℝ)) • ((1/(n : ℝ)) • x-t • d) := by
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> push_cast <;> field_simp
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.2 hD)]
  apply (mul_le_mul_of_nonneg_left ht' (by positivity)).trans
  rw [one_div_mul_eq_div]
  exact (div_le_iff₀ hD).2 hL

theorem roadInputSigma_rescale (U : PrivateField) (D n : ℕ+)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (L a b : ℝ) (hL : L ≤ 10*(D : ℝ)) :
    roadInputSigma U n frame d L (a*(D : ℝ)) (b*(D : ℝ)) ≤
      roadInputSigma U (D*n) frame d 10 a b := by
  apply observationSigma_mono
  · rintro e ⟨x,y,he,t,ht⟩
    exact ⟨x,y,he,t,roadTube_rescale D n frame d L a b hL ht⟩
  · intro i hi
    exact roadTube_rescale D n frame d L a b hL hi

end AhlbergHoffman.Strict.R415.P10
