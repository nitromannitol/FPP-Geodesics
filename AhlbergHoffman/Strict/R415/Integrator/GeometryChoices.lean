/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.Data
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-! # Nearby rational face-cone frames

This is deterministic linear algebra and density, with no probabilistic
input. The tolerance is arbitrary, so geometry can be chosen after a menu.
-/

@[expose] public noncomputable section

open Set Module
open scoped Topology

namespace AhlbergHoffman.Strict.R415.Integrator

variable {μ : PlaneNorm}

private theorem endpoints_independent (f : FlatFace μ) :
    LinearIndependent ℝ ![f.a, f.b] := by
  have hh := Roads.face_form_endpoints f
  apply linearIndependent_fin2.mpr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · intro hb
    simpa [hb] using hh.2
  · intro c hc
    have he := congrArg f.h hc
    simp only [map_smul, smul_eq_mul, hh.1, hh.2, mul_one] at he
    subst c
    exact f.a_ne_b (by simpa using hc.symm)

private def faceBasis (f : FlatFace μ) : Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank (endpoints_independent f) (by simp [Plane])

private def faceFrame (f : FlatFace μ) : Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  (faceBasis f).equivFun.toContinuousLinearEquiv

private theorem faceFrame_a (f : FlatFace μ) : faceFrame f f.a = Pi.single 0 1 := by
  have hb : (faceBasis f) 0 = f.a := by simp [faceBasis]
  rw [← hb]
  change (faceBasis f).equivFun ((faceBasis f) 0) = _
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem faceFrame_b (f : FlatFace μ) : faceFrame f f.b = Pi.single 1 1 := by
  have hb : (faceBasis f) 1 = f.b := by simp [faceBasis]
  rw [← hb]
  change (faceBasis f).equivFun ((faceBasis f) 1) = _
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem faceFrame_reconstruct (f : FlatFace μ) (x : Plane) :
    x = (faceFrame f x 0) • f.a + (faceFrame f x 1) • f.b := by
  have h := (faceBasis f).equivFun.symm_apply_apply x
  simpa [Basis.equivFun_symm_apply, Fin.sum_univ_two, faceBasis, faceFrame] using h.symm

private theorem rational_dense :
    DenseRange (fun q : Fin 2 → ℚ => (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
      (fun i => (q i : ℝ))) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) (by fun_prop)

/-- Each endpoint has a nearby rational point strictly inside the cone and
strictly closer to its own face-coordinate axis. These strict inequalities
also guarantee independence of the two choices. -/
private theorem rational_near_endpoint (f : FlatFace μ) (η : ℝ) (hη : 0 < η)
    (o : Fin 2) :
    ∃ v : Plane, (∀ j : Fin 2, ∃ q : ℚ, v j = (q : ℝ)) ∧
      0 < faceFrame f v (1-o) ∧ faceFrame f v (1-o) < faceFrame f v o ∧
      ‖v - (![f.a, f.b] o)‖ < η := by
  let a := ![f.a, f.b] o
  let b := ![f.a, f.b] (1-o)
  let t := min (1/4 : ℝ) (η / (2 * (‖b-a‖ + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hη (by positivity))
  have ht4 : t ≤ 1/4 := min_le_left _ _
  have htn : t * ‖b-a‖ < η := by
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (‖b-a‖ + 1))).mp
      (min_le_right (1/4 : ℝ) (η / (2 * (‖b-a‖ + 1))))
    have hp := mul_pos ht (by norm_num : (0 : ℝ) < 2)
    nlinarith only [hm, ht, norm_nonneg (b-a), hη]
  let u : Plane := (1-t) • a + t • b
  have hu : ‖u-a‖ < η := by
    have he : u-a = t • (b-a) := by dsimp [u]; module
    rw [he, norm_smul, Real.norm_of_nonneg ht.le]
    exact htn
  let V : Set Plane := {v | 0 < faceFrame f v (1-o) ∧
    faceFrame f v (1-o) < faceFrame f v o ∧ ‖v-a‖ < η}
  have hopen : IsOpen V := by
    apply IsOpen.and _ (IsOpen.and _ _)
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const
  have hmem : u ∈ V := by
    have ha : faceFrame f a = Pi.single o 1 := by
      fin_cases o <;> simp [a, faceFrame_a, faceFrame_b]
    have hb : faceFrame f b = Pi.single (1-o) 1 := by
      fin_cases o <;> simp [b, faceFrame_a, faceFrame_b]
    dsimp [V, u]
    rw [map_add, map_smul, map_smul, ha, hb]
    have hne : o ≠ 1-o := by fin_cases o <;> decide
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm, Pi.single_eq_of_ne hne, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add]
    exact ⟨ht, by linarith only [ht4], hu⟩
  obtain ⟨q, hq⟩ := rational_dense.exists_mem_open hopen ⟨u, hmem⟩
  exact ⟨_, (fun j => ⟨q j, rfl⟩), hq⟩

/-- Arbitrarily nearby rational independent directions in the face cone,
with exactly the requested rational slope. No road or probability space is
used to make these deterministic choices. -/
theorem exists_nearby_geometry (f : FlatFace μ) (s : ℚ) (hs : 0 < s)
    (hs4 : s < 1/4) (η : ℝ) (hη : 0 < η) :
    ∃ g : RoadGeometry f, g.s = s ∧
      ‖g.frame.symm (Pi.single 0 1) - f.a‖ < η ∧
      ‖g.frame.symm (Pi.single 1 1) - f.b‖ < η := by
  obtain ⟨v, hvq, hv0, hv1, hvη⟩ := rational_near_endpoint f η hη 0
  obtain ⟨w, hwq, hw0, hw1, hwη⟩ := rational_near_endpoint f η hη 1
  norm_num only [Fin.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hv0 hv1 hvη hw0 hw1 hwη
  have hli : LinearIndependent ℝ ![v,w] := by
    apply linearIndependent_fin2.mpr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro he
      simp [he] at hw0
    · intro c hc
      have h0 := congrArg (fun x => faceFrame f x 0) hc
      have h1 := congrArg (fun x => faceFrame f x 1) hc
      simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h0 h1
      have hcpos : 0 < c := (mul_pos_iff_of_pos_right hw0).mp (h0 ▸ hv0.trans hv1)
      have hh := mul_lt_mul_of_pos_left hw1 hcpos
      rw [h0, h1] at hh
      exact (not_lt_of_ge hv1.le) hh
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Plane])
  let A := b.equivFun.toContinuousLinearEquiv
  have hA (i : Fin 2) : A.symm (Pi.single i 1) = ![v,w] i := by
    simp [A, Basis.equivFun_symm_apply, b]
  refine ⟨⟨A, ?_, ?_, s, hs, hs4⟩, rfl, ?_, ?_⟩
  · intro i j
    rw [hA]
    fin_cases i
    · exact hvq j
    · exact hwq j
  · intro i
    rw [hA]
    fin_cases i
    · exact ⟨_, _, (hv0.trans hv1).le, hv0.le, faceFrame_reconstruct f v⟩
    · exact ⟨_, _, hw0.le, (hw0.trans hw1).le, faceFrame_reconstruct f w⟩
  · simpa [hA] using hvη
  · simpa [hA] using hwη

end AhlbergHoffman.Strict.R415.Integrator
