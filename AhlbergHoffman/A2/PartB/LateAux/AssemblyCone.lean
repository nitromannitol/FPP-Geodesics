/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.West.FarPoints

/-!
# Finitely many vertices outside a cone

A path whose accumulation directions lie in an open cone has only finitely many vertices outside
the cone.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

theorem frame_unitDir (A : Plane ≃ₗᵢ[ℝ] Plane) {z : ℤ × ℤ} :
    (A (unitDir z)) 0 = ‖toPlane z‖⁻¹ * (A (toPlane z)) 0 ∧
      (A (unitDir z)) 1 = ‖toPlane z‖⁻¹ * (A (toPlane z)) 1 := by
  unfold unitDir
  rw [map_smul]
  simp

theorem finite_bad_of_dir_subset {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (A : Plane ≃ₗᵢ[ℝ] Plane) {κ : ℝ} (hdir : ∀ u ∈ dir g, κ * |(A u) 1| < (A u) 0) :
    {i : ℕ | (A (toPlane (g i))) 0 < κ * |(A (toPlane (g i))) 1|}.Finite := by
  have h0 : Continuous fun u : Plane => (A u) 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp A.continuous
  have h1 : Continuous fun u : Plane => (A u) 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp A.continuous
  have hopen : IsOpen {u : Plane | κ * |(A u) 1| < (A u) 0} :=
    isOpen_lt (continuous_const.mul h1.abs) h0
  have hev := eventually_unitDir_mem_of_dir_subset hg hopen (fun u hu => hdir u hu)
  have hfin : {k | g k = 0}.Finite :=
    Set.Subsingleton.finite (fun a ha b hb => hg (ha.trans hb.symm))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine (Set.finite_lt_nat N).union hfin |>.subset ?_
  intro i hi
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨hiN, hne⟩ := hcon
  have hm := hN i hiN
  have hpos : 0 < ‖toPlane (g i)‖ := by
    have := norm_unitDir_eq_one hne
    rcases (norm_nonneg (toPlane (g i))).lt_or_eq with h | h
    · exact h
    · exfalso
      unfold unitDir at this
      rw [← h] at this
      simp at this
  obtain ⟨e0, e1⟩ := frame_unitDir A (z := g i)
  simp only [mem_ofPred_eq] at hm hi
  rw [e0, e1, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at hm
  have : ‖toPlane (g i)‖⁻¹ * (κ * |(A (toPlane (g i))) 1|) <
      ‖toPlane (g i)‖⁻¹ * (A (toPlane (g i))) 0 := by
    calc _ = κ * (‖toPlane (g i)‖⁻¹ * |(A (toPlane (g i))) 1|) := by ring
      _ < _ := hm
  have := lt_of_mul_lt_mul_left this (inv_pos.mpr hpos).le
  linarith

end AhlbergHoffman.A2.PartB.Late
