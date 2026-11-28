/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.DirConfinedCone
public import AhlbergHoffman.A2.PartB.IdealAux.BitConfined
public import AhlbergHoffman.A2.PartB.LateAux.ContactCore
public import AhlbergHoffman.A2.PartB.Planar.DigitalWest
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2TestRays

/-! # Changing the exterior cut and bracketing confined direction witnesses -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Ideal

open Late B07

/-- A sector end other than the upper endpoint precedes that endpoint at an exterior cut. -/
theorem cut_lt_upper_of_interval {L U F a : ℕ → ℤ × ℤ}
    (hext : EndsCCW U F L) (ha : EndsIcc L U a) (hnc : ¬ Coalesce a U) :
    EndsCCW F a U := by
  rcases ha with hc | hc | ho
  · exact (endsCCW_congr_mid hc).mpr hext.rotate
  · exact (hnc hc).elim
  · exact cut_lt_FU hext ho

/-- The upper endpoint cannot strictly precede a sector end at an exterior cut. -/
theorem not_cut_upper_of_interval {L U F a : ℕ → ℤ × ℤ}
    (hext : EndsCCW U F L) (ha : EndsIcc L U a) : ¬ EndsCCW F U a := by
  intro ho
  rcases ha with hc | hc | hi
  · exact hext.rotate.not_swap ((endsCCW_congr_right hc).mp ho)
  · exact PartA.not_endsCCW_same (((endsCCW_congr_right hc).mp ho).rotate.rotate)
  · exact (cut_lt_FU hext hi).not_swap ho

/-- The order of two ends in a closed sector is independent of the exterior cut. -/
theorem cut_order_of_interval {L U F E a b : ℕ → ℤ × ℤ}
    (hF : EndsCCW U F L) (hE : EndsCCW U E L)
    (ha : EndsIcc L U a) (hb : EndsIcc L U b) (ho : EndsCCW F a b) :
    EndsCCW E a b := by
  have hna : ¬ Coalesce a U := by
    intro hc
    exact not_cut_upper_of_interval hF hb ((endsCCW_congr_mid hc).mp ho)
  have hEaU := cut_lt_upper_of_interval hE ha hna
  by_cases hnb : Coalesce b U
  · exact (endsCCW_congr_right hnb).mpr hEaU
  · have habU := Transfer.endsCCW_trans_at_cut ho (cut_lt_upper_of_interval hF hb hnb)
    exact Transfer.endsCCW_trans_at_cut hEaU.rotate.rotate habU.rotate.rotate

/-- The west direction is absent from any ray whose frame directions are eastward. -/
theorem west_not_mem_dir {g : ℕ → ℤ × ℤ} (A : Plane ≃ₗᵢ[ℝ] Plane)
    (hd : ∀ u ∈ dir g, 0 ≤ (A u) 0) :
    A.symm (EuclideanSpace.single 0 (-1)) ∉ dir g := by
  intro hu
  have h := hd _ hu
  norm_num only [A.apply_symm_apply, PiLp.single_apply, ite_true] at h

/-- A digital west ray is a strict exterior reference for the two quadrant boundaries. -/
theorem west_exterior_of_setup {ω : Config} {FL FU : ℤ × ℤ → ℕ → ℤ × ℤ}
    {A : Plane ≃ₗᵢ[ℝ] Plane} (hS : Setup ω FL FU A) (x : ℤ × ℤ)
    {E : ℕ → ℤ × ℤ} (hE : Planar.IsRay Planar.squareLattice E)
    (hd : dir E = {A.symm (EuclideanSpace.single 0 (-1))}) :
    EndsCCW (FU x) E (FL x) := by
  have hEL : (range E ∩ range (FL x)).Finite := by
    rw [inter_comm]
    exact PartA.finite_range_inter_of_singleton_dir hE hd
      (west_not_mem_dir A (fun u hu => (hS.dirL x u hu).1))
  have hEU : (range E ∩ range (FU x)).Finite := by
    rw [inter_comm]
    exact PartA.finite_range_inter_of_singleton_dir hE hd
      (west_not_mem_dir A (fun u hu => (hS.dirU x u hu).1))
  have hLU := PartA.finite_range_inter_of_not_coalesce hS.metric
    (by rw [(hS.rayL x).1]; exact hS.rayL x)
    (by rw [(hS.rayU x).1]; exact hS.rayU x) (hS.noncoal x)
  exact (endsCCW_southeast_northeast_west hS.det hE
    (Glue.isRay_planar hS.metric.1 (hS.rayL x).2)
    (Glue.isRay_planar hS.metric.1 (hS.rayU x).2)
    hEL hLU hEU hd (hS.dirL x) (hS.dirU x) (hS.dirRot x)).rotate

/-- A ray directed west is eventually in every positive-slope open west cone. -/
theorem eventually_west_of_dir {A : Plane ≃ₗᵢ[ℝ] Plane} {E : ℕ → ℤ × ℤ}
    (hE : Planar.IsRay Planar.squareLattice E)
    (hd : dir E = {A.symm (EuclideanSpace.single 0 (-1))}) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)) := by
  have hev := eventually_unitDir_mem_of_dir_subset hE.injective (isOpen_inWestCone A τ) (by
    intro u hu
    rw [hd, mem_singleton_iff] at hu
    subst u
    change InWestCone A τ (A.symm (EuclideanSpace.single 0 (-1)))
    simpa [InWestCone] using hτ)
  exact hev.mono fun _ hk => inWestCone_of_unitDir A hk

/-- Two noncoalescing rays on a metric configuration have disjoint sufficiently late tails. -/
theorem eventually_disjoint_of_not_coalesce {ω : Config} (hω : IsMetricConfig ω)
    {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω (a 0)) (hb : b ∈ rays ω (b 0))
    (hnc : ¬ Coalesce a b) : ∃ K : ℕ, ∀ i j, K ≤ i → K ≤ j → a i ≠ b j := by
  have hfin := PartA.finite_range_inter_of_not_coalesce hω ha hb hnc
  have hia := (Glue.isRay_planar hω.1 ha.2).injective
  have hi : (a ⁻¹' (range a ∩ range b)).Finite := hfin.preimage hia.injOn
  have hev : ∀ᶠ i in atTop, a i ∉ range a ∩ range b :=
    Nat.cofinite_eq_atTop ▸ hi.eventually_cofinite_notMem
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  exact ⟨K, fun i j hi _ he => hK i hi ⟨⟨i, rfl⟩, ⟨j, he.symm⟩⟩⟩

end AhlbergHoffman.A2.PartB.Ideal
