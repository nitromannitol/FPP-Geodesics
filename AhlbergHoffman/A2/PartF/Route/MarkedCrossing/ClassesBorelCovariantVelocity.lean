/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Route.OneCornerCrossing.VelocityMeasure

/-!
# Marked crossing velocities

Two-sided Birkhoff averages of the bounded
cell displacement, with covariance identifying the sums and cell corners.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour
namespace MarkedCrossingAux

/-- Each predecessor displacement has norm at most one. -/
theorem markedZ_one_bound {D : MarkedVarData} (ξ : MarkedState D) :
    ‖toPlane (markedZ D ξ 1)‖ ≤ 1 := by
  have he := toPlane_predecessor_q ξ.state
  have hz : toPlane (markedZ D ξ 1) =
      -crossingDisplacement (D.lAt ξ.ρ) (D.bAt ξ.ρ)
        (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state) := by
    change toPlane ((crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q - ξ.q) = _
    rw [R418.toPlane_sub]
    change toPlane _ - toPlane ξ.state.q = _
    rw [he]
    abel
  rw [hz, norm_neg]
  rcases crossingDisplacement_mem
    (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state) with h | h | h | h <;>
    rw [h] <;> norm_num [toPlane, EuclideanSpace.norm_eq]

/-- A bounded almost everywhere measurable field has a bounded measurable representative. -/
theorem exists_bounded_measurable_version {X : Type*} [MeasurableSpace X]
    {M : Measure X} {d : X → Plane} (hd : AEMeasurable d M)
    (hb : ∀ x, ‖d x‖ ≤ 1) :
    ∃ f : X → Plane, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ f =ᵐ[M] d := by
  classical
  let f := fun x => if ‖hd.mk d x‖ ≤ 1 then hd.mk d x else 0
  refine ⟨f, hd.measurable_mk.ite (measurableSet_le hd.measurable_mk.norm measurable_const)
    measurable_const, fun x => ?_, ?_⟩
  · dsimp [f]
    split_ifs with h
    · exact h
    · simp
  · filter_upwards [hd.ae_eq_mk] with x hx
    simp only [f, ← hx, ite_eq_left (hb x)]

/-- Telescoping a two-sided covariant cell displacement. -/
theorem marked_position_sums {D : MarkedVarData} {ξ : MarkedState D}
    (hc : ∀ j n : ℤ, markedZ D (markedIter D j ξ) n =
      markedZ D ξ (n + j) - markedZ D ξ j) :
    (∀ n : ℕ, toPlane (markedZ D ξ n) =
      ∑ k ∈ Finset.range n, toPlane (markedZ D ((markedStep D)^[k] ξ) 1)) ∧
    (∀ n : ℕ, toPlane (markedZ D ξ (-(n : ℤ))) =
      -∑ k ∈ Finset.range n, toPlane (markedZ D ((markedBack D)^[k + 1] ξ) 1)) := by
  have hf (n : ℕ) : markedIter D n ξ = (markedStep D)^[n] ξ := by
    simp [markedIter]
  have hb (n : ℕ) : markedIter D (-(n : ℤ)) ξ = (markedBack D)^[n] ξ := by
    cases n with
    | zero => simp [markedIter]
    | succ n =>
      rw [markedIter, ite_eq_right (by omega)]
      simp
  constructor
  · intro n
    induction n with
    | zero => simp [markedZ, toPlane]
    | succ n ih =>
      have he := congrArg toPlane (hc n 1)
      rw [hf, R418.toPlane_sub] at he
      rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
      have hn : (n : ℤ) + 1 = 1 + n := add_comm _ _
      rw [hn]
      exact (eq_sub_iff_add_eq.mp he).symm.trans (add_comm _ _)
  · intro n
    induction n with
    | zero => simp [markedZ, toPlane]
    | succ n ih =>
      have he := congrArg toPlane (hc (-((n + 1 : ℕ) : ℤ)) 1)
      rw [hb, R418.toPlane_sub] at he
      have hn : (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by omega
      rw [hn] at he
      rw [Finset.sum_range_succ, neg_add, ← ih]
      rw [he]
      abel

/-- Bounded corner offsets preserve both velocity limits. -/
theorem marked_velocity_of_position {D : MarkedVarData} {ξ : MarkedState D} {v : Plane}
    (hq : ξ.q = 0)
    (hf : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (markedZ D ξ n)) atTop (𝓝 v))
    (hb : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (markedZ D ξ (-(n : ℤ))))
      atTop (𝓝 (-v))) : HasMarkedVelocity D ξ v := by
  have hz (n : ℤ) : markedZ D ξ n = (markedAt D ξ n).q := by
    simp only [markedZ, hq, sub_zero]
  constructor
  · apply PartE.crossVel_tendsto_of_bounded hf
    intro n
    rw [hz]
    exact PartE.crossVel_norm_toPlane_corner_sub_le _ _
  · apply PartE.crossVel_tendsto_of_bounded hb
    intro n
    rw [hz]
    exact PartE.crossVel_norm_toPlane_corner_sub_le _ _

end MarkedCrossingAux

open MarkedCrossingAux in
theorem Route.F810 (hF802 : Stmt.F802) (hF805 : Stmt.F805) (hF809 : Stmt.F809)
    (hF801 : Stmt.F801) (hF804 : Stmt.F804) (hF746 : Stmt.F746) : Stmt.F810 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD M hM
  let ν := markedMeasure P μ J O Ms Xb D M
  have hm := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hi := hF804 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hfin := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hfin.2.2
    (ENNReal.mul_lt_top (by norm_num) hfin.2.1)⟩
  have hsigma := hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  obtain ⟨G, hG⟩ := hF746 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hcov := hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  let d := fun ξ : MarkedState D => toPlane (markedZ D ξ 1)
  have hd : AEMeasurable d ν := (measurable_of_countable toPlane).comp_aemeasurable (hsigma.2 1).1
  obtain ⟨f, hfm, hfb, hfd⟩ := exists_bounded_measurable_version hd markedZ_one_bound
  obtain ⟨T, hT, heS, heR⟩ := OneCornerCrossingAux.exists_equiv_of_ae_inverse
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (hi.mono fun ξ h => h.2.2)
  obtain ⟨V, hVm, hVi, hVae, hVint⟩ := PartB.exists_orbitVelocity ν T T.symm
    ⟨T.left_inv, T.right_inv⟩ hT (hT.symm T) f hfm ⟨1, hfb⟩
  have hfS := OneCornerCrossingAux.ae_iterates_eq hT.quasiMeasurePreserving heS
  have hfR := OneCornerCrossingAux.ae_iterates_eq (hT.symm T).quasiMeasurePreserving heR
  have hdS : ∀ᵐ ξ ∂ν, ∀ k : ℕ, f (T^[k] ξ) = d (T^[k] ξ) :=
    ae_all_iff.mpr fun k => (hT.iterate k).quasiMeasurePreserving.ae hfd
  have hdR : ∀ᵐ ξ ∂ν, ∀ k : ℕ, f (T.symm^[k] ξ) = d (T.symm^[k] ξ) :=
    ae_all_iff.mpr fun k => ((hT.symm T).iterate k).quasiMeasurePreserving.ae hfd
  refine ⟨V, hVm.aemeasurable, hVi, ?_, ?_, ?_⟩
  · filter_upwards [hVae, hfS, hfR, hdS, hdR, hcov, ae_restrict_mem₀ hsigma.1]
      with ξ hv hS hR hdSξ hdRξ hcξ hξ
    obtain ⟨hzf, hzb⟩ := marked_position_sums (fun j n => ((hcξ j).2.2.2 n).1)
    apply marked_velocity_of_position hξ.1
    · have he (k : ℕ) : f (T^[k] ξ) = d ((markedStep D)^[k] ξ) :=
        (hdSξ k).trans (congrArg d (hS k))
      simpa only [he, d, ← hzf] using hv.1
    · have he (k : ℕ) : f (T.symm^[k] ξ) = d ((markedBack D)^[k] ξ) :=
        (hdRξ k).trans (congrArg d (hR k))
      simpa only [he, d, ← hzb] using hv.2
  · filter_upwards [hVae, hT.quasiMeasurePreserving.ae hVae, heS] with ξ hx hy he
    rw [← he]
    exact (PartE.crossVel_orbitVelocity_fst_eq T f V rfl hy.1 hx.1).symm
  · exact hVint.trans (integral_congr_ae hfd)

end AhlbergHoffman.A2.PartF
