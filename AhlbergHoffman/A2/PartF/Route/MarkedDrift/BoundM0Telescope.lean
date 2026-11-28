/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.BoundM0Measurable
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import Mathlib.Dynamics.BirkhoffSum.Basic

/-!
# Telescoping the marked backward drift

One backward step transports both cocycles and the
nearest upper parameter. Invariance of the marked current permits induction
on the length of the Birkhoff sum; additivity closes each induction step.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

theorem difference_transport {D : MarkedVarData} {C : Canon} {J : Chart} {O : OneSided}
    (ξ η : MarkedState D) (ι : Bool) (z : Vertex)
    (hω : η.ω = latticeShift z ξ.ω) (hρ : η.ρ = ξ.ρ)
    (ht : η.t = rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t)
    (hup : sInf (varNodes C J O (latticeShift z ξ.ω) ξ.ρ ∩
      Icc (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z ξ.t) (D.L (latticeShift z ξ.ω) ξ.ρ)) =
      rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z (sInf (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ))))
    (hb : ∀ u ∈ Icc 0 (D.L ξ.ω ξ.ρ), ∀ x y,
      D.b (latticeShift z ξ.ω) ξ.ρ (rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω z u) x y =
        D.b ξ.ω ξ.ρ u (x + z) (y + z))
    (hr : ∀ x y, refCocycle O ι ξ.ρ (latticeShift z ξ.ω) x y = refCocycle O ι ξ.ρ ξ.ω (x + z) (y + z))
    (hu : markedSideDomain C J O D false ξ) (hu' : markedSideDomain C J O D false η) (x y : Vertex) :
    D.b η.ω η.ρ (tPlus D C J O η.ω η.ρ η.t hu') x y - refCocycle O ι η.ρ η.ω x y =
      D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (x + z) (y + z) -
        refCocycle O ι ξ.ρ ξ.ω (x + z) (y + z) := by
  have huI := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).2
  have huI' : tPlus D C J O ξ.ω ξ.ρ ξ.t hu ∈ Icc 0 (D.L ξ.ω ξ.ρ) :=
    ⟨ξ.time_window.1.le.trans huI.1, huI.2⟩
  change D.b η.ω η.ρ (sInf (varNodes C J O η.ω η.ρ ∩ Icc η.t (D.L η.ω η.ρ))) x y - _ = _
  rw [hω, hρ, ht, hup]
  exact congrArg₂ (· - ·) (hb _ huI' x y) (hr x y)

end MarkedDriftAux
open MarkedDriftAux

theorem Route.F840 (hF809 : Stmt.F809) (hF806 : Stmt.F806) (hF741 : Stmt.F741)
    (hF801 : Stmt.F801) (hF803 : Stmt.F803) (hF805 : Stmt.F805)
    (hF711 : Stmt.F711) (hF712 : Stmt.F712) (hF723 : Stmt.F723) (hF502 : Stmt.F502) : Stmt.F840 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι
  classical
  let ν := markedMeasure P μ J O Ms Xb D M
  let f : MarkedState D → ℝ := fun ξ =>
    if h : markedSideDomain C J O D false ξ then markedDrift C J O D ι ξ h else 0
  have hac : ν ≪ M := Measure.restrict_le_self.absolutelyContinuous
  have hσ : ∀ᵐ ξ : MarkedState D ∂ν, ξ ∈ markedSigma P μ J O Ms Xb D :=
    ae_restrict_mem₀ (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have h805 := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hpull {p : MarkedState D → Prop} (h : ∀ᵐ ξ ∂ν, p ξ) : ∀ᵐ ξ ∂ν, p (markedBack D ξ) := by
    apply ae_of_ae_map h805.2.1
    rwa [h805.2.2.2]
  have hdom : ∀ᵐ ξ : MarkedState D ∂ν, markedSideDomain C J O D false ξ := by
    filter_upwards [hσ, hac.ae_le (markedCurrent_ae_env hM
      (hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD))] with ξ hξ hd
    exact (hd ξ rfl hξ.2.1).2
  have hcov := ae_all_iff.mpr (fun z : Vertex => hF741 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have hbcov := ae_all_iff.mpr (fun z : Vertex => hF723 P hP hμ hQ hC hJ hO Ms Xb D hD z)
  have htransport : ∀ᵐ ξ : MarkedState D ∂ν,
      ∀ (hu : markedSideDomain C J O D false ξ) (hu' : markedSideDomain C J O D false (markedBack D ξ)) (n : ℤ),
      D.b (markedBack D ξ).ω (markedBack D ξ).ρ
        (tPlus D C J O (markedBack D ξ).ω (markedBack D ξ).ρ (markedBack D ξ).t hu')
        (markedXMinus D (markedBack D ξ) 0) (markedXMinus D (markedBack D ξ) n) -
        refCocycle O ι (markedBack D ξ).ρ (markedBack D ξ).ω
          (markedXMinus D (markedBack D ξ) 0) (markedXMinus D (markedBack D ξ) n) =
      D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ (-1)) (markedXMinus D ξ (n - 1)) -
        refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ (-1)) (markedXMinus D ξ (n - 1)) := by
    filter_upwards [hσ, hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM,
      hac.ae_le (markedCurrent_ae_env hM (hF803 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD)),
      hac.ae_le (markedCurrent_ae_env hM hcov), hac.ae_le (markedCurrent_ae_env hM hbcov),
      hac.ae_le (markedCurrent_ae_env hM (hF502 P hP hμ hQ hC hJ hO))]
      with ξ hξ horb htrans hparam hbc hr
    intro hu hu' n
    have hback : markedIter D (-1) ξ = markedBack D ξ := by simp [markedIter]
    have hz : markedZ D ξ (-1) = (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q := by
      change (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q - ξ.q = _
      rw [hξ.1, sub_zero]
    have hT := (htrans ξ rfl hξ).2
    have hη : markedBack D ξ = ⟨ξ.ρ, translateState
        (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ξ.state
        (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).i hT
        (crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).outgoing⟩ :=
      congrArg (MarkedState.mk ξ.ρ) (translatedSuccessor_of hT)
    have ht : (markedBack D ξ).t = rParam (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.ω (markedZ D ξ (-1)) ξ.t := by
      rw [hz, hη]
      rfl
    have ho := horb (-1)
    rw [hback] at ho
    have hpc := (hparam (markedZ D ξ (-1)) ξ.ρ hξ.2.1 ξ.t (Ioo_subset_Icc_self ξ.time_window)).2.1
    have hrc : ∀ x y, refCocycle O ι ξ.ρ (latticeShift (markedZ D ξ (-1)) ξ.ω) x y =
        refCocycle O ι ξ.ρ ξ.ω (x + markedZ D ξ (-1)) (y + markedZ D ξ (-1)) := by
      intro x y
      have he := hr (markedZ D ξ (-1)) ξ.ρ ⟨hξ.2.1.1.1, hξ.2.1.1.2.1⟩ x y
      cases ι
      · exact he.2.2.2.2.2.1
      · exact he.2.2.2.2.1
    have he := difference_transport ξ (markedBack D ξ) ι (markedZ D ξ (-1)) ho.1 ho.2.1 ht hpc
      (hbc (markedZ D ξ (-1)) ξ.ρ hξ.2.1) hrc hu hu'
      (markedXMinus D (markedBack D ξ) 0) (markedXMinus D (markedBack D ξ) n)
    have hx₀ := (ho.2.2.2 0).2.1
    have hxn := (ho.2.2.2 n).2.1
    rw [hx₀, hxn] at he ⊢
    simp only [sub_add_cancel, zero_add] at he
    simpa only [sub_eq_add_neg, zero_add] using he
  have hadd : ∀ᵐ ξ : MarkedState D ∂ν, ∀ hu : markedSideDomain C J O D false ξ,
      Additive (D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu)) ∧ Additive (refCocycle O ι ξ.ρ ξ.ω) := by
    filter_upwards [hσ, hac.ae_le (markedCurrent_ae_env hM (hF711 P hP hμ hQ hC hJ hO Ms Xb D hD)),
      hac.ae_le (markedCurrent_ae_env hM (hF712 P hP hμ hQ hC hJ hO Ms Xb D hD))] with ξ hξ hb he
    intro hu
    have hup := (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu).2
    refine ⟨(hb ξ.ρ hξ.2.1 _ ⟨ξ.time_window.1.le.trans hup.1, hup.2⟩).1, ?_⟩
    have hL := ξ.time_window.1.le.trans ξ.time_window.2.le
    cases ι
    · simpa only [refCocycle, Bool.false_eq_true, ite_false, ← (he ξ.ρ hξ.2.1).2] using
        (hb ξ.ρ hξ.2.1 _ ⟨hL, le_rfl⟩).1
    · simpa only [refCocycle, ite_true, ← (he ξ.ρ hξ.2.1).1] using (hb ξ.ρ hξ.2.1 0 ⟨le_rfl, hL⟩).1
  have hsum : ∀ N : ℕ, ∀ᵐ ξ : MarkedState D ∂ν, ∀ hu : markedSideDomain C J O D false ξ,
      ∑ j ∈ Finset.range N, f ((markedBack D)^[j] ξ) =
        D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu) (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) -
        refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-(N : ℤ))) := by
    intro N
    induction N with
    | zero =>
      filter_upwards [hadd] with ξ ha hu
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, neg_zero,
        (ha hu).1.self, (ha hu).2.self, sub_self]
    | succ N ih =>
      filter_upwards [hpull ih, hpull hdom, htransport, hadd] with ξ hi hd ht ha hu
      have hsumback := hi hd
      have hbackdiff := ht hu hd (-(N : ℤ))
      have hsum' : ∑ j ∈ Finset.range (N + 1), f ((markedBack D)^[j] ξ) =
          f ξ + ∑ j ∈ Finset.range N, f ((markedBack D)^[j] (markedBack D ξ)) := by
        exact birkhoffSum_succ_apply' (markedBack D) f N ξ
      rw [hsum', hsumback, hbackdiff]
      have hf : f ξ = D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t hu)
          (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) -
          refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) := by
        exact dite_eq_left hu
      rw [hf]
      have hidx : -(↑(N + 1) : ℤ) = -(N : ℤ) - 1 := by omega
      rw [hidx, (ha hu).1 (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) (markedXMinus D ξ (-(N : ℤ) - 1)),
        (ha hu).2 (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) (markedXMinus D ξ (-(N : ℤ) - 1))]
      ring
  filter_upwards [ae_all_iff.mpr hsum] with ξ hξ hu N
  exact hξ N hu

end AhlbergHoffman.A2.PartF
