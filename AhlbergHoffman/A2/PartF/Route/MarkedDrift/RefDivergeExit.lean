/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedDrift
public import AhlbergHoffman.A2.PartF.Stmt.VarParamCovariance
public import AhlbergHoffman.A2.PartF.Route.MarkedCrossing.SigmaVarConstructionMeasurable

public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.RefDiverge
public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradictionLine

/-!
# The reference ray exits every earlier pocket

A path from the closed right side to the left side meets the line.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F846 (hF845 : Stmt.F845) (hF829 : Stmt.F829) (hF828 : Stmt.F828)
    (hF219 : Stmt.F219) (hF747 : Stmt.F747) : Stmt.F846 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have he := MarkedDriftAux.ae_env_of_current hM
    (hF219 P hP hμ hQ hC hJ hO)
  have hg := MarkedDriftAux.ae_env_of_current hM
    (hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0)
  have hm := MarkedDriftAux.ae_env_of_current hM (ae_isMetricConfig P hP)
  have hl := MarkedDriftAux.ae_env_of_current hM
    (hF828 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  have hn := MarkedDriftAux.ae_env_of_current hM
    (hF829 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  intro ι
  filter_upwards [he, hg, hm, hl, hn,
    hF845 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι]
      with ξ he hg hm hl hn hout
  intro hξ N hN
  have hgood : ξ ∈ markedGood P μ C J O Ms Xb D G := by
    cases ι <;> exact hξ.1
  obtain ⟨hlo, hup, -⟩ := hgood.2
  have hsigma := hgood.1.1
  have hρ := hsigma.2.1
  have hr : refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) ∈ rays ξ.ω (markedXMinus D ξ 0) := by
    cases ι
    · exact (he ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ξ.ρ ξ.ω, O.Bm ξ.ρ ξ.ω) (by simp)).2.2.1 _
    · exact (he ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ξ.ρ ξ.ω, O.Bp ξ.ρ ξ.ω) (by simp)).2.2.1 _
  let c := refRay O ι ξ.ρ ξ.ω (markedXMinus D ξ 0)
  let m : ℤ := -(N : ℤ)
  let Λ : ℤ → Vertex := fun k => if 0 ≤ k then markedLeftRay C J O D G ξ m hup k.toNat
    else markedRightRay C J O D G ξ m hlo (-k - 1).toNat
  have hΛ (k : ℤ) : Λ k = if 0 ≤ k then markedLeftRay C J O D G ξ m hup k.toNat
      else markedRightRay C J O D G ξ m hlo (-k - 1).toNat := rfl
  have hlines := hl ξ rfl hsigma hlo hup
  have hd := (hlines.1 m m).symm
  have hline := (hlines.2.2 m Λ hΛ).1
  have hoff := (hout hξ hlo hup m Λ hΛ).2
  have hx := ((hn ξ rfl hsigma hlo hup m 0 Λ hΛ).2.1 (by dsimp [m]; omega)).1
  have hp := (hg ξ.ρ hρ _ (tMinus_mem C J O ξ.ω ξ.ρ ξ.t hlo).1
    (markedXPlus D ξ m)).2.1.2.1
  have hq := (hg ξ.ρ hρ _ (tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hup).1
    (markedXMinus D ξ m)).2.1.2.1
  have hsep (z : Vertex) : ¬ (Planar.IsLeftOf Λ z ∧ Planar.IsRightOf Λ z) := by
    rw [MarkedCoalescenceAux.line_eq_shifted_pocket hd hΛ,
      PartE.isLeftOf_comp_add_iff, PartE.isRightOf_comp_add_iff]
    exact PartE.not_isLeftOf_and_isRightOf_pocketLineOfRays
      (Glue.isRay_planar hm.1 hp.2) (Glue.isRay_planar hm.1 hq.2)
      (Separation.adj_corner (markedAt D ξ m).q (markedAt D ξ m).i).symm hd z
  have hmeet : ∃ k : ℕ, c k ∈ range Λ := by
    by_contra! havoid
    have hxoff : markedXMinus D ξ 0 ∉ range Λ := by
      simpa only [c, hr.1] using havoid 0
    have hxright := (Planar.isLeftOf_or_isRightOf hline hxoff).resolve_left hx
    have hright (k : ℕ) : Planar.IsRightOf Λ (c k) :=
      (Planar.isRightOf_iff_of_seq (Glue.isRay_planar hm.1 hr.2).adj (Nat.zero_le k)
        (fun j _ _ => havoid j)).1 (by simpa only [c, hr.1] using hxright)
    obtain ⟨k, hk⟩ := hoff.exists
    exact hsep (c k) ⟨hk, hright k⟩
  obtain ⟨k, j, hj⟩ := hmeet
  rw [hΛ j] at hj
  by_cases hjpos : 0 ≤ j
  · rw [ite_eq_left hjpos] at hj
    exact ⟨false, hup, c k, ⟨k, rfl⟩, j.toNat, hj⟩
  · rw [ite_eq_right hjpos] at hj
    exact ⟨true, hlo, c k, ⟨k, rfl⟩, (-j - 1).toNat, hj⟩

end AhlbergHoffman.A2.PartF
