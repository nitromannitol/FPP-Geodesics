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

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartD.Route.Psi.CutOrder

/-!
# Strict order of the reference end

A common tight tail contradicts divergence.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedDriftAux

/-- Two tight rays cannot coalesce if their cocycle difference diverges along one of them. -/
theorem not_coalesce_of_tight_diverges {ω : Config} {g h : Ray} {B b : Cocycle}
    (hB : Additive B) (hb : Additive b) (hg : TightFor ω b g) (hh : TightFor ω B h)
    (x : Vertex) (hd : divergesAlong h (fun z => B x z - b x z)) : ¬ Coalesce g h := by
  rintro ⟨i, j, hij⟩
  have hconst (n : ℕ) : B x (h (j + n)) - b x (h (j + n)) = B x (h j) - b x (h j) := by
    induction n with
    | zero => simp only [add_zero]
    | succ n ih =>
      have he := hg.2 (i + n)
      rw [hij n, show i + n + 1 = i + (n + 1) by omega, hij (n + 1)] at he
      have hf := hh.2 (j + n)
      have hBa := hB x (h (j + n)) (h (j + n + 1))
      have hba := hb x (h (j + n)) (h (j + n + 1))
      simp only [Nat.add_succ] at he ⊢
      linarith only [he, hf, hBa, hba, ih]
  have ht := (tendsto_add_atTop_iff_nat j).mpr hd
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop (B x (h j) - b x (h j)))).exists
  have hc := hconst n
  rw [Nat.add_comm] at hc
  exact (hc ▸ hn).false

/-- A noncoalescing ordered pair is strictly ordered. -/
theorem endsLT_of_endsLE_not_coalesce {E g h : Ray}
    (hle : PartD.EndsLE E g h) (hn : ¬ Coalesce g h) : PartD.EndsLT E g h := by
  rcases hle with hc | he | ho
  · exact (hn hc).elim
  · exact Or.inl ⟨he, fun hh => hn (PartA.coalesce_trans he (PartA.coalesce_symmetric hh))⟩
  · exact Or.inr ho

end MarkedDriftAux

theorem Route.F838 (hF837 : Stmt.F837) (hF711 : Stmt.F711)
    (hF219 : Stmt.F219) (hF747 : Stmt.F747) : Stmt.F838 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have he := MarkedDriftAux.ae_env_of_current hM (hF219 P hP hμ hQ hC hJ hO)
  have hg := MarkedDriftAux.ae_env_of_current hM
    (hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0)
  have ha := MarkedDriftAux.ae_env_of_current hM (hF711 P hP hμ hQ hC hJ hO Ms Xb D hD)
  intro ι
  filter_upwards [he, hg, ha,
    hF837 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι]
      with ξ he hg ha hdiv
  intro hξ hl hu
  have hgood : ξ ∈ markedGood P μ C J O Ms Xb D G := by
    cases ι <;> exact hξ.1
  have hρ := hgood.1.1.2.1
  have hm := tMinus_mem C J O ξ.ω ξ.ρ ξ.t hl
  have hp := tPlus_mem D C J O ξ.ω ξ.ρ ξ.t hu
  have hbm := (ha ξ.ρ hρ _ ⟨hm.2.1, hm.2.2.trans ξ.time_window.2.le⟩).1
  have hbp := (ha ξ.ρ hρ _ ⟨ξ.time_window.1.le.trans hp.2.1, hp.2.2⟩).1
  have htm := (hg ξ.ρ hρ _ hm.1 (markedXPlus D ξ 0)).2.1.2
  have htp := (hg ξ.ρ hρ _ hp.1 (markedXMinus D ξ 0)).2.1.2
  have href : Additive (refCocycle O ι ξ.ρ ξ.ω) ∧
      TightFor ξ.ω (refCocycle O ι ξ.ρ ξ.ω) (refRay O ι ξ.ρ ξ.ω 0) := by
    cases ι
    · have hh := he ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ξ.ρ ξ.ω, O.Bm ξ.ρ ξ.ω) (by simp)
      exact ⟨hh.1, hh.2.2.2.1 0⟩
    · have hh := he ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ξ.ρ ξ.ω, O.Bp ξ.ρ ξ.ω) (by simp)
      exact ⟨hh.1, hh.2.2.2.1 0⟩
  have hnr := MarkedDriftAux.not_coalesce_of_tight_diverges href.1 hbm htm href.2 0 (hdiv hξ hl hu 0).1
  have hnl := MarkedDriftAux.not_coalesce_of_tight_diverges href.1 hbp htp href.2 0 (hdiv hξ hl hu 0).2
  obtain ⟨_, _, _, _, hle, -, hge⟩ := hgood.2
  refine ⟨hnr, hnl, ?_, ?_⟩
  · intro hi
    subst ι
    exact MarkedDriftAux.endsLT_of_endsLE_not_coalesce hle
      (fun hc => hnr (PartA.coalesce_symmetric hc))
  · intro hi
    subst ι
    exact MarkedDriftAux.endsLT_of_endsLE_not_coalesce hge hnl

end AhlbergHoffman.A2.PartF
