/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarDictionary
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarMeasure

/-!
# Stabilization and shift covariance of `Λ_*^σ`

* Stabilization: a vertex on `g_{-N}^σ` for infinitely many `N` lies on it for all large `N` by trapping, i.e.
  lies in `Λ_*^σ`.
* Covariance: by the ray covariance `g_m^σ(S^n χ) = g_{m+n}^σ(χ) - z_n(χ)` the vertex sets of `g_{-N}^σ(S^n χ)`
  and `g_{-N+n}^σ(χ) - z_n(χ)` agree, and the shift of the index `N ↦ N - n` does not change the liminf. The
  domains of `u_σ` at `χ` and at the iterates `S^n χ` hold because `M_var`-almost every state has its whole orbit in
  `Σ_good^+` (by the fullness of the good set and the preserved `M_var`) over environments of the full event on which the side times are defined.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

/-- Shifting the index of a liminf over `N → ∞` by an integer does not change it. -/
theorem eventually_neg_add_iff (p : ℤ → Prop) (n : ℤ) :
    (∀ᶠ N : ℕ in atTop, p (-(N : ℤ) + n)) ↔ ∀ᶠ N : ℕ in atTop, p (-(N : ℤ)) := by
  constructor
  · intro hp
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨N₀ + n.natAbs, fun N hN => ?_⟩
    have h1 := hN₀ ((N : ℤ) + n).toNat (by omega)
    have e : -((((N : ℤ) + n).toNat : ℕ) : ℤ) + n = -(N : ℤ) := by omega
    rwa [e] at h1
  · intro hp
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨N₀ + n.natAbs, fun N hN => ?_⟩
    have h1 := hN₀ ((N : ℤ) - n).toNat (by omega)
    have e : -((((N : ℤ) - n).toNat : ℕ) : ℤ) = -(N : ℤ) + n := by omega
    rwa [e] at h1

section Deterministic

variable {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows}

/-- Covariance of `Λ_*^σ` from the covariance of the rays. -/
theorem markedLimInf_iter_eq {σ : Bool} {ξ : MarkedState D} {n : ℤ} (h : markedSideDomain C J O D σ ξ)
    (h' : markedSideDomain C J O D σ (markedIter D n ξ))
    (hcov : ∀ (m : ℤ) (k : ℕ), markedSideRay C J O D G σ (markedIter D n ξ) m h' k =
      markedSideRay C J O D G σ ξ (m + n) h k - markedZ D ξ n) :
    markedLimInf C J O D G σ (markedIter D n ξ) =
      (fun v => v - markedZ D ξ n) '' markedLimInf C J O D G σ ξ := by
  ext v
  constructor
  · rintro ⟨h₀, hev⟩
    refine ⟨v + markedZ D ξ n, ?_, by simp⟩
    refine ⟨h, ?_⟩
    have h1 : ∀ᶠ N : ℕ in atTop,
        v + markedZ D ξ n ∈ Set.range (markedSideRay C J O D G σ ξ (-(N : ℤ) + n) h) := by
      filter_upwards [hev] with N hN
      obtain ⟨k, hk⟩ := hN
      refine ⟨k, ?_⟩
      have := hcov (-(N : ℤ)) k
      rw [hk] at this
      rw [this]; abel
    exact (eventually_neg_add_iff
      (fun m => v + markedZ D ξ n ∈ Set.range (markedSideRay C J O D G σ ξ m h)) n).1 h1
  · rintro ⟨w, ⟨h₀, hw⟩, rfl⟩
    refine ⟨h', ?_⟩
    have h1 := (eventually_neg_add_iff
      (fun m => w ∈ Set.range (markedSideRay C J O D G σ ξ m h)) n).2 hw
    filter_upwards [h1] with N hN
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [hcov (-(N : ℤ)) k, hk]⟩

end Deterministic

section Almost

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ}
  {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows} {M : Measure (MarkedState D)}

/-- `M_var`-almost every state of `Σ_good^+` has `Λ_*^σ(S^n χ) = Λ_*^σ(χ) - z_n(χ)` for every `n`. -/
theorem ae_markedLimInf_iter (hM : IsMarkedCurrent P μ J O Ms Xb D M)
    (hs : AEMeasurable (markedStep D) (markedMeasure P μ J O Ms Xb D M))
    (hb : AEMeasurable (markedBack D) (markedMeasure P μ J O Ms Xb D M))
    (hs' : Measure.map (markedStep D) (markedMeasure P μ J O Ms Xb D M) = markedMeasure P μ J O Ms Xb D M)
    (hb' : Measure.map (markedBack D) (markedMeasure P μ J O Ms Xb D M) = markedMeasure P μ J O Ms Xb D M)
    (hdom : ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω →
      markedSideDomain C J O D true ξ ∧ markedSideDomain C J O D false ξ)
    (hcov : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ∀ (j n : ℤ) (σ : Bool) (h : markedSideDomain C J O D σ ξ)
      (h' : markedSideDomain C J O D σ (markedIter D j ξ)) (k : ℕ),
      markedSideRay C J O D G σ (markedIter D j ξ) n h' k =
        markedSideRay C J O D G σ ξ (n + j) h k - markedZ D ξ j)
    (hinv : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M),
      (markedStep D ξ ∈ markedGood P μ C J O Ms Xb D G ↔ ξ ∈ markedGood P μ C J O Ms Xb D G) ∧
        (markedBack D ξ ∈ markedGood P μ C J O Ms Xb D G ↔ ξ ∈ markedGood P μ C J O Ms Xb D G)) :
    ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ ∈ markedGood P μ C J O Ms Xb D G →
      ∀ (σ : Bool) (n : ℤ), markedLimInf C J O D G σ (markedIter D n ξ) =
        (fun v => v - markedZ D ξ n) '' markedLimInf C J O D G σ ξ := by
  obtain ⟨E, -, hEg, hEae⟩ := exists_measurable_env hM hdom
  have hν : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ.ω ∈ E := ae_markedMeasure_of_ae hEae
  have hiterE := ae_markedIter hs hb hs' hb' hν
  have hmem := ae_markedIter_mem hs hb hs' hb' hinv
  filter_upwards [hiterE, hmem, hcov] with ξ hE hm hc hξG σ n
  have hdomain : ∀ (n' : ℤ) (σ' : Bool), markedSideDomain C J O D σ' (markedIter D n' ξ) := by
    intro n' σ'
    have hsig := markedGood_subset_markedSigma P μ C J O Ms Xb D G (hm hξG n')
    have := hEg _ (hE n') (markedIter D n' ξ) rfl hsig.2.1
    cases σ' with
    | true => exact this.1
    | false => exact this.2
  have h0 : markedSideDomain C J O D σ ξ := by
    have := hdomain 0 σ
    rwa [markedIter_zero] at this
  exact markedLimInf_iter_eq h0 (hdomain n σ) fun m k => hc n m σ h0 (hdomain n σ) k

end Almost

end MarkedRecordAux

theorem Route.F848 (hF834 : Stmt.F834) (hF826 : Stmt.F826) (hF809 : Stmt.F809) (hF806 : Stmt.F806)
    (hF805 : Stmt.F805) : Stmt.F848 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have h834 := hF834 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h805 := hF805 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have h806 := hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD
  have h826 := hF826 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG
  have hcov : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ∀ (j n : ℤ) (σ : Bool)
      (h : markedSideDomain C J O D σ ξ) (h' : markedSideDomain C J O D σ (markedIter D j ξ)) (k : ℕ),
      markedSideRay C J O D G σ (markedIter D j ξ) n h' k =
        markedSideRay C J O D G σ ξ (n + j) h k - markedZ D ξ j := by
    filter_upwards [hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM] with
      ξ hξ j n σ h h' k
    exact ((hξ j).2.2.2 n).2.2.2 σ h h' k
  have hlim := MarkedRecordAux.ae_markedLimInf_iter hM h805.1 h805.2.1 h805.2.2.1 h805.2.2.2 h806 hcov h834.2.2
  obtain ⟨E, -, hEg, hEae⟩ := MarkedRecordAux.exists_measurable_env hM h826
  have hEν : ∀ᵐ ξ ∂(markedMeasure P μ J O Ms Xb D M), ξ.ω ∈ E := MarkedRecordAux.ae_markedMeasure_of_ae hEae
  have hEplus : ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ξ.ω ∈ E :=
    MarkedRecordAux.ae_markedPlusMeasure_of_ae_markedMeasure hEν
  filter_upwards [h834.1, hEplus,
    MarkedRecordAux.ae_markedPlusMeasure_of_ae_markedMeasure hlim] with ξ hξG hE hcv
  refine ⟨fun σ z hz => ?_, fun σ n => hcv hξG σ n⟩
  obtain ⟨N₁, h, -⟩ := hz.exists
  have hsig := MarkedRecordAux.markedGood_subset_markedSigma P μ C J O Ms Xb D G hξG
  exact MarkedRecordAux.mem_markedLimInf_of_frequently
    (MarkedRecordAux.isTrapping_of_firstCommon σ ξ h fun m₁ n m₂ h₁ h₂ i j hij hf =>
      hEg ξ.ω hE ξ rfl hsig σ h m₁ n m₂ h₁ h₂ i j hij hf)
    (hz.mono fun N hN => by obtain ⟨_, hN'⟩ := hN; exact hN')

end AhlbergHoffman.A2.PartF
