/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCoalescence
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarDictionary
public import AhlbergHoffman.A2.PartE.Infra.TrajectoryLine
public import AhlbergHoffman.A2.Core.Metric

/-!
# The trajectories of the marked graph are simple tight rays; the forward end of `L_*^σ`

* `Route.F870`: for `ξ ∈ Σ_var` over a metric environment, the trajectory `γ_{ρ,u_σ}(x; ω)` is `b_{ρ,u_σ}`-tight
  (tightness of the graph rays at `u_σ ∈ K_ρ`), calibrated by the additive dominated cocycle `b_{ρ,u_σ}`
  (`PartA.mem_rays_of_isTightSuccessor`) and injective because the weights are positive.
* `Route.F854`: part (a) is the previous statement; for part (b), `v ∈ Λ_*^σ` lies on `g_{-N}^σ` for all large `N`, so the forward ray
  from `v` is the tail of `g_{-N}^σ` (compatibility, `markedRay_add`), and it coalesces with every `g_n^σ` since the
  `g_n^σ` all coalesce.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F870 (hF747 : Stmt.F747) (hF711 : Stmt.F711) : Stmt.F870 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms _ _ H₀ _ _ X _ R _ Q₀ _ Xb _ D hD G hG
  filter_upwards [A2.ae_isMetricConfig P hP, hF747 P hP hμ hQ hC hJ hO Ms Xb D hD G hG 0,
    hF711 P hP hμ hQ hC hJ hO Ms Xb D hD] with ω hmet h747 h711
  intro ξ hξω hξ σ h x
  subst hξω
  obtain ⟨hu1, hu2⟩ := MarkedRecordAux.markedSideTime_mem (C := C) (J := J) (O := O) (D := D) σ ξ h
  have hρ : ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω := hξ.2.1
  obtain ⟨-, htight⟩ := (h747 ξ.ρ hρ _ hu1 x).2.1
  have hI := h711 ξ.ρ hρ _ hu2
  have hstep : ∀ k : ℕ, IsTightSuccessor ξ.ω (D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h))
      (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x k)
      (markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x (k + 1)) :=
    fun k => PartE.isTightSuccessor_of_tightFor htight k
  have hray := PartA.mem_rays_of_isTightSuccessor hI.1 hI.2.1 hstep
  exact ⟨hstep, fun m => (hray.2 0 m (Nat.zero_le m)).symm,
    R418.isRay_injective_of_pos hmet.1 hray.1.2⟩

theorem Route.F854 (hF870 : Stmt.F870) (hF827 : Stmt.F827) : Stmt.F854 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  refine ⟨hF870 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG, ?_⟩
  filter_upwards [hF827 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM] with
    ξ hξ σ h v hv
  exact ⟨MarkedRecordAux.markedLimInf_tail σ ξ h hv,
    fun n => MarkedRecordAux.markedLimInf_coalesce σ ξ h (hξ σ h) hv n⟩

end AhlbergHoffman.A2.PartF
