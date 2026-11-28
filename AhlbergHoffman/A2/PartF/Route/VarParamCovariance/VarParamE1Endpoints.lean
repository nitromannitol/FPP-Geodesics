/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1Excess
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusMonotone

/-!
# Endpoint membership in the divergence sets

Boundary divergence gives the cross-end
memberships; a ray has zero excess along itself.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- The two extreme parameters belong to opposite divergence sets. -/
theorem Route.F729 (hF702 : Stmt.F702) (hF704 : Stmt.F704)
    (hF728 : Stmt.F728) (hF629 : Stmt.F629) (hF630 : Stmt.F630)
    (hF219 : Stmt.F219) : Stmt.F729 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ Xint D hD
  filter_upwards [hF702 P hP hμ hQ hC hJ hO Ms Xint,
    hF704 P hP hμ hQ hC hJ hO Ms Xint,
    hF728 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF629 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF630 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀,
    hF219 P hP hμ hQ hC hJ hO, hD.length]
    with ω h702 h704 h728 h629 h630 h219 hlen
  intro ρ hρ
  have hp : O.Gp ρ ω 0 ∈ rays ω 0 := (h219 ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 0
  have hm : O.Gm ρ ω 0 ∈ rays ω 0 := (h219 ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.2.1 0
  have hpf : O.Gp ρ ω 0 ∈ varFamily C J O ω ρ :=
    Gp_mem_varFamily 0 (by rw [hp.1]; exact hp)
  have hmf : O.Gm ρ ω 0 ∈ varFamily C J O ω ρ :=
    Gm_mem_varFamily 0 (by rw [hm.1]; exact hm)
  have hne : O.Gp ρ ω 0 ≠ O.Gm ρ ω 0 := by
    intro he
    exact (h702 ρ hρ 0).not_endsLE (he ▸ PartD.endsLE_of_coalesce
      (show Coalesce _ _ from ⟨0, 0, fun _ => rfl⟩))
  have hvp : varValue C J O ω ρ (O.Gp ρ ω 0) = ENNReal.ofReal 0 := by
    simpa only [ENNReal.ofReal_zero] using (h704 ρ hρ 0).1
  have hvm : varValue C J O ω ρ (O.Gm ρ ω 0) = ENNReal.ofReal (D.L ω ρ) :=
    (h704 ρ hρ 0).2.trans (hlen ρ hρ).2.symm
  have hzero := h728 ρ hρ _ hpf 0 le_rfl hvp
  have hlast := h728 ρ hρ _ hmf (D.L ω ρ) (hlen ρ hρ).1 hvm
  have hcrossp := h629 0 ρ (hρ.2.2.1 0).left hne hm
  have hcrossm := h630 0 ρ (hρ.2.2.1 0).right hne hp
  have hselfp := AnchoredExcessAux.canonExcessPlus_self hp
  have hselfm : canonExcessMinus O ω 0 ρ (O.Gm ρ ω 0) hm = 0 := by
    rw [canonExcessMinus_eq_iSup_nat]
    simp only [AnchoredExcessAux.rayDefect_on_ray_eq_zero hm, EReal.coe_zero, iSup_const]
  simp only [hp.1] at hzero
  simp only [hm.1] at hlast
  exact ⟨⟨hzero.2.mpr hcrossm, fun h => by
    have he := hzero.1.mp h
    rw [hselfp] at he
    exact (ne_of_lt EReal.zero_lt_top) he⟩,
    ⟨hlast.1.mpr hcrossp, fun h => by
      have he := hlast.2.mp h
      rw [hselfm] at he
      exact (ne_of_lt EReal.zero_lt_top) he⟩⟩

end AhlbergHoffman.A2.PartF
