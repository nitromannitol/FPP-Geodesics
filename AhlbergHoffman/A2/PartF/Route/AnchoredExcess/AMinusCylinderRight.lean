/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusReflection

/-!
# Right-anchored cylinder divergence

Apply the left-anchored cylinder divergence to the reflected data, with the anchoring transported
by the reflection.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux TwoSidedAux AnchoredExcessAux

theorem Route.F632 (hF631 : Stmt.F631) (hF602 : Stmt.F602) (hF603 : Stmt.F603) : Stmt.F632 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
  have hHv : ∀ x : Vertex, gridHRefl x = (-x.1, x.2) := gridHRefl_apply
  have hHr : ∀ g n, horizontalRay g n = gridHRefl (g n) := fun _ _ => rfl
  have hHc : ∀ ω, PartA.configMap gridHRefl ω = reflectConfig (rotateConfig (rotateConfig ω)) :=
    fun ω => (reflectConfig_rotateConfig_rotateConfig ω).symm
  have hHs : ∀ ρ u, horizontalSlope ρ u = ρ (planeRefl (planeRot (planeRot u))) := fun _ _ => rfl
  obtain ⟨J', C', O', hJl, hJr, _, _, hp, hm, hbp, hbm, _, _, _, _, hJ', hC', hO'⟩ :=
    hF602 P hP hμ hQ hC hJ hO gridHRefl hHv horizontalRay hHr
      (PartA.configMap gridHRefl) hHc horizontalSlope hHs
  have hmp := measurePreserving_configMap_gridHRefl hP
  have hcutD := hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ'.1)
  have hcutFamily := (hC' J'.rStar hcutD).1
  have hcutSupport := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ hcutFamily
  have hout := reference_not_mem_chart hP hμ hJ' hcutSupport
  have hlabel : ∀ᵐ ω ∂P, ∀ x, C'.G J'.rStar ω x ∈ labelRays ω x J'.rStar := by
    filter_upwards [hcutFamily.1.2.1, PartA.ae_busemannLinearTo_all_roots hcutFamily]
      with ω hr hl x
    exact ⟨hr x, hl x⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae
      (hF631 P hP hμ hQ hC' hJ' hO' hc A₀ Ms hMs hA₀),
    hF603 P hP hμ hQ hC hJ hO gridHRefl hHv horizontalRay hHr
      (PartA.configMap gridHRefl) hHc horizontalSlope hHs J' O' hJl hJr hp hm hbp hbm Ms,
    hmp.quasiMeasurePreserving.ae hlabel] with ω hdiv hanchor hcut
  intro x ρ ha P₁ hAdm
  have ha' := (hanchor x ρ).mp ha
  have hp' : O'.Gp (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) =
      horizontalRay (O.Gm ρ ω x) := by
    simpa only [horizontalSlope_involutive, configMap_gridHRefl_gridHRefl, gridHRefl_gridHRefl]
      using hp (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x)
  have hm' : O'.Gm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x) =
      horizontalRay (O.Gp ρ ω x) := by
    simpa only [horizontalSlope_involutive, configMap_gridHRefl_gridHRefl, gridHRefl_gridHRefl]
      using hm (horizontalSlope ρ) (PartA.configMap gridHRefl ω) (gridHRefl x)
  have hne : J'.rStar ≠ horizontalSlope ρ := fun he =>
    hout (he ▸ Chart.int_subset_arc μ J' ha'.2.1)
  have hAdm' := admissibleCyl_reflect hp' hm' (hcut (gridHRefl x)) hne hAdm
  have htop := hdiv (gridHRefl x) (horizontalSlope ρ) ha' (P₁.map gridHRefl) hAdm'
  apply top_unique
  rw [← htop]
  refine iSup_le fun g => iSup_le fun hg => ?_
  have hg' : horizontalRay g ∈ PartD.cyl ω x P₁ :=
    (cyl_reflect_iff ω x P₁ (horizontalRay g)).mp (by rw [horizontalRay_involutive]; exact hg)
  refine le_iSup_of_le (horizontalRay g) (le_iSup_of_le hg' ?_)
  have heq := canonExcess_reflect hp' (horizontalRay g) hg'.1
  simpa only [horizontalRay_involutive] using heq.le

end AhlbergHoffman.A2.PartF
