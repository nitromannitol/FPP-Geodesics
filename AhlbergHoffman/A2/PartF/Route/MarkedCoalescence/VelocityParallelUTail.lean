/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.VelocityParallelUPocket
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux

/-!
# The tail of the cut ray lies in `U_0`

The proof follows that of `PartE.ae_tail_Gm_isLeftOf_route`. The cut ray
`c = G_{r⋆}(x̃_0^-)` is a geodesic ray with `Dir(c) ⊆ S_{r⋆}`, which does not contain the contact direction `u_ρ`
(`S_{r⋆}` is at angular distance at least `70°` from `S_ρ`). The vertices `x̃_{-k}^-` (velocity `-c u_ρ`)
give a path to infinity avoiding `u_ρ` that is eventually on the left of `Λ_0`, hence so is every path
to infinity avoiding `u_ρ`, in particular `c` (`PartE.endsOrder_eventually_isLeftOf`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

/-- A smooth slope has a single contact direction. -/
theorem exists_isSmoothDir_of_smooth {μ : PlaneNorm} {D Q : Set Slope} {ρ : Slope} (hs : IsSupporting μ ρ)
    (hρ : ρ ∈ smoothSlopes μ D Q) : ∃ u : Plane, IsSmoothDir μ ρ u := by
  obtain ⟨u, hu⟩ := Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hs
  have hsub : (contactArc μ ρ).Subsingleton := by
    apply Set.not_nontrivial_iff.mp
    intro h
    exact hρ.2 (Or.inl (Or.inl ⟨hρ.1, h⟩))
  exact ⟨u, hsub.eq_singleton_of_mem hu⟩

end MarkedCoalescenceAux

theorem Route.F832 (hF829 : Stmt.F829) (hF828 : Stmt.F828) (hF747 : Stmt.F747) (hF711 : Stmt.F711)
    (hF744 : Stmt.F744) (hF801 : Stmt.F801) (hF802 : Stmt.F802) (hF810 : Stmt.F810)
    (hF811 : Stmt.F811) (hF530 : Stmt.F530) (hF208 : Stmt.F208) : Stmt.F832 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD
    G hG M hM
  have h801 := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hac := MarkedCoalescenceAux.env_absolutelyContinuous_of_le
    (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  obtain ⟨V, hVae, -, hVv, -, -⟩ := hF810 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb
    hD hM
  have h811 := hF811 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have hvel := MarkedCoalescenceAux.ae_markedPlus_velocity h801 hVae hVv h811
  have tdata := MarkedCoalescenceAux.ae_markedPlus_of_ae_env h801 hac
    (MarkedCoalescenceAux.ae_marked_pocket_data hF828 hF747 hF711 hF744 P hP hμ hQ hC hJ hO hc A₀ Ms hMs
      hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  have t829 := MarkedCoalescenceAux.ae_markedPlus_of_ae_env h801 hac
    (hF829 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  have t828 := MarkedCoalescenceAux.ae_markedPlus_of_ae_env h801 hac
    (hF828 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG)
  -- the slope `ρ` is smooth and in the chart arc
  have hsm : ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      (∃ u : Plane, IsSmoothDir μ ξ.ρ u) ∧ ξ.ρ ∈ J.arc μ := by
    filter_upwards [hF530 P hP hμ hQ hC hJ hO] with ω h ξ hω hξ
    subst hω
    have hρ := hξ.2.1.1
    have hρint : ξ.ρ ∈ J.int μ := hρ.2.1
    exact ⟨MarkedCoalescenceAux.exists_isSmoothDir_of_smooth hρint.1 (h hρ).1.1.1,
      ⟨hρint.1, Or.inr (Or.inr hρint.2)⟩⟩
  have tsm := MarkedCoalescenceAux.ae_markedPlus_of_ae_env h801 hac hsm
  -- the cut ray
  have hrQ : J.rStar ∈ Q := (hF208 P hP hμ hQ hJ.isChartArc).1
  have hsep := (hF208 P hP hμ hQ hJ.isChartArc).2
  have hCr := (hC J.rStar (hQ.1 hrQ)).1
  have hcut : ∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xb D →
      IsMetricConfig ξ.ω ∧ ∀ x : Vertex, C.G J.rStar ξ.ω x ∈ rays ξ.ω x ∧
        dir (C.G J.rStar ξ.ω x) ⊆ contactArc μ J.rStar := by
    filter_upwards [ae_isMetricConfig P hP, (hC J.rStar (hQ.1 hrQ)).1.1.2.1,
      PartA.ae_dir_subset_contactArc P hP μ hμ hCr] with ω hmet h1 h2 ξ hω _
    subst hω
    exact ⟨hmet, fun x => ⟨h1 x, h2 x⟩⟩
  have tcut := MarkedCoalescenceAux.ae_markedPlus_of_ae_env h801 hac hcut
  filter_upwards [hvel, tdata, t829, t828, tsm, tcut] with ξ hv hd h829ξ h828ξ hsmξ hcutξ
  intro hl hu Λ hΛ
  obtain ⟨⟨u, hu'⟩, harc⟩ := hsmξ
  obtain ⟨hgp, hgm, hadj, hdisj, hunit, hupos, hdp, hdm⟩ := hd hl hu 0 u hu'
  obtain ⟨c, hc0, hvc⟩ := hv.2 u hu' hupos
  obtain ⟨hz, hzu⟩ := MarkedCoalescenceAux.ref_path_data (x := fun n : ℕ => markedXMinus D ξ (-(n : ℤ)))
    hunit hc0 hvc.2
  have hline := ((h828ξ hl hu).2.2 0 Λ hΛ).1
  have hnr : ∀ᶠ k : ℕ in atTop, ¬ Planar.IsRightOf Λ (markedXMinus D ξ (-(k : ℤ))) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact ((h829ξ hl hu 0 (-(k : ℤ)) Λ hΛ).2.2 (by omega)).1
  have hzl := MarkedCoalescenceAux.pocket_eventually_left_of_notRight hline hΛ hdp hdm hz hzu hnr
  obtain ⟨hmet, hcc⟩ := hcutξ
  obtain ⟨hray, hdirc⟩ := hcc (markedXMinus D ξ 0)
  have hcof : Tendsto (C.G J.rStar ξ.ω (markedXMinus D ξ 0)) atTop cofinite :=
    (Glue.isRay_planar hmet.1 hray.2).tendsto_cofinite
  have hcu : u ∉ dir (C.G J.rStar ξ.ω (markedXMinus D ξ 0)) := by
    intro h
    have hmem : u ∈ contactArc μ ξ.ρ := by rw [hu']; rfl
    have h0 : u ≠ 0 := by
      rintro rfl
      simp at hunit
    have h1 := (hsep ξ.ρ harc u (hdirc h) u hmem).1
    rw [InnerProductGeometry.angle_self h0] at h1
    linarith [Real.pi_pos]
  exact MarkedCoalescenceAux.pocket_eventually_left hgp hgm hadj hdisj hΛ hunit hdp hdm hz hzu hzl hcof hcu

end AhlbergHoffman.A2.PartF
