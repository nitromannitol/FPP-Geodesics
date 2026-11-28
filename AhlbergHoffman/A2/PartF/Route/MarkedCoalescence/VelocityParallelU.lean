/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.VelocityParallelUPocket

/-!
# The pocket is thin at infinity

The proof follows that of `PartE.ae_pocketVertices_thin_route`. `P_+`-almost
surely the velocity of the crossing sequence is a positive multiple of the upward contact direction `u_ρ`,
so the vertices `x̃_{-k}^-` run to infinity in the direction `-u_ρ`, and they are not on the right of `Λ_m`. The
rays `g_m^±` are simple, disjoint, with the single direction `u_ρ` (the data lemma `ae_marked_pocket_data`), so a path to infinity avoiding `u_ρ` that is on the left of `Λ_m` once forces every vertex of the
right of `Λ_m`, far from the origin, into every cone around `u_ρ` (`PartE.endsOrder_thin_of_ref`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F831 (hF811 : Stmt.F811) (hF810 : Stmt.F810) (hF829 : Stmt.F829) (hF828 : Stmt.F828)
    (hF747 : Stmt.F747) (hF711 : Stmt.F711) (hF744 : Stmt.F744) (hF801 : Stmt.F801)
    (hF802 : Stmt.F802) : Stmt.F831 := by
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
  filter_upwards [hvel, tdata, t829, t828] with ξ hv hd h829ξ h828ξ
  intro hl hu u hu' m Λ hΛ ε hε
  obtain ⟨hgp, hgm, hadj, hdisj, hunit, hupos, hdp, hdm⟩ := hd hl hu m u hu'
  obtain ⟨c, hc0, hvc⟩ := hv.2 u hu' hupos
  obtain ⟨hz, hzu⟩ := MarkedCoalescenceAux.ref_path_data (x := fun n : ℕ => markedXMinus D ξ (-(n : ℤ)))
    hunit hc0 hvc.2
  have hline := ((h828ξ hl hu).2.2 m Λ hΛ).1
  have hnr : ∀ᶠ k : ℕ in atTop, ¬ Planar.IsRightOf Λ (markedXMinus D ξ (-(k : ℤ))) := by
    filter_upwards [eventually_gt_atTop (-m).toNat] with k hk
    exact ((h829ξ hl hu m (-(k : ℤ)) Λ hΛ).2.2 (by omega)).1
  have hzl := MarkedCoalescenceAux.pocket_eventually_left_of_notRight hline hΛ hdp hdm hz hzu hnr
  exact MarkedCoalescenceAux.pocket_thin_of_ref hgp hgm hadj hdisj hΛ hunit hdp hdm hz hzu hzl ε hε

end AhlbergHoffman.A2.PartF
