/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.ExcessSupEqLim
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.MinMax
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartE.Infra.Excess.Divergence

/-!
# Divergence from the reference slope

Separation of contact arcs gives a positive linear
lower bound, and Busemann sublinearity makes both errors negligible.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace AnchoredExcessAux

theorem linear_difference_diverges {ω : Config} (hω : IsMetricConfig ω) {μ : PlaneNorm}
    {a b : Slope} {x : Vertex} {g : Ray} (hg : g ∈ rays ω x)
    (ha : BusemannLinearTo ω g a) {B : Vertex → Vertex → ℝ}
    (hB : IsCocycle B)
    (hlB : Tendsto (fun z : Vertex => |B 0 z - b (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    (hdir : dir g ⊆ contactArc μ a) (hs : IsSupporting μ a)
    (hpos : ∀ u ∈ contactArc μ a, 0 < (a - b) u) :
    Tendsto (fun n => (passageTime ω x (g n) : ℝ) - B x (g n)) atTop atTop := by
  obtain ⟨A, hA, hlA⟩ := ha
  have hesc := R418.Deductions.tendsto_cofinite_of_isRay hω.1 hg.2
  have hdirected := R418.Deductions.isDirectedIn_of_dir_subset hesc hdir
  obtain ⟨c, hc, hlin⟩ := PartE.exists_linear_lower_bound_of_directed
    (Convex.isCompact_contactArc a) (Convex.IsSupporting.contactArc_nonempty hs) hdirected (a - b) hpos
  have hnorm : Tendsto (fun n => ‖toPlane (g n)‖) atTop atTop :=
    R418.tendsto_norm_toPlane_cofinite.comp hesc
  have herrors : ∀ᶠ n in atTop,
      |A 0 (g n) - a (toPlane (g n))| / ‖toPlane (g n)‖ +
      |B 0 (g n) - b (toPlane (g n))| / ‖toPlane (g n)‖ < c / 2 := by
    have ht := (hlA.comp hesc).add (hlB.comp hesc)
    rw [add_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hc))
  have hco : ∀ {D : Vertex → Vertex → ℝ}, IsCocycle D → ∀ y z, D y z = D 0 z - D 0 y := by
    intro D hD y z
    linarith only [hD 0 y z]
  have hcA := hco (isCocycle_of_isBusemann hA)
  have hcB := hco hB
  have hlow : Tendsto (fun n => c / 2 * ‖toPlane (g n)‖ - (A 0 x - B 0 x)) atTop atTop :=
    by
      simpa only [sub_eq_add_neg] using
        (hnorm.const_mul_atTop (half_pos hc)).atTop_add
          (tendsto_const_nhds (x := -(A 0 x - B 0 x)))
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [herrors, hlin, hnorm.eventually_gt_atTop 0] with n herr hlin hn
  rw [← add_div, div_lt_iff₀ hn] at herr
  have hcal := R418.isBusemann_calibration hA hg.2 (Nat.zero_le n)
  rw [hg.1] at hcal
  rw [← hcal, hcA x (g n), hcB x (g n)]
  have heA := neg_abs_le (A 0 (g n) - a (toPlane (g n)))
  have heB := le_abs_self (B 0 (g n) - b (toPlane (g n)))
  change c * ‖toPlane (g n)‖ ≤ a (toPlane (g n)) - b (toPlane (g n)) at hlin
  linarith only [herr, hlin, heA, heB]

end AnchoredExcessAux

 theorem Route.F621 (hF219 : Stmt.F219) (hF220 : Stmt.F220) (hF208 : Stmt.F208) : Stmt.F621 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  obtain ⟨heQ, hsep⟩ := hF208 P hP hμ hQ hJ.isChartArc
  have heC := hC J.rStar (hQ.1 heQ)
  have heS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ heC.1
  filter_upwards [hF219 P hP hμ hQ hC hJ hO, hF220 P hP hμ hQ hC hJ hO,
    heC.2, heC.1.2, hμ, ae_isMetricConfig P hP]
    with ω h219 h220 heB heLin hshape hmetric
  intro ρ hρ hρJ x
  have hρD := smoothSlopes_subset μ (slopeSet P) Q hρ
  have hρS := PartA.isSupporting_of_isCanonicalFamily P hP μ hμ (hC ρ hρD).1
  have hpos : ∀ u ∈ contactArc μ ρ, 0 < (ρ - J.rStar) u := by
    intro u hu
    have hle := Convex.IsSupporting.le μ.2 heS u
    change J.rStar u ≤ μ.1 u at hle
    have hne : J.rStar u ≠ μ.1 u := by
      intro heq
      have hmem : u ∈ contactArc μ J.rStar := ⟨hu.1, heq.symm⟩
      have hh := (hsep ρ (J.int_subset_arc μ hρJ) u hmem u hu).1
      have hu0 : u ≠ 0 := by
        intro hz
        simpa only [hz, norm_zero, zero_ne_one] using hu.1
      rw [InnerProductGeometry.angle_self hu0] at hh
      linarith only [hh, Real.pi_pos]
    change 0 < ρ u - J.rStar u
    rw [← hu.2]
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have prove_side : ∀ (g : Ray) (b : Vertex → Vertex → ℝ),
      g ∈ labelRays ω x ρ → IsCocycle b → TightFor ω b g →
      Tendsto (fun n => b x (g n) - C.B J.rStar ω x (g n)) atTop atTop := by
    intro g b hg hb ht
    have hdir := (R418.rayb_supporting_direction ω μ hshape hg.1.2
      (R418.isRay_injective_of_pos hmetric.1 hg.1.2) hg.2).2
    have hlin : Tendsto (fun z : Vertex => |C.B J.rStar ω 0 z - J.rStar (toPlane z)| / ‖toPlane z‖)
        cofinite (𝓝 0) := by
      obtain ⟨B, hB, hlin⟩ := heLin
      have heq := R418.isBusemann_unique hB (heB 0)
      simpa only [heq] using hlin
    have hd := AnchoredExcessAux.linear_difference_diverges hmetric hg.1 hg.2
      (isCocycle_of_isBusemann (heB x)) hlin hdir hρS hpos
    simpa only [AnchoredExcessAux.calibrated_value hg.1 hb ht] using hd
  have hp := h219 ρ ⟨hρD, hρJ⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)
  have hm := h219 ρ ⟨hρD, hρJ⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)
  exact ⟨prove_side _ _ (h220 ρ ⟨hρD, hρJ⟩ x).1.1 hp.1 (hp.2.2.2.1 x),
    prove_side _ _ (h220 ρ ⟨hρD, hρJ⟩ x).2.1 hm.1 (hm.2.2.2.1 x)⟩

end AhlbergHoffman.A2.PartF
