/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.VarParamE1
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.ExcessSupEqLim

/-!
# Marked divergence and canonical excess

The monotone defect limit is infinite exactly
when the real excess diverges. Coalescence transfers the root test.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamCovarianceAux

/-- At the root, the ray Busemann value equals any Busemann cocycle. -/
theorem rayBusemann_eq_cocycle {ω : Config} {g : Ray} {b : Cocycle}
    (hg : g ∈ rays ω (g 0)) (hb : IsBusemann ω g b) (z : Vertex) :
    PartE.rayBusemann ω g (g 0) z hg = b (g 0) z :=
  tendsto_nhds_unique (PartE.tendsto_rayBusemann hg) (hb (g 0) z)

/-- Calibration and coalescence turn an infinite defect supremum into all-root divergence. -/
theorem forall_diverges_iff_iSup_eq_top {ω : Config} {g : Ray} {H : Vertex → Ray}
    {B b : Cocycle} (hg : g ∈ rays ω (g 0)) (hb : IsBusemann ω g b)
    (hc : GloballyCoalescent H) (hH : H (g 0) ∈ rays ω (g 0))
    (hB : IsCocycle B) (ht : TightFor ω B (H (g 0))) :
    (∀ x, divergesAlong (H x) (fun w => B x w - b x w)) ↔
      (⨆ n : ℕ, (rayDefect ω g (g 0) (H (g 0) n) hg : EReal)) = ⊤ := by
  have hl := (AnchoredExcessAux.defect_limit hH hg hB ht).2
  simp_rw [rayBusemann_eq_cocycle hg hb] at hl
  constructor
  · intro hd
    exact tendsto_nhds_unique hl (EReal.tendsto_coe_atTop.comp (hd (g 0)))
  · intro he x
    rw [he] at hl
    have hd := EReal.tendsto_coe_nhds_top_iff.mp hl
    exact divergesAlong_of_coalesce (hc x (g 0)) hB (R418.isBusemann_add hb) x (g 0) hd

end VarParamCovarianceAux

/-- Infinite canonical excess characterizes divergence at the corresponding parameter. -/
theorem Route.F728 (hF701 : Stmt.F701) (hF707 : Stmt.F707)
    (hF727 : Stmt.F727) (hF219 : Stmt.F219) : Stmt.F728 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD
  filter_upwards [hF701 P hP hμ hQ hC hJ hO Ms Xint,
    hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hF727 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF219 P hP hμ hQ hC hJ hO, hD.at_family, hD.length]
    with ω h701 h707 h727 h219 hat hlen
  intro ρ hρ g hg t ht hval
  have hn : t ∈ varNodes C J O ω ρ := subset_closure ⟨ht, g, hg, hval⟩
  have hL : D.L ω ρ = (varLength C J O ω ρ).toReal := by
    rw [← (hlen ρ hρ).2, ENNReal.toReal_ofReal (hlen ρ hρ).1]
  have hdom : t ∈ Icc 0 (D.L ω ρ) := hL ▸ (h707 ρ hρ).2.1 hn
  have hb : IsBusemann ω g (D.b ω ρ t) := by
    rw [hat ρ hρ g hg t hdom hval]
    exact isBusemann_rayCocycle hg.1
  have hp := h219 ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)
  have hm := h219 ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ρ ω, O.Bm ρ ω) (by simp)
  constructor
  · rw [(h727 ρ hρ t hn).1, canonExcessPlus_eq_iSup_nat]
    exact VarParamCovarianceAux.forall_diverges_iff_iSup_eq_top hg.1 hb
      (h701 ρ hρ).1 (hp.2.2.1 (g 0)) hp.1 (hp.2.2.2.1 (g 0))
  · rw [(h727 ρ hρ t hn).2, canonExcessMinus_eq_iSup_nat]
    exact VarParamCovarianceAux.forall_diverges_iff_iSup_eq_top hg.1 hb
      (h701 ρ hρ).2.1 (hm.2.2.1 (g 0)) hm.1 (hm.2.2.2.1 (g 0))

end AhlbergHoffman.A2.PartF
