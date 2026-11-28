/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate

/-!
# Covariance of heavy slopes and horizontal sites

Translate witnesses and use the covariance and measurability of the cone height.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace PalmSystemAux

theorem heavy_translate {μ : PlaneNorm} {J : Chart} {t₀ : ℝ}
    (ω : Config) (x y : Vertex) {ρ : Slope}
    (h : ρ ∈ heavyBigeoSlopes μ J t₀ (latticeShift x ω) y) :
    ρ ∈ heavyBigeoSlopes μ J t₀ ω (y + x) := by
  obtain ⟨hρ, e, he, ht, q, hq, hl, n, hn⟩ := h
  refine ⟨hρ, edgeTranslate x e, ?_, ht, fun i => q i + x, ?_,
    PartA.fixed_busemannLinearTo_shift hl, n, ?_⟩
  · change y + x ∈ Sym2.map (fun v => v + x) (e : Sym2 Vertex)
    exact Sym2.mem_map.mpr ⟨y, he, rfl⟩
  · simpa only [Qbi₀, List.map_nil] using
      DetourCostAux.Qbi_translate ω x y q (J.int μ) [] hq
  · exact congrArg (Sym2.map (fun v => v + x)) hn

theorem heavy_covariant {μ : PlaneNorm} {J : Chart} {t₀ : ℝ}
    (ω : Config) (x y : Vertex) :
    heavyBigeoSlopes μ J t₀ (latticeShift x ω) y =
      heavyBigeoSlopes μ J t₀ ω (y + x) := by
  ext ρ
  constructor
  · exact heavy_translate ω x y
  · intro h
    have hh := heavy_translate (latticeShift x ω) (-x) (y + x)
      (ρ := ρ) (by simpa only [latticeShift_latticeShift, add_neg_cancel,
        latticeShift_zero] using h)
    simpa only [add_neg_cancel_right] using hh

/-- Covariance of the heavy event from covariance of all cone heights. -/
theorem heavyEvent_covariant {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H₀ : ℝ}
    (ω : Config) (x y : Vertex)
    (hc : ∀ u, coneHeight C J (latticeShift x ω) u = coneHeight C J ω (u + x)) :
    latticeShift x ω ∈ heavyEventA μ C J t₀ H₀ y ↔
      ω ∈ heavyEventA μ C J t₀ H₀ (y + x) := by
  simp only [heavyEventA, mem_ofPred_eq, heavy_covariant]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro u hu
    have hm : u - x ∈ boxK 1 y := by
      change (u - x) - y ∈ cubeK 1
      change u - (y + x) ∈ cubeK 1 at hu
      convert hu using 1; abel
    have hh := h.1 (u - x) hm
    simpa only [hc, sub_add_cancel] using hh
  · intro h
    refine ⟨?_, h.2⟩
    intro u hu
    rw [hc]
    apply h.1 (u + x)
    simpa only [boxK, mem_ofPred_eq, add_sub_add_right_eq_sub] using hu

end PalmSystemAux

theorem Route.F500 (hF233 : Stmt.F233) : Stmt.F500 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀
  constructor
  · intro ω x
    simpa only [zero_add] using
      (PalmSystemAux.heavy_covariant (μ := μ) (J := J) (t₀ := t₀) ω x 0)
  ·
    have hc := (hF233 P hP hμ hQ hC hJ).1
    have hs : ∀ᵐ ω ∂P, ∀ x : Vertex, ∀ z : Vertex,
        coneHeight C J (latticeShift x ω) z =
          coneHeight C J (latticeShift z (latticeShift x ω)) 0 := by
      apply ae_all_iff.mpr
      intro x
      have hm : MeasurePreserving (latticeShift x) P P := by
        rw [latticeShift_eq_shift]
        exact hP.ergodic.1.measurePreserving_shift x
      exact hm.quasiMeasurePreserving.ae hc
    filter_upwards [hc, hs] with ω hcω hsω H₀ x
    have hcov : ∀ x u, coneHeight C J (latticeShift x ω) u = coneHeight C J ω (u + x) := by
      intro x u
      rw [hsω x u, hcω (u + x), latticeShift_latticeShift, add_comm x u]
    have hA : ∀ x y, latticeShift x ω ∈ heavyEventA μ C J t₀ H₀ y ↔
        ω ∈ heavyEventA μ C J t₀ H₀ (y + x) :=
      fun x y => PalmSystemAux.heavyEvent_covariant ω x y (hcov x)
    refine ⟨by simpa only [zero_add] using (hA x 0).symm, ?_⟩
    intro ρ
    ext y
    constructor
    · rintro ⟨hl, ha, hρ⟩
      refine ⟨y - x, ⟨by simpa only [sub_zero] using hl, ?_, ?_⟩, sub_add_cancel y x⟩
      · exact (hA x (y - x)).mpr (by simpa only [sub_add_cancel] using ha)
      · rw [PalmSystemAux.heavy_covariant, sub_add_cancel]
        exact hρ
    · rintro ⟨z, ⟨hl, ha, hρ⟩, rfl⟩
      refine ⟨by simpa only [add_sub_cancel_right, sub_zero] using hl, (hA x z).mp ha, ?_⟩
      rw [PalmSystemAux.heavy_covariant] at hρ
      exact hρ

end AhlbergHoffman.A2.PartF
