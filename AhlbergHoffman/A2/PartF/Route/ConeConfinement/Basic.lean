/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement

/-!
# Covariance and measurability of the cone height

Rewrite the suprema over ranges as countable suprema over
ray indices, and use the measurable and covariant canonical families.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeConfinementAux

theorem neg_mem_slopeNet {D Q : Set Slope} (hQ : IsSlopeNet D Q)
    {r : Slope} (hr : r ∈ Q) : -r ∈ Q := by
  obtain ⟨r₁, hr₁, h₁⟩ := (hQ.2.2.2.2 r hr).1
  obtain ⟨r₂, hr₂, h₂⟩ := (hQ.2.2.2.2 r₁ hr₁).1
  have he : r₂ = -r := by
    ext x
    rw [h₂, h₁]
    have hrot : planeRot (planeRot x) = -x := by
      ext i
      fin_cases i <;> simp [planeRot]
    simp [hrot]
  exact he ▸ hr₂

theorem coneHeight_eq_sup (C : Canon) (J : Chart) (ω : Config) (z : Vertex) :
    coneHeight C J ω z =
      max (max (⨆ k, ((sJ * |((C.G J.ρl ω z k).1 : ℝ) - z.1| -
          (((C.G J.ρl ω z k).2 : ℝ) - z.2) : ℝ) : EReal))
        (⨆ k, ((sJ * |((C.G J.ρr ω z k).1 : ℝ) - z.1| -
          (((C.G J.ρr ω z k).2 : ℝ) - z.2) : ℝ) : EReal)))
      (max (⨆ k, ((sJ * |((C.G (-J.ρl) ω z k).1 : ℝ) - z.1| +
          (((C.G (-J.ρl) ω z k).2 : ℝ) - z.2) : ℝ) : EReal))
        (⨆ k, ((sJ * |((C.G (-J.ρr) ω z k).1 : ℝ) - z.1| +
          (((C.G (-J.ρr) ω z k).2 : ℝ) - z.2) : ℝ) : EReal))) := by
  unfold coneHeight
  rw [iSup_union, iSup_union]
  simp only [iSup_range]

theorem measurable_coneHeight {C : Canon} {J : Chart}
    (hm : ∀ r ∈ ({J.ρl, J.ρr, -J.ρl, -J.ρr} : Set Slope), Measurable (C.G r))
    (z : Vertex) : Measurable fun ω => coneHeight C J ω z := by
  have hg (r : Slope) (hr : r ∈ ({J.ρl, J.ρr, -J.ρl, -J.ρr} : Set Slope)) (k : ℕ) :
      Measurable fun ω => C.G r ω z k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply z).comp (hm r hr))
  simp_rw [coneHeight_eq_sup]
  fun_prop (disch := simp_all)

end ConeConfinementAux

theorem Route.F233 : Stmt.F233 := by
  intro P _ _ μ _ Q hQ C hC J hJ
  have hl := hQ.1 hJ.1
  have hr := hQ.1 hJ.2.1
  have hnl := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.1)
  have hnr := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.2.1)
  have gl := (hC _ hl).1.1
  have gr := (hC _ hr).1.1
  have gnl := (hC _ hnl).1.1
  have gnr := (hC _ hnr).1.1
  constructor
  · filter_upwards [gl.2.2.1, gr.2.2.1, gnl.2.2.1, gnr.2.2.1] with ω h₁ h₂ h₃ h₄ z
    simp only [ConeConfinementAux.coneHeight_eq_sup, h₁ 0 z, h₂ 0 z, h₃ 0 z, h₄ 0 z,
      zero_add, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Prod.fst_zero, Prod.snd_zero,
      Int.cast_zero, sub_zero]
  · apply ConeConfinementAux.measurable_coneHeight
    intro r h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact gl.1
    · exact gr.1
    · exact gnl.1
    · exact gnr.1

end AhlbergHoffman.A2.PartF
