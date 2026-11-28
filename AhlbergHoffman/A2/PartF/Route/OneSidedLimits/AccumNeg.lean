/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.AccumLabels
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.AccumBins
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain
public import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness
public import AhlbergHoffman.A2.PartE.Route.RayArcs

/-!
# The label characterization on the negative chart arc

Labels place a ray in the circular interval between
canonical endpoints. Fixed-slope uniqueness handles the endpoints. The canonical cut-order chain
identifies this circular interval with the interval in the cut order, and
the strict monotonicity of the horizontal chart identifies the slope interval with the closed chart bin.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartA

namespace OneSidedLimitsAux

theorem label_cyclic_interval_iff {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    {C : Canon} {ω : Config} {x : Vertex} {g : Ray} {a b ρ : Slope}
    (ha : IsSupporting μ a) (hb : IsSupporting μ b) (hρ : IsSupporting μ ρ)
    (haQ : a ∈ Q) (hbQ : b ∈ Q) (hab : a ≠ b)
    (hg : g ∈ rays ω x) (hlabel : IsLabel (slopeSet P) Q C.G ω g ρ)
    (hlin : BusemannLinearTo ω g ρ)
    (halin : BusemannLinearTo ω (C.G a ω x) a)
    (hblin : BusemannLinearTo ω (C.G b ω x) b)
    (hunique : ∀ r ∈ Q, ∀ g ∈ rays ω x, BusemannLinearTo ω g r → g = C.G r ω x) :
    (Coalesce g (C.G a ω x) ∨ Coalesce g (C.G b ω x) ∨
      EndsCCW (C.G a ω x) g (C.G b ω x)) ↔
      (ρ = a ∨ ρ = b ∨ SlopeCCW a ρ b) := by
  constructor
  · intro h
    by_cases hρa : ρ = a
    · exact Or.inl hρa
    by_cases hρb : ρ = b
    · exact Or.inr (Or.inl hρb)
    rcases PartC.Barrier.slopeCCW_or_swap ha hρ hb (Ne.symm hρa) hρb hab with ho | ho
    · exact Or.inr (Or.inr ho)
    have hcomp := hlabel.2 b hbQ a haQ ho.rotate
    rw [hg.1] at hcomp
    rcases h with h | h | h
    · exact False.elim (hρa (slope_eq_of_busemannLinearTo_coalesce hlin halin h))
    · exact False.elim (hρb (slope_eq_of_busemannLinearTo_coalesce hlin hblin h))
    · exact False.elim (h.not_swap hcomp.rotate.rotate)
  · rintro (rfl | rfl | ho)
    · rw [hunique ρ haQ g hg hlin]
      exact Or.inl (PartE.rayArcs_coalesce_refl _)
    · rw [hunique ρ hbQ g hg hlin]
      exact Or.inr (Or.inl (PartE.rayArcs_coalesce_refl _))
    · have h := hlabel.2 a haQ b hbQ ho
      rw [hg.1] at h
      exact Or.inr (Or.inr h)

end OneSidedLimitsAux

theorem Route.F212 (hF210 : Stmt.F210) (hF230 : Stmt.F230) : Stmt.F212 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hcan : ∀ q ∈ Q, IsCanonicalFamily P (C.G q) q := fun q hq => (hC q (hQ.1 hq)).1
  filter_upwards [hF210 P hP hμ hQ hC hJ,
    OneSidedLimitsAux.ae_every_ray_label P hP hQ ⟨J.ρl, hJ.1⟩ hC,
    fixed_slope_uniqueness P hP Q hQ.2.1 C.G hcan,
    NonCoalescenceAux.ae_canon_net hQ hC] with ω hchain hlabels huniq hnet
  intro x α hα β hβ hαβ g hg
  have hnegβ := NonCoalescenceAux.neg_mem_net hQ hβ.1
  have hnegα := NonCoalescenceAux.neg_mem_net hQ hα.1
  have hne : -β ≠ -α := by
    intro he
    have he' : α = β := (neg_injective he).symm
    exact (ne_of_lt hαβ) (congrArg Chart.r he')
  have horder := (hchain x α hα β hβ hαβ).2.2.2.2.2.2.1
  have harc := PartE.rayArcs_endsLE_interval_iff (k := g) (PartD.EndsLT.endsLE horder)
  obtain ⟨ρ, hlabel, hlin⟩ := hlabels x g hg
  have hρs : IsSupporting μ ρ := by
    obtain ⟨G, hG⟩ := hlabel.1
    exact isSupporting_of_isCanonicalFamily P hP μ hμ hG
  have hcyc := OneSidedLimitsAux.label_cyclic_interval_iff
    (PartC.Barrier.isSupporting_neg hβ.2.1) (PartC.Barrier.isSupporting_neg hα.2.1)
    hρs hnegβ hnegα hne hg hlabel hlin ((hnet _ hnegβ).2 x) ((hnet _ hnegα).2 x)
    (fun r hr g hg hlin => huniq r hr x g hg hlin)
  have hbin := OneSidedLimitsAux.neg_mem_closedBin_iff_cyclic hF230
    hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2 hα.2 hβ.2 hαβ hρs
  constructor
  · intro h
    exact ⟨ρ, hlabel.1, hbin.mpr (hcyc.mp (harc.mp h)), hlin⟩
  · rintro ⟨σ, -, hσbin, hσlin⟩
    have he : σ = ρ := busemannLinearTo_unique hσlin hlin
    rw [he] at hσbin
    exact harc.mpr (hcyc.mpr (hbin.mp hσbin))

end AhlbergHoffman.A2.PartF
