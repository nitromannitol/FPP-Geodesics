/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpFlux.PoincareOscillationCompact

/-! # Approximating a jump by short canonical increments -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF.JumpFluxAux
open PartB.CornerFlux OneSidedLimitsAux

theorem jump_le_shortPairSup {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope}
    {J : Chart} {C : Canon} {O : OneSided} {ω : Config} {ρ : Slope} {x y : Vertex} {a b B : ℝ}
    (ha : a < Chart.r ρ) (hb : Chart.r ρ < b)
    (hac : ρ ∈ accLeft μ (slopeSet P) Q J ∩ accRight μ (slopeSet P) Q J)
    (hp : Tendsto (fun q => C.B q ω x y) (rightFilter μ Q J ρ) (𝓝 (O.Bp ρ ω x y)))
    (hm : Tendsto (fun q => C.B q ω x y) (leftFilter μ Q J ρ) (𝓝 (O.Bm ρ ω x y)))
    (hf : ∀ q₁ ∈ Q ∩ J.arc μ, ∀ q₂ ∈ Q ∩ J.arc μ,
      Chart.r q₁ < Chart.r q₂ → |C.B q₂ ω x y - C.B q₁ ω x y| ≤ B) (k : ℕ) :
    |O.Bp ρ ω x y - O.Bm ρ ω x y| ≤
      sSup (shortPairValues (Q ∩ J.arc μ) (fun q => C.B q ω x y) a b k) := by
  have := leftFilter_neBot_of_acc hac.1
  have := rightFilter_neBot_of_acc hac.2
  let F := leftFilter μ Q J ρ ×ˢ rightFilter μ Q J ρ
  have hlim : Tendsto (fun p : Slope × Slope => |C.B p.2 ω x y - C.B p.1 ω x y|) F
      (𝓝 |O.Bp ρ ω x y - O.Bm ρ ω x y|) :=
    ((hp.comp tendsto_snd).sub (hm.comp tendsto_fst)).abs
  have hr₁ : Tendsto (fun p : Slope × Slope => Chart.r p.1) F (𝓝 (Chart.r ρ)) :=
    tendsto_chart_r_left.comp tendsto_fst
  have hr₂ : Tendsto (fun p : Slope × Slope => Chart.r p.2) F (𝓝 (Chart.r ρ)) :=
    tendsto_chart_r_right.comp tendsto_snd
  have hU₁ : ∀ᶠ p : Slope × Slope in F, p.1 ∈ Q ∩ J.arc μ :=
    tendsto_fst.eventually ((eventually_principal.mpr fun q hq => hq).filter_mono inf_le_right)
  have hU₂ : ∀ᶠ p : Slope × Slope in F, p.2 ∈ Q ∩ J.arc μ :=
    tendsto_snd.eventually ((eventually_principal.mpr fun q hq => hq).filter_mono inf_le_right)
  have hlo : ∀ᶠ p : Slope × Slope in F, Chart.r p.1 < Chart.r ρ :=
    tendsto_fst.eventually ((tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin)
  have hhi : ∀ᶠ p : Slope × Slope in F, Chart.r ρ < Chart.r p.2 :=
    tendsto_snd.eventually ((tendsto_comap.mono_left inf_le_left).eventually self_mem_nhdsWithin)
  have hwidth : ∀ᶠ p : Slope × Slope in F,
      Chart.r p.2 - Chart.r p.1 < 1 / ((k : ℝ) + 1) := by
    have hd : Tendsto (fun p : Slope × Slope => Chart.r p.2 - Chart.r p.1) F (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hr₂.sub hr₁
    exact hd.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  apply le_of_tendsto hlim
  filter_upwards [hU₁, hU₂, hlo, hhi, hwidth,
    hr₁.eventually (lt_mem_nhds ha), hr₂.eventually (gt_mem_nhds hb)] with p h₁ h₂ hl hh hw hpa hpb
  apply le_csSup
    (s := shortPairValues (Q ∩ J.arc μ) (fun q => C.B q ω x y) a b k)
  · refine ⟨B, ?_⟩
    rintro e ⟨q₁, hq₁, q₂, hq₂, _, hlt, _, _, rfl⟩
    exact hf q₁ hq₁ q₂ hq₂ hlt
  · exact ⟨p.1, h₁, p.2, h₂, hpa.le, hl.trans hh, hpb.le, hw, rfl⟩

end AhlbergHoffman.A2.PartF.JumpFluxAux
