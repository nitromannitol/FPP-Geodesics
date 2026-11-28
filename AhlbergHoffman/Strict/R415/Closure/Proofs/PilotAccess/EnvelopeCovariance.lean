/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.TunnelCovariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.Reindex
import Mathlib.Tactic

/-! # The access envelope under the completed coarse shift

At a phase template, the near labels of the cell `c + siteVec (relativeSite o d)` are the shifted
labels of the near labels of `c` (`nearLabels_add_siteVec`). For each of them the road is the
translate by `Δ = siteDisplacement I d` of the road after the shift, reindexed by `k` with clocks
raised by `m₀`, and the center level rises by `m₀` too (`centerLevel_shiftLabel`), so the
windows correspond under `u ↦ u + k`. Raw costs are invariant (`rawOccurrenceCost_reindex'` with
the shifted environment of the completed lattice shift), interpolated gauges agree (`interpolatedGauge_reindex`), and
common physical points move by the common translation `Δ`. Every window supremum is therefore equal
(`iSup_pair_shift`), and so is the envelope (`accessEnvelope_ccs`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- Suprema over pairs of parameters are invariant under a pair of shifts of the parameters. -/
theorem iSup_pair_shift {A B : ℝ → ℝ → Prop} {f g : ℝ → ℝ → ℝ≥0∞} (k₁ k₂ : ℝ)
    (hAB : ∀ u v, A (u + k₁) (v + k₂) ↔ B u v)
    (hfg : ∀ u v, B u v → f (u + k₁) (v + k₂) = g u v) :
    (⨆ (u : ℝ) (v : ℝ) (_ : A u v), f u v) = ⨆ (u : ℝ) (v : ℝ) (_ : B u v), g u v := by
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_
    have h' : B (u - k₁) (v - k₂) := by
      rw [← hAB]
      simpa only [sub_add_cancel] using h
    have e := hfg _ _ h'
    rw [sub_add_cancel, sub_add_cancel] at e
    rw [e]
    exact le_iSup_of_le (u - k₁) (le_iSup_of_le (v - k₂) (le_iSup_of_le h' le_rfl))
  · refine iSup_le fun u => iSup_le fun v => iSup_le fun h => ?_
    rw [← hfg u v h]
    exact le_iSup_of_le (u + k₁) (le_iSup_of_le (v + k₂) (le_iSup_of_le ((hAB u v).mpr h) le_rfl))

theorem shiftLabel_injective (z : Site) : Function.Injective (fun ℓ : RoadLabel => shiftLabel ℓ z) := by
  intro a b h
  obtain ⟨fa, ia⟩ := a
  obtain ⟨fb, ib⟩ := b
  simp only [shiftLabel, RoadLabel.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [RoadLabel.mk.injEq, true_and]
  exact add_right_cancel h2

/-- The near labels of a translated cell are the shifted near labels. -/
theorem nearLabels_add_siteVec (R : ℕ) (c : ℤ × ℤ) (z : Site) :
    nearLabels R (c + siteVec z) = (nearLabels R c).image (fun ℓ => shiftLabel ℓ z) := by
  unfold nearLabels
  rw [Finset.image_image]
  refine Finset.image_congr fun q _ => ?_
  by_cases h : q.1 = 0
  · simp only [Function.comp_apply, shiftLabel, h, ite_true, Prod.snd_add, RoadLabel.mk.injEq,
      true_and]
    ring
  · simp only [Function.comp_apply, shiftLabel, h, ite_false, Prod.fst_add, RoadLabel.mk.injEq,
      true_and]
    ring

theorem sum_nearLabels_add_siteVec (R : ℕ) (c : ℤ × ℤ) (z : Site) (G : RoadLabel → ℝ≥0∞) :
    ∑ ℓ ∈ nearLabels R (c + siteVec z), G ℓ = ∑ ℓ ∈ nearLabels R c, G (shiftLabel ℓ z) := by
  rw [nearLabels_add_siteVec, Finset.sum_image fun a _ b _ h => shiftLabel_injective z h]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- **The access envelope at a phase template is covariant under the completed
coarse shift.** -/
theorem accessEnvelope_ccs (D : AccessDesign) (I : Run P p S) (o : Fin 2) (d : Site) (c : ℤ × ℤ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (h077 : ∀ ω : I.Ω, Gauges.environment I (RealizedAccess.world o)
      (completedLatticeShift I (RealizedAccess.world o) (siteDisplacement I d) ω) =
      Gauges.environment I (RealizedAccess.world o) ω ∘ Bridge.edgeShift (siteDisplacement I d))
    (h001 : ∀ l : RoadLabel, ∀ᵐ ω ∂I.Q F, PilotReplacement.RoadShiftRel
      (RealizedAccess.road I o (shiftLabel l (RealizedAccess.relativeSite o d)) (withPhases I π ω))
      (RealizedAccess.road I o l (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)))
      (siteDisplacement I d) (siteCoord (RealizedAccess.relativeSite o d) l.family))
    (h002 : ∀ (l : RoadLabel) (k : ℤ),
      (fun ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o l
        (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)) k) =ᵐ[I.Q F]
      fun ω => RealizedAccess.markedGauge hPF hp hMoment hμ I o
        (shiftLabel l (RealizedAccess.relativeSite o d)) (withPhases I π ω)
        (k + siteCoord (RealizedAccess.relativeSite o d) l.family)) :
    (fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o
        (c + siteVec (RealizedAccess.relativeSite o d)) (withPhases I π ω)) =ᵐ[I.Q F]
      fun ω => RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
        (completedCoarseShift I (RealizedAccess.world o) d (withPhases I π ω)) := by
  set w := RealizedAccess.world o with hw
  set Δ := siteDisplacement I d with hΔ
  set rd := RealizedAccess.relativeSite o d with hrd
  have hg : ∀ l : RoadLabel, ∀ᵐ ω ∂I.Q F, ∀ k : ℤ,
      RealizedAccess.markedGauge hPF hp hMoment hμ I o l (completedCoarseShift I w d (withPhases I π ω)) k =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel l rd) (withPhases I π ω)
          (k + siteCoord rd l.family) :=
    fun l => ae_all_iff.mpr fun k => h002 l k
  have hall : ∀ᵐ ω ∂I.Q F, ∀ l ∈ nearLabels D.labelRadius c,
      PilotReplacement.RoadShiftRel
        (RealizedAccess.road I o (shiftLabel l rd) (withPhases I π ω))
        (RealizedAccess.road I o l (completedCoarseShift I w d (withPhases I π ω)))
        Δ (siteCoord rd l.family) ∧
      ∀ k : ℤ, RealizedAccess.markedGauge hPF hp hMoment hμ I o l
          (completedCoarseShift I w d (withPhases I π ω)) k =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel l rd) (withPhases I π ω)
          (k + siteCoord rd l.family) := by
    rw [Filter.eventually_all_finset]
    intro l _
    filter_upwards [h001 l, hg l] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hall] with ω hω
  set ξ := withPhases I π ω with hξ
  have henv : RealizedAccess.environment I o (completedCoarseShift I w d ξ) =
      Shape.shift Δ (RealizedAccess.environment I o ξ) := by
    rw [Shape.shift_apply]
    exact h077 ξ
  have hgauge : ∀ (l : RoadLabel) (k : ℤ),
      (∀ j, (RealizedAccess.road I o (shiftLabel l rd) ξ).1.1 (j + k) =
        (RealizedAccess.road I o l (completedCoarseShift I w d ξ)).1.1 j + Δ) →
      (∀ t : ℝ, (RealizedAccess.road I o (shiftLabel l rd) ξ).1.2 (t + k) =
        (RealizedAccess.road I o l (completedCoarseShift I w d ξ)).1.2 t + siteCoord rd l.family) →
      (∀ K, RealizedAccess.markedGauge hPF hp hMoment hμ I o l (completedCoarseShift I w d ξ) K =
        RealizedAccess.markedGauge hPF hp hMoment hμ I o (shiftLabel l rd) ξ
          (K + siteCoord rd l.family)) →
      ∀ u : ℝ, RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel l rd) ξ (u + k) =
        RealizedAccess.gauge hPF hp hMoment hμ I o l (completedCoarseShift I w d ξ) u := by
    intro l k hv hc hmk u
    unfold RealizedAccess.gauge
    rw [PilotCoupling.interpolatedGauge_reindex I.f.h _ k Δ _ hv hc, ← henv]
    congr 1
    funext K
    exact (hmk K).symm
  have hwin : ∀ (l : RoadLabel) (k : ℤ),
      (∀ t : ℝ, (RealizedAccess.road I o (shiftLabel l rd) ξ).1.2 (t + k) =
        (RealizedAccess.road I o l (completedCoarseShift I w d ξ)).1.2 t + siteCoord rd l.family) →
      ∀ u : ℝ, RealizedAccess.InWindow I o D.window (shiftLabel l rd) (c + siteVec rd) ξ (u + k) ↔
        RealizedAccess.InWindow I o D.window l c (completedCoarseShift I w d ξ) u := by
    intro l k hc u
    unfold RealizedAccess.InWindow
    rw [hc u, PilotAudited.centerLevel_shiftLabel I o d l c ξ]
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hT1 : ∀ l ∈ nearLabels D.labelRadius c,
      (⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o D.window (shiftLabel l rd) (c + siteVec rd) ξ u ∧
          RealizedAccess.InWindow I o D.window (shiftLabel l rd) (c + siteVec rd) ξ t),
        ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o (shiftLabel l rd) ξ u t|) =
      ⨆ (u : ℝ) (t : ℝ)
        (_ : RealizedAccess.InWindow I o D.window l c (completedCoarseShift I w d ξ) u ∧
          RealizedAccess.InWindow I o D.window l c (completedCoarseShift I w d ξ) t),
        ENNReal.ofReal |RealizedAccess.correctedCost hPF hp hMoment hμ I o l
          (completedCoarseShift I w d ξ) u t| := by
    intro l hl
    obtain ⟨⟨k, hv, hc⟩, hmk⟩ := hω l hl
    refine iSup_pair_shift (k : ℝ) (k : ℝ) (fun u t => by rw [hwin l k hc u, hwin l k hc t])
      (fun u t _ => ?_)
    unfold RealizedAccess.correctedCost
    rw [PilotReplacement.rawOccurrenceCost_reindex' I.f.h _ k Δ hv u t, hgauge l k hv hc hmk u,
      hgauge l k hv hc hmk t, ← henv]
  have hT2 : ∀ l ∈ nearLabels D.labelRadius c, ∀ l' ∈ nearLabels D.labelRadius c,
      (⨆ (u : ℝ) (v : ℝ)
        (_ : RealizedAccess.InWindow I o D.window (shiftLabel l rd) (c + siteVec rd) ξ u ∧
          RealizedAccess.InWindow I o D.window (shiftLabel l' rd) (c + siteVec rd) ξ v ∧
          walkPoint (RealizedAccess.road I o (shiftLabel l rd) ξ) u =
            walkPoint (RealizedAccess.road I o (shiftLabel l' rd) ξ) v),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel l rd) ξ u -
          RealizedAccess.gauge hPF hp hMoment hμ I o (shiftLabel l' rd) ξ v|) =
      ⨆ (u : ℝ) (v : ℝ)
        (_ : RealizedAccess.InWindow I o D.window l c (completedCoarseShift I w d ξ) u ∧
          RealizedAccess.InWindow I o D.window l' c (completedCoarseShift I w d ξ) v ∧
          walkPoint (RealizedAccess.road I o l (completedCoarseShift I w d ξ)) u =
            walkPoint (RealizedAccess.road I o l' (completedCoarseShift I w d ξ)) v),
        ENNReal.ofReal |RealizedAccess.gauge hPF hp hMoment hμ I o l (completedCoarseShift I w d ξ) u -
          RealizedAccess.gauge hPF hp hMoment hμ I o l' (completedCoarseShift I w d ξ) v| := by
    intro l hl l' hl'
    obtain ⟨⟨k, hv, hc⟩, hmk⟩ := hω l hl
    obtain ⟨⟨k', hv', hc'⟩, hmk'⟩ := hω l' hl'
    refine iSup_pair_shift (k : ℝ) (k' : ℝ) (fun u v => ?_) (fun u v _ => ?_)
    · rw [hwin l k hc u, hwin l' k' hc' v, Roads.walkPoint_reindex k Δ hv u,
        Roads.walkPoint_reindex k' Δ hv' v, add_left_inj]
    · rw [hgauge l k hv hc hmk u, hgauge l' k' hv' hc' hmk' v]
  unfold RealizedAccess.accessEnvelope
  simp only [sum_nearLabels_add_siteVec]
  rw [Finset.sum_congr rfl hT1,
    Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' hl' => hT2 l hl l' hl']

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
