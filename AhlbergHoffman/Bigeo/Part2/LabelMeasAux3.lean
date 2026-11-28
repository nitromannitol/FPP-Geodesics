/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Infra.Convex.Circle

/-!
# Label measurability library, part 3: the arc of a chart is closed

By property (i) of a chart, the labels of the arc are exactly the supporting functionals with the
order coordinate in `[r(ρ_ℓ), r(ρ_r)]` having a contact direction `d` with `d₂ ≥ c_J`; this set is closed
by compactness of the unit circle.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.Bigeo.Part2

theorem isClosed_contactSet (μ : PlaneNorm) (e : Plane) (c : ℝ) :
    IsClosed {ρ : Plane →L[ℝ] ℝ | ∃ d : Plane, ‖d‖ = 1 ∧ μ.1 d = ρ d ∧ c ≤ inner ℝ e d} := by
  refine isClosed_of_closure_subset fun ρ hρ => ?_
  obtain ⟨ρs, hρs, hlim⟩ := mem_closure_iff_seq_limit.1 hρ
  have hρs' : ∀ n, ∃ d : Plane, ‖d‖ = 1 ∧ μ.1 d = ρs n d ∧ c ≤ inner ℝ e d := hρs
  choose d hd1 hd2 hd3 using hρs'
  have hK : IsCompact (Metric.sphere (0 : Plane) 1) := isCompact_sphere 0 1
  obtain ⟨d', hd', ψ, hψ, hconv⟩ := hK.tendsto_subseq (x := d) (fun n => by simpa using hd1 n)
  refine ⟨d', by simpa using hd', ?_, ?_⟩
  · have h := Convex.tendsto_apply_apply (hlim.comp hψ.tendsto_atTop) hconv
    have h2 : Tendsto (fun k => μ.1 (d (ψ k))) atTop (𝓝 (μ.1 d')) :=
      ((Convex.continuous_seminorm μ.1).tendsto d').comp hconv
    exact tendsto_nhds_unique h2 (h.congr fun k => (hd2 (ψ k)).symm)
  · have h : Tendsto (fun k => (inner ℝ e (d (ψ k)) : ℝ)) atTop (𝓝 (inner ℝ e d')) :=
      ((continuous_const.inner continuous_id).tendsto d').comp hconv
    exact ge_of_tendsto' h fun k => hd3 (ψ k)

theorem isClosed_arc {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    IsClosed J.arc := by
  have hS : IsClosed {ρ : Plane →L[ℝ] ℝ | IsSupporting μ ρ} :=
    Convex.isClosed_setOf_isSupporting (μ := μ.1) μ.2
  have hr : ∀ v : Plane, Continuous fun ρ : Plane →L[ℝ] ℝ => ρ v := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous
  have : J.arc = {ρ | IsSupporting μ ρ} ∩ ({ρ | J.ρl J.F.e₁ ≤ ρ J.F.e₁} ∩
      ({ρ | ρ J.F.e₁ ≤ J.ρr J.F.e₁} ∩
        {ρ | ∃ d : Plane, ‖d‖ = 1 ∧ μ.1 d = ρ d ∧ J.c ≤ inner ℝ J.F.e₂ d})) := by
    ext ρ
    constructor
    · intro h
      obtain ⟨⟨hs, d, hd, hd2⟩, h1, h2⟩ := h
      exact ⟨hs, h1, h2, d, hd.1, hd.2, (J.sector ρ ⟨⟨hs, d, hd, hd2⟩, h1, h2⟩ d hd).1⟩
    · rintro ⟨hs, h1, h2, d, hd1, hd2, hd3⟩
      exact ⟨⟨hs, d, ⟨hd1, hd2⟩, lt_of_lt_of_le J.c_pos hd3⟩, h1, h2⟩
  rw [this]
  exact hS.inter ((isClosed_le continuous_const (hr _)).inter ((isClosed_le (hr _) continuous_const).inter
    (isClosed_contactSet μ _ _)))

theorem measurableSet_arc {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    MeasurableSet J.arc :=
  (isClosed_arc J).measurableSet

end AhlbergHoffman.Bigeo.Part2
