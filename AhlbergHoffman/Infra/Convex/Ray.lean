/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic

/-!
# Linear asymptotics along an escaping sequence

The convex-analysis part of the ray lemma of `R418`: if a linear functional `ρ ≤ μ` satisfies
`μ (z n) - ρ (z n) = o(|z n|)` along a sequence with `|z n| → ∞`, then `ρ` is a supporting
functional and every limit direction of `z n` lies in its contact arc.
-/

public section

open Set Filter Topology Metric

namespace AhlbergHoffman.Convex

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {μ : Seminorm ℝ ℝ²} {ρ : ℝ² →L[ℝ] ℝ}

/-- **Supporting functionals from linear asymptotics.** -/
theorem isSupporting_of_tendsto (hμ : ∀ x, μ x = 0 → x = 0) (hρ : ∀ q, ρ q ≤ μ q)
    {z : ℕ → ℝ²} (hz : Tendsto (fun n ↦ ‖z n‖) atTop atTop)
    (hlim : Tendsto (fun n ↦ (μ (z n) - ρ (z n)) / ‖z n‖) atTop (𝓝 0)) :
    IsSupporting μ ρ ∧
      ∀ u, MapClusterPt u atTop (fun n ↦ ‖z n‖⁻¹ • z n) → u ∈ contactArc μ ρ := by
  have hev : ∀ᶠ n in atTop, 0 < ‖z n‖ := hz.eventually_gt_atTop 0
  have hw1 : ∀ᶠ n in atTop, ‖‖z n‖⁻¹ • z n‖ = 1 := hev.mono fun n hn ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hwlim : Tendsto (fun n ↦ μ (‖z n‖⁻¹ • z n) - ρ (‖z n‖⁻¹ • z n)) atTop (𝓝 0) := by
    refine hlim.congr' (hev.mono fun n hn ↦ ?_)
    dsimp only
    rw [map_smul_eq_mul, map_smul, smul_eq_mul, norm_inv, norm_norm]
    ring
  have hclus : ∀ u, MapClusterPt u atTop (fun n ↦ ‖z n‖⁻¹ • z n) → u ∈ contactArc μ ρ := by
    intro u hu
    obtain ⟨ψ, hψ, hconv⟩ := hu.tendsto_subseq
    refine ⟨?_, ?_⟩
    · have h1 := (continuous_norm.tendsto u).comp hconv
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr'
        ((hψ.tendsto_atTop.eventually hw1).mono fun n hn ↦ hn.symm))
    · have h1 := (((continuous_seminorm μ).sub ρ.continuous).tendsto u).comp hconv
      have h2 := hwlim.comp hψ.tendsto_atTop
      have := tendsto_nhds_unique h1 h2
      rw [Pi.sub_apply] at this
      linarith
  refine ⟨?_, hclus⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw1
  obtain ⟨u, -, ψ, hψ, hconv⟩ := (isCompact_sphere (0 : ℝ²) 1).tendsto_subseq
    (x := fun k ↦ ‖z (k + N)‖⁻¹ • z (k + N)) (fun k ↦ by simpa using hN (k + N) (by omega))
  have hφ : Tendsto (fun k ↦ ψ k + N) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ hk.trans ((hψ.id_le k).trans (Nat.le_add_right _ _))⟩
  have hcl : MapClusterPt u atTop (fun n ↦ ‖z n‖⁻¹ • z n) :=
    MapClusterPt.of_comp hφ hconv.mapClusterPt
  have hu := hclus u hcl
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [contactArc] at hu
  have hs : IsSupportAt μ ρ u := ⟨(le_iff_forall_le hμ).2 hρ, hu.2.symm⟩
  exact hs.isSupporting hμ hu0

end AhlbergHoffman.Convex
