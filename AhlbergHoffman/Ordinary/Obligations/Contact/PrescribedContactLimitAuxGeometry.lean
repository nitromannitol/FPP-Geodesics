/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Helpers for convergence at a prescribed contact

Source: Part I, Section 8 ("Every ray of slope `f` has its vertices tending to this
contact, hence has the same Busemann function there").

* `tendsto_toContact_of_dir_subset`: an injective path all of whose accumulation directions lie in `K` tends to `K`, that
  is, `|g n| → ∞` and `dist(ĝ n, K) → 0`.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.PrescribedContactLimitAux

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (Shape.toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- **A path directed in `K` tends to `K`** (Part I, Section 8). An injective path all of whose accumulation directions lie
in `K` escapes every finite set, and its normalized points eventually lie in every neighbourhood of `K`. -/
theorem tendsto_toContact_of_dir_subset {K : Set Plane} {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (hdir : dir g ⊆ K) : Tendsto g atTop (toContact K) := by
  have hcof : Tendsto g atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hg.tendsto_cofinite
  refine tendsto_inf.2 ⟨hcof, tendsto_comap_iff.2 ?_⟩
  rw [tendsto_iff_forall_eventually_mem]
  intro U hU
  by_contra hne
  have hfreq : ∃ᶠ k in atTop, (unitDir ∘ g) k ∉ U := Filter.not_eventually.1 hne
  have hbot : (atTop ⊓ 𝓟 {k | (unitDir ∘ g) k ∉ U}).NeBot := frequently_iff_neBot.1 hfreq
  have hsph : Tendsto (unitDir ∘ g) (atTop ⊓ 𝓟 {k | (unitDir ∘ g) k ∉ U})
      (𝓟 (Metric.sphere (0 : Plane) 1)) := by
    rw [tendsto_principal]
    have hev : ∀ᶠ k in atTop, (unitDir ∘ g) k ∈ Metric.sphere (0 : Plane) 1 := by
      filter_upwards [hcof.eventually (Filter.eventually_cofinite_ne 0)] with k hk
      rw [mem_sphere_zero_iff_norm]
      exact norm_unitDir_eq_one hk
    exact hev.filter_mono inf_le_left
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt hsph
  have hud : u ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hu, hc.mono inf_le_left⟩
  have hUu : U ∈ 𝓝 u := mem_nhdsSet_iff_forall.1 hU u (hdir hud)
  have h2 : ∀ᶠ k in atTop ⊓ 𝓟 {k | (unitDir ∘ g) k ∉ U}, (unitDir ∘ g) k ∉ U :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨k, hk1, hk2⟩ := ((mapClusterPt_iff_frequently.1 hc U hUu).and_eventually h2).exists
  exact hk2 hk1

end AhlbergHoffman.Ordinary.PrescribedContactLimitAux
