/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Far points of a ray lie near its accumulation directions

If every accumulation direction of an injective path lies in an open set `U`, then all but
finitely many of its normalized points lie in `U` (compactness of the unit circle).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman

theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h : ‖toPlane z‖ ≠ 0 := by
    intro h0
    have := norm_eq_zero.mp h0
    apply hz
    have h1 := congrArg (fun p : Plane => p 0) this
    have h2 := congrArg (fun p : Plane => p 1) this
    simp [toPlane] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  unfold unitDir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- All but finitely many normalized points of an injective path lie in an open set containing
every accumulation direction. -/
theorem eventually_unitDir_mem_of_dir_subset {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    {U : Set Plane} (hU : IsOpen U) (hdir : dir g ⊆ U) :
    ∀ᶠ k in atTop, unitDir (g k) ∈ U := by
  by_contra hfreq
  rw [not_eventually] at hfreq
  have hfin : {k | g k = 0}.Finite :=
    Set.Subsingleton.finite (fun a ha b hb => hg (ha.trans hb.symm))
  have hne : ∀ᶠ k in atTop, g k ≠ 0 := by
    have := hfin.eventually_cofinite_notMem
    exact Nat.cofinite_eq_atTop ▸ this
  have hf2 : ∃ᶠ k in atTop, unitDir (g k) ∉ U ∧ g k ≠ 0 := hfreq.and_eventually hne
  rw [Filter.frequently_iff_neBot] at hf2
  set P : Set ℕ := {k | unitDir (g k) ∉ U ∧ g k ≠ 0} with hP
  have hK : IsCompact (Metric.sphere (0 : Plane) 1 \ U) :=
    (isCompact_sphere _ _).diff hU
  have hle : Filter.map (fun k => unitDir (g k)) (atTop ⊓ 𝓟 P) ≤ 𝓟 (Metric.sphere (0 : Plane) 1 \ U) := by
    rw [le_principal_iff, Filter.mem_map]
    refine Filter.mem_inf_of_right (mem_principal.mpr ?_)
    intro k hk
    exact ⟨by simpa using norm_unitDir_eq_one hk.2, hk.1⟩
  have : (Filter.map (fun k => unitDir (g k)) (atTop ⊓ 𝓟 P)).NeBot := Filter.map_neBot
  obtain ⟨x, hx, hcl⟩ := hK.exists_clusterPt hle
  have hmc : MapClusterPt x atTop (fun k => unitDir (g k)) :=
    hcl.mono (Filter.map_mono inf_le_left)
  exact hx.2 (hdir ⟨by simpa using hx.1, hmc⟩)

/-- Far points of a path whose directions lie in the closed `A`-quadrant `{x₀ ≥ 0, x₁ ≤ 0}`
are within `ε` of that quadrant. -/
theorem eventually_lower_quadrant {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (hd : ∀ u ∈ dir g, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, -ε < (A (unitDir (g k))) 0 ∧ (A (unitDir (g k))) 1 < ε := by
  refine eventually_unitDir_mem_of_dir_subset (U := {u | -ε < (A u) 0 ∧ (A u) 1 < ε}) hg ?_ ?_
  · have h0 : Continuous fun u : Plane => (A u) 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp A.continuous
    have h1 : Continuous fun u : Plane => (A u) 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous.comp A.continuous
    exact (isOpen_lt continuous_const h0).inter (isOpen_lt h1 continuous_const)
  · intro u hu
    obtain ⟨a, b⟩ := hd u hu
    exact ⟨by linarith, by linarith⟩

end AhlbergHoffman.A2.PartB.Late
