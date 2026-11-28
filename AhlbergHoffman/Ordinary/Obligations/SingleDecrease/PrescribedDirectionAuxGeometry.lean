/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsRay
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Infra.Convex.Smooth

/-!
# Helpers: a direction of a bigeodesic is a direction of one of its arms

Source: Part I, Section 9 (a bigeodesic with `u` in its `Dir` has an arm with
direction `u`; the form at an accumulation direction of differentiability is the derivative).

Deterministic bookkeeping for Theorem 2.2 at a prescribed direction: the forward arm of a bigeodesic is a ray from
its base point and the reversal of a bigeodesic is a bigeodesic; a direction of the line is a direction of one of the
two arms; and a supporting form whose contact arc contains a point of differentiability of the norm is the derivative
there.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.PrescribedDirectionAux

/-- The forward arm of a bigeodesic is a ray from its base point. -/
theorem forward_mem_rays {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) :
    (fun j : ℕ => p j) ∈ rays ω (p 0) :=
  ⟨by simp, by simpa using hp 0⟩

/-- The reversal of a bigeodesic is a bigeodesic. -/
theorem isBigeodesic_neg {ω : Config} {p : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) :
    IsBigeodesic ω (fun j : ℤ => p (-j)) :=
  R418.Sector.isBigeodesic_neg hp

/-- The forward image of the cofinal filter on `ℕ` under the reversal `k ↦ -k` is the filter at `-∞` of `ℤ`. -/
theorem map_neg_natCast_atTop : Filter.map (fun k : ℕ => -(k : ℤ)) atTop = (atBot : Filter ℤ) := by
  rw [show (fun k : ℕ => -(k : ℤ)) = Neg.neg ∘ ((↑) : ℕ → ℤ) from rfl, ← Filter.map_map,
    Nat.map_cast_int_atTop]
  refine le_antisymm (tendsto_neg_atTop_atBot) ?_
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 (Filter.mem_map.1 hs)
  refine mem_atBot_sets.2 ⟨-a, fun b hb => ?_⟩
  simpa using ha (-b) (by omega)

/-- A direction of a bigeodesic is a direction of its forward arm or of its reversed arm. -/
theorem dir_forward_or_backward {g : ℤ → ℤ × ℤ} {u : Plane} (hu : u ∈ biDir g) :
    u ∈ dir (fun j : ℕ => g j) ∨ u ∈ dir (fun j : ℕ => g (-(j : ℤ))) := by
  obtain ⟨hn, hc⟩ := hu
  have h : MapClusterPt u (atBot ⊔ atTop : Filter ℤ) (fun k => unitDir (g k)) := by
    rwa [← Int.cofinite_eq]
  unfold MapClusterPt ClusterPt at h
  rw [Filter.map_sup, inf_sup_left, sup_neBot] at h
  rcases h with h | h
  · refine Or.inr ⟨hn, ?_⟩
    unfold MapClusterPt ClusterPt
    have e : Filter.map (fun k : ℕ => unitDir (g (-(k : ℤ)))) atTop =
        Filter.map (fun k : ℤ => unitDir (g k)) atBot := by
      rw [← map_neg_natCast_atTop, Filter.map_map]
      rfl
    rwa [e]
  · refine Or.inl ⟨hn, ?_⟩
    unfold MapClusterPt ClusterPt
    have e : Filter.map (fun k : ℕ => unitDir (g k)) atTop =
        Filter.map (fun k : ℤ => unitDir (g k)) atTop := by
      rw [← Nat.map_cast_int_atTop, Filter.map_map]
      rfl
    rwa [e]

/-- A supporting form whose contact arc contains a point `u` of differentiability of the norm is the derivative at
`u`. -/
theorem eq_fderiv_of_mem_contactArc {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (hρ : IsSupporting μ ρ) {u : Plane}
    (hu : u ∈ contactArc μ ρ) (hd : DifferentiableAt ℝ μ.1 u) : ρ = fderiv ℝ μ.1 u :=
  (Convex.isSupportAt_of_mem_contactArc (μ := μ.1) hρ hu).eq_fderiv μ.2 hd

/-- The derivative of the norm at a nonzero point of differentiability is a supporting form. -/
theorem isSupporting_fderiv (μ : PlaneNorm) {u : Plane} (hu : u ≠ 0) (hd : DifferentiableAt ℝ μ.1 u) :
    IsSupporting μ (fderiv ℝ μ.1 u) :=
  (Convex.isSupportAt_fderiv μ.2 hu hd).isSupporting μ.2 hu

end AhlbergHoffman.Ordinary.PrescribedDirectionAux
