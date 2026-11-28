/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Directions of rays and the two ends of a bigeodesic

Pathwise facts used by the sector theorem:

* an escaping path has an accumulation direction (`Sector.dir_nonempty`), and the accumulation
  directions of a path directed in a closed set lie in it (`Sector.mem_of_mem_dir`);
* a ray directed in `S_ρ` whose Busemann function is asymptotic to a supporting `σ` has `σ = ρ`,
  by the unique support at any of its accumulation directions (`Sector.eq_of_isDirectedIn`);
* directedness is a tail property (`Sector.isDirectedIn_shift_iff`), and the reversal of a
  bigeodesic is a bigeodesic (`Sector.isBigeodesic_neg`), so its backward end is the forward end
  of the reversal.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Sector

variable {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {ω : Config}

theorem toPlane_ne_zero' {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
  intro h
  apply hz
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

theorem norm_unitDir {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (toPlane_ne_zero' hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- An escaping path has an accumulation direction. -/
theorem dir_nonempty {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite) : (dir g).Nonempty := by
  have hev : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
    filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
    rw [mem_sphere_zero_iff_norm]
    exact norm_unitDir hk
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt (f := atTop)
    (u := fun k => unitDir (g k)) (tendsto_principal.2 hev)
  exact ⟨u, mem_sphere_zero_iff_norm.1 hu, hc⟩

/-- The accumulation directions of a path directed in a closed set lie in that set. -/
theorem mem_of_mem_dir {S : Set Plane} (hS : IsClosed S) {g : ℕ → ℤ × ℤ} (hg : IsDirectedIn S g)
    {u : Plane} (hu : u ∈ dir g) : u ∈ S := by
  by_contra h
  have hd : Disjoint (𝓝 u) (𝓝ˢ S) := disjoint_nhds_nhdsSet.2 (by rwa [hS.closure_eq])
  have hc : (𝓝 u ⊓ map (fun k => unitDir (g k)) atTop).NeBot := hu.2
  exact hc.ne (disjoint_iff.1 (hd.mono_right hg.2))

/-- **Slope identification.** -/
theorem eq_of_isDirectedIn (hsmooth : ∀ x ≠ 0, DifferentiableAt ℝ μ.1 x)
    (hpos : ∀ e : Edge, 0 < ω e)
    (hshape : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    (hρ : IsSupporting μ ρ) {g : ℕ → ℤ × ℤ} (hg : IsRay ω g)
    (hdir : IsDirectedIn (contactArc μ ρ) g) {σ : Plane →L[ℝ] ℝ}
    (hσ : BusemannLinearTo ω g σ) : σ = ρ := by
  obtain ⟨hsup, hsub⟩ :=
    rayb_supporting_direction ω μ hshape hg (isRay_injective_of_pos hpos hg) hσ
  obtain ⟨u, hu⟩ := dir_nonempty hdir.1
  by_contra hne
  exact Set.disjoint_left.1 (geometry_disjoint hsmooth hsup hρ hne) (hsub hu)
    (mem_of_mem_dir (Convex.isCompact_contactArc (μ := μ.1) ρ).isClosed hdir hu)

/-- Directedness is a tail property. -/
theorem isDirectedIn_shift_iff {S : Set Plane} (f : ℕ → ℤ × ℤ) (m : ℕ) :
    IsDirectedIn S (fun k => f (k + m)) ↔ IsDirectedIn S f := by
  unfold IsDirectedIn
  rw [tendsto_add_atTop_iff_nat (f := f) m,
    tendsto_add_atTop_iff_nat (f := fun k => unitDir (f k)) m]

theorem wt_comm (ω : Config) (a b : ℤ × ℤ) : Exist.wt ω a b = Exist.wt ω b a := by
  unfold Exist.wt
  by_cases h : grid.Adj a b
  · rw [dite_eq_left h, dite_eq_left h.symm]
    congr 2
    exact Subtype.ext Sym2.eq_swap
  · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm]

/-- The reversal of a bigeodesic is a bigeodesic. -/
theorem isBigeodesic_neg {g : ℤ → ℤ × ℤ} (hb : IsBigeodesic ω g) :
    IsBigeodesic ω (fun n => g (-n)) := by
  have hadj : ∀ j : ℤ, grid.Adj (g j) (g (j + 1)) := fun j => by
    have := (hb j).1 0
    simpa using this
  intro i
  refine Trap.isRay_of_sums (fun k => ?_) (fun m => ?_)
  · have := (hadj (-(i + ((k + 1 : ℕ) : ℤ)))).symm
    rw [show -(i + ((k + 1 : ℕ) : ℤ)) + 1 = -(i + (k : ℤ)) by push_cast; ring] at this
    exact this
  · -- the forward ray from `g (-(i + m))`
    set j₀ : ℤ := -(i + (m : ℤ))
    have hf : (fun k : ℕ => g (j₀ + k)) ∈ rays ω (g j₀) := ⟨by simp, hb j₀⟩
    obtain ⟨p, hp, hpl, hpv⟩ := Trap.exists_walk_of_ray hf m
    have hsum := Trap.passageTime_getVert hp (j := m) (by omega)
    rw [hpv m le_rfl] at hsum
    have hsum' : ∑ k ∈ Finset.range m, Exist.wt ω (p.getVert k) (p.getVert (k + 1)) =
        ∑ k ∈ Finset.range m, Exist.wt ω (g (j₀ + k)) (g (j₀ + (k + 1 : ℕ))) :=
      Finset.sum_congr rfl fun k hk => by
        rw [Finset.mem_range] at hk
        rw [hpv k hk.le, hpv (k + 1) (by omega)]
    rw [hsum'] at hsum
    rw [show j₀ + (m : ℤ) = -i by simp [j₀]] at hsum
    show (passageTime ω (g (-(i + ((0 : ℕ) : ℤ)))) (g (-(i + (m : ℤ)))) : ℝ) =
      ∑ k ∈ Finset.range m, Exist.wt ω (g (-(i + (k : ℤ)))) (g (-(i + ((k + 1 : ℕ) : ℤ))))
    rw [show -(i + ((0 : ℕ) : ℤ)) = -i by simp, show -(i + (m : ℤ)) = j₀ from rfl,
      passageTime_comm, hsum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [wt_comm]
    have e1 : j₀ + ((m - 1 - k + 1 : ℕ) : ℤ) = -(i + (k : ℤ)) := by
      rw [show m - 1 - k + 1 = m - k by omega, Nat.cast_sub hk.le]; simp [j₀]; ring
    have e2 : j₀ + ((m - 1 - k : ℕ) : ℤ) = -(i + ((k + 1 : ℕ) : ℤ)) := by
      rw [show m - 1 - k = m - (k + 1) by omega, Nat.cast_sub (by omega)]; simp [j₀]; ring
    rw [e1, e2]

end AhlbergHoffman.R418.Sector
