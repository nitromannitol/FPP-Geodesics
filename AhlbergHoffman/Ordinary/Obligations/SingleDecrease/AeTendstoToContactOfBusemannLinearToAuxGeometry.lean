/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Slope-`f` rays tend to `S_f`: geometry of directions and slopes

Source: Part I, Section 9 (conversely every slope-f ray has its vertices tending to
S_f).

Elementary facts used for the deduction:

* `tendsto_toContact_of_dir_subset`: an escaping path whose accumulation directions lie in `S` tends to `S`
  (compactness of the unit circle);
* `eq_of_busemannLinearTo`: a path has at most one asymptotic linear form (uniqueness of the limits defining the
  Busemann function, then testing the two coordinate axes).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.AeTendstoToContactOfBusemannLinearToAux

/-- A nonzero lattice point is a nonzero point of the plane. -/
theorem toPlane_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
  intro h
  apply hz
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

/-- The normalized point of a nonzero lattice point is a unit vector. -/
theorem norm_unitDir_eq_one {z : ℤ × ℤ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have h := norm_ne_zero_iff.2 (toPlane_ne_zero hz)
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- An escaping path whose accumulation directions lie in `S` has its normalized points tending to the
neighbourhoods of `S`: otherwise infinitely many of them stay outside an open neighbourhood `U` of `S`, and
compactness of the unit circle gives an accumulation direction outside `U`. -/
theorem tendsto_nhdsSet_of_dir_subset {S : Set Plane} {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite)
    (hS : dir g ⊆ S) : Tendsto (fun k => unitDir (g k)) atTop (𝓝ˢ S) := by
  intro U hU
  by_contra hne
  have hfreq : ∃ᶠ k in atTop, unitDir (g k) ∉ U := Filter.not_eventually.1 hne
  have : (atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U}).NeBot := frequently_iff_neBot.1 hfreq
  have hsph : Tendsto (fun k => unitDir (g k)) (atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U})
      (𝓟 (Metric.sphere (0 : Plane) 1)) := by
    rw [tendsto_principal]
    have : ∀ᶠ k in atTop, unitDir (g k) ∈ Metric.sphere (0 : Plane) 1 := by
      filter_upwards [hg.eventually (Filter.eventually_cofinite_ne 0)] with k hk
      rw [mem_sphere_zero_iff_norm]
      exact norm_unitDir_eq_one hk
    exact this.filter_mono inf_le_left
  obtain ⟨u, hu, hc⟩ := (isCompact_sphere (0 : Plane) 1).exists_mapClusterPt hsph
  have hud : u ∈ dir g := ⟨mem_sphere_zero_iff_norm.1 hu, hc.mono inf_le_left⟩
  have hUu : U ∈ 𝓝 u := mem_nhdsSet_iff_forall.1 hU u (hS hud)
  have h2 : ∀ᶠ k in atTop ⊓ 𝓟 {k | unitDir (g k) ∉ U}, unitDir (g k) ∉ U :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨k, hk1, hk2⟩ := ((mapClusterPt_iff_frequently.1 hc U hUu).and_eventually h2).exists
  exact hk2 hk1

/-- An escaping path whose accumulation directions lie in `S` tends to `S` in the sense of `toContact`. -/
theorem tendsto_toContact_of_dir_subset {S : Set Plane} {g : ℕ → ℤ × ℤ} (hg : Tendsto g atTop cofinite)
    (hS : dir g ⊆ S) : Tendsto g atTop (toContact S) :=
  tendsto_inf.2 ⟨hg, tendsto_comap_iff.2 (tendsto_nhdsSet_of_dir_subset hg hS)⟩

/-- A linear form which is `o(|y|)` along the lattice vanishes: test the two coordinate axes. -/
theorem eq_of_tendsto_lattice (f h : Plane →L[ℝ] ℝ)
    (H : Tendsto (fun y : ℤ × ℤ => |f (toPlane y) - h (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0)) :
    f = h := by
  set ℓ : Plane →L[ℝ] ℝ := f - h with hℓ
  have hℓy : ∀ y : ℤ × ℤ, f (toPlane y) - h (toPlane y) = ℓ (toPlane y) := fun y => rfl
  simp only [hℓy] at H
  -- along the two coordinate axes the quotient is constant
  have haxis : ∀ e : ℤ × ℤ, e ≠ 0 → ℓ (toPlane e) = 0 := by
    intro e he
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) • e) := by
      intro m n hmn
      have h1 : ((m : ℤ) - n) • e = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.2 hmn
      rcases smul_eq_zero.1 h1 with h2 | h2
      · exact_mod_cast sub_eq_zero.1 h2
      · exact absurd h2 he
    have hcomp : Tendsto (fun n : ℕ => |ℓ (toPlane ((n : ℤ) • e))| / ‖toPlane ((n : ℤ) • e)‖) atTop
        (𝓝 0) := by
      refine H.comp ?_
      rw [← Nat.cofinite_eq_atTop]
      exact hinj.tendsto_cofinite
    have hne : ‖toPlane e‖ ≠ 0 := norm_ne_zero_iff.2 (toPlane_ne_zero he)
    have hconst : ∀ n : ℕ, 0 < n →
        |ℓ (toPlane ((n : ℤ) • e))| / ‖toPlane ((n : ℤ) • e)‖ = |ℓ (toPlane e)| / ‖toPlane e‖ := by
      intro n hn
      have hs : toPlane ((n : ℤ) • e) = (n : ℝ) • toPlane e := by
        ext i
        fin_cases i <;> simp [toPlane]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hs, map_smul, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, abs_of_pos hn']
      rw [mul_div_mul_left _ _ hn'.ne']
    have hlim : Tendsto (fun n : ℕ => |ℓ (toPlane e)| / ‖toPlane e‖) atTop (𝓝 0) :=
      hcomp.congr' ((eventually_gt_atTop 0).mono hconst)
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have h3 : |ℓ (toPlane e)| = 0 := by
      rcases div_eq_zero_iff.1 h0.symm with h4 | h4
      · exact h4
      · exact absurd h4 hne
    exact abs_eq_zero.1 h3
  have h0 := haxis (1, 0) (by simp)
  have h1 := haxis (0, 1) (by simp)
  have hℓ0 : ℓ = 0 := by
    ext1 x
    have hx : x = x 0 • toPlane (1, 0) + x 1 • toPlane (0, 1) := by
      ext i
      fin_cases i <;> simp [toPlane]
    rw [hx, map_add, map_smul, map_smul, h0, h1]
    simp
  exact sub_eq_zero.1 hℓ0

/-- The Busemann function of a path is unique: it is the limit of a fixed sequence of differences. -/
theorem isBusemann_unique {ω : Config} {g : ℕ → ℤ × ℤ} {B B' : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω g B)
    (hB' : IsBusemann ω g B') : B = B' := by
  funext x y
  exact tendsto_nhds_unique (hB x y) (hB' x y)

/-- A path has at most one asymptotic linear form: the Busemann function `B 0` is within `o(|y|)` of both. -/
theorem eq_of_busemannLinearTo {ω : Config} {g : ℕ → ℤ × ℤ} {ρ σ : Plane →L[ℝ] ℝ}
    (hρ : BusemannLinearTo ω g ρ) (hσ : BusemannLinearTo ω g σ) : ρ = σ := by
  obtain ⟨B, hB, hBρ⟩ := hρ
  obtain ⟨B', hB', hBσ⟩ := hσ
  obtain rfl := isBusemann_unique hB hB'
  refine eq_of_tendsto_lattice ρ σ ?_
  have hsum := hBρ.add hBσ
  rw [add_zero] at hsum
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
  rw [← add_div]
  gcongr
  calc |ρ (toPlane y) - σ (toPlane y)|
      = |(B 0 y - σ (toPlane y)) - (B 0 y - ρ (toPlane y))| := by
        congr 1
        ring
    _ ≤ |B 0 y - σ (toPlane y)| + |B 0 y - ρ (toPlane y)| := abs_sub _ _
    _ = |B 0 y - ρ (toPlane y)| + |B 0 y - σ (toPlane y)| := add_comm _ _

end AhlbergHoffman.Ordinary.AeTendstoToContactOfBusemannLinearToAux
