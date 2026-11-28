/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Order

/-!
# Covariance of the extremes

Translating the environment translates geodesic rays (`mem_rays_envAct_iff`), directedness is a
property of tails (`isDirectedIn_add_iff`), and the end order is translation invariant
(`below_add_iff`). Hence the upper extreme is covariant: `G⁺(τ_z ω, x) = G⁺(ω, x + z) - z` on the
regular event (`upper_envAct`). This is the covariance that the intrinsic definition gives,
pathwise.

Also: suffixes of rays are rays (`mem_rays_suffix`), and directedness passes to suffixes.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology

namespace AhlbergHoffman.R418.Trap

open Exist (wt)

variable {ω : Config} {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} {F : Frame}

/-! ### Rays of a translated environment -/

theorem wt_envAct (z : ℤ × ℤ) (ω : Config) (u v : ℤ × ℤ) :
    wt (envAct z ω) u v = wt ω (u + z) (v + z) := by
  by_cases h : grid.Adj u v
  · have h' : grid.Adj (u + z) (v + z) := (Bridge.shiftIso z).map_adj_iff.2 h
    simp only [wt, h, h', dite_true]
    have e : envAct z ω ⟨s(u, v), h⟩ = ω (Bridge.edgeShift z ⟨s(u, v), h⟩) :=
      Shape.shift_apply_apply z ω _
    rw [e]
    congr 2
  · have h' : ¬ grid.Adj (u + z) (v + z) := fun h' => h ((Bridge.shiftIso z).map_adj_iff.1 h')
    simp [wt, h, h']

theorem mem_rays_envAct_iff (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    g ∈ rays (envAct z ω) x ↔ (fun n => g n + z) ∈ rays ω (x + z) := by
  simp only [rays, mem_ofPred_eq, Exist.isRay_iff, passageTime_envAct, wt_envAct]
  constructor
  · rintro ⟨h0, hadj, hs⟩
    exact ⟨by rw [h0], fun k => (Bridge.shiftIso z).map_adj_iff.2 (hadj k), hs⟩
  · rintro ⟨h0, hadj, hs⟩
    exact ⟨add_right_cancel h0, fun k => (Bridge.shiftIso z).map_adj_iff.1 (hadj k), hs⟩

/-! ### Directedness of translates -/

theorem norm_unitDir_sub_le {a b : Plane} (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv,
      norm_norm]
    rw [inv_mul_cancel₀ hb'.ne', le_div_iff₀ hb']
    linarith
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by
    rw [inv_sub_inv ha'.ne' hb'.ne', abs_div, abs_of_pos (mul_pos ha' hb')]
    field_simp
  rw [h1]
  have h2 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  rw [inv_mul_eq_div, ← add_div, div_le_div_iff_of_pos_right hb']
  linarith

/-- Directedness in a compact nonempty set is a property of tails up to translation. -/
theorem isDirectedIn_add_iff {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty) (z : ℤ × ℤ)
    {g : ℕ → ℤ × ℤ} : IsDirectedIn S (fun n => g n + z) ↔ IsDirectedIn S g := by
  -- both directions are translation by `±z`
  suffices key : ∀ (w : ℤ × ℤ) (f : ℕ → ℤ × ℤ), IsDirectedIn S f →
      IsDirectedIn S (fun n => f n + w) by
    refine ⟨fun h => ?_, key z g⟩
    have := key (-z) _ h
    simpa using this
  intro w f hf
  have hesc : Tendsto (fun n => f n + w) atTop cofinite :=
    (Equiv.addRight w).injective.tendsto_cofinite.comp hf.1
  refine ⟨hesc, (tendsto_nhdsSet_iff_infDist hS hne).2 ?_⟩
  have h1 := (tendsto_nhdsSet_iff_infDist hS hne).1 hf.2
  have hn : Tendsto (fun n => ‖toPlane (f n)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hf.1
  have hd : Tendsto (fun n => 2 * ‖toPlane w‖ / ‖toPlane (f n)‖) atTop (𝓝 0) := by
    have := hn.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using this.const_mul (2 * ‖toPlane w‖)
  refine squeeze_zero' (Eventually.of_forall fun n => infDist_nonneg) ?_ (by simpa using h1.add hd)
  filter_upwards [hf.1.eventually (eventually_cofinite_ne 0)] with n hn
  refine (infDist_le_infDist_add_dist (y := unitDir (f n))).trans (add_le_add le_rfl ?_)
  rw [dist_eq_norm, Frame.unitDir_eq, Frame.unitDir_eq]
  refine (norm_unitDir_sub_le (Shape.toPlane_ne_zero hn)).trans (le_of_eq ?_)
  rw [toPlane_add, add_sub_cancel_left]

/-- Translates of rays directed in `S_ρ`. -/
theorem isDirectedIn_contactArc_add_iff (hρ : IsSupporting μ ρ) (z : ℤ × ℤ)
    {g : ℕ → ℤ × ℤ} : IsDirectedIn (contactArc μ ρ) (fun n => g n + z) ↔
      IsDirectedIn (contactArc μ ρ) g :=
  isDirectedIn_add_iff (Convex.isCompact_contactArc (μ := μ.1) ρ)
    (Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hρ) z

theorem mem_directedRays_envAct_iff (hρ : IsSupporting μ ρ) (z : ℤ × ℤ) (ω : Config)
    (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    g ∈ directedRays (envAct z ω) (contactArc μ ρ) x ↔
      (fun n => g n + z) ∈ directedRays ω (contactArc μ ρ) (x + z) := by
  simp only [directedRays, mem_ofPred_eq, mem_rays_envAct_iff, isDirectedIn_contactArc_add_iff hρ]

/-! ### The end order is translation invariant -/

theorem firstHit_add (f : ℕ → ℤ × ℤ) (v : ℤ × ℤ) (M : ℤ) :
    Planar.firstHit (fun n => f n + v) (M + v.1) = Planar.firstHit f M + v := by
  simp only [Planar.firstHit, Prod.fst_add, add_left_inj]

theorem eventuallyBelow_add_iff (f g : ℕ → ℤ × ℤ) (v : ℤ × ℤ) :
    Planar.EventuallyBelow (fun n => f n + v) (fun n => g n + v) ↔
      Planar.EventuallyBelow f g := by
  have key : ∀ (f g : ℕ → ℤ × ℤ) (v : ℤ × ℤ), Planar.EventuallyBelow f g →
      Planar.EventuallyBelow (fun n => f n + v) (fun n => g n + v) := by
    intro f g v h
    unfold Planar.EventuallyBelow at h ⊢
    have ht : Tendsto (fun M : ℤ => M - v.1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [ht.eventually h] with M hM
    have e1 := firstHit_add f v (M - v.1)
    have e2 := firstHit_add g v (M - v.1)
    rw [sub_add_cancel] at e1 e2
    rw [e1, e2, Prod.snd_add, Prod.snd_add]
    linarith
  refine ⟨fun h => ?_, key f g v⟩
  have := key _ _ (-v) h
  simpa using this

theorem below_add_iff (g h : ℕ → ℤ × ℤ) (z : ℤ × ℤ) :
    Below F (fun n => g n + z) (fun n => h n + z) ↔ Below F g h := by
  unfold Below
  have e1 : (F.R ∘ fun n => g n + z) = fun n => (F.R ∘ g) n + F.R z := by
    funext n; simp [map_add]
  have e2 : (F.R ∘ fun n => h n + z) = fun n => (F.R ∘ h) n + F.R z := by
    funext n; simp [map_add]
  rw [e1, e2, eventuallyBelow_add_iff]

/-! ### Covariance of the upper extreme -/

theorem isTop_envAct_iff (hρ : IsSupporting μ ρ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) :
    IsTop F μ ρ (envAct z ω) x g ↔ IsTop F μ ρ ω (x + z) (fun n => g n + z) := by
  unfold IsTop
  rw [mem_directedRays_envAct_iff hρ]
  constructor
  · rintro ⟨hg, hmax⟩
    refine ⟨hg, fun h hh => ?_⟩
    have hh' : (fun n => h n - z) ∈ directedRays (envAct z ω) (contactArc μ ρ) x := by
      rw [mem_directedRays_envAct_iff hρ]; simpa using hh
    rcases hmax _ hh' with e | e
    · left; funext n; have := congrFun e n; rw [← this]; simp
    · right
      rw [← below_add_iff (z := z)] at e
      simpa using e
  · rintro ⟨hg, hmax⟩
    refine ⟨hg, fun h hh => ?_⟩
    rw [mem_directedRays_envAct_iff hρ] at hh
    rcases hmax _ hh with e | e
    · left; funext n; have := congrFun e n; simpa using this
    · right; exact (below_add_iff h g z).1 e

/-- **Covariance of the upper extreme**: `G⁺(τ_z ω, x) = G⁺(ω, x + z) - z` on the regular
event. -/
theorem upper_envAct {B : Barriers μ ρ F} (hreg : Regular B ω) (z x : ℤ × ℤ) :
    upper F μ ρ (envAct z ω) x = fun n => upper F μ ρ ω (x + z) n - z := by
  refine upper_eq ((isTop_envAct_iff B.supp z ω x _).2 ?_)
  simpa using isTop_upper hreg (x + z)

/-! ### Suffixes -/

theorem mem_rays_suffix {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) (j : ℕ) :
    (fun n => g (j + n)) ∈ rays ω (g j) := by
  obtain ⟨-, hr⟩ := hg
  refine ⟨rfl, ?_⟩
  rw [Exist.isRay_iff] at hr ⊢
  refine ⟨fun k => by simpa [add_assoc] using hr.1 (j + k), fun i n => ?_⟩
  simpa [add_assoc] using hr.2 (j + i) n

theorem isDirectedIn_suffix {S : Set Plane} {g : ℕ → ℤ × ℤ} (hg : IsDirectedIn S g) (j : ℕ) :
    IsDirectedIn S (fun n => g (j + n)) := by
  have ht : Tendsto (fun n : ℕ => j + n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  exact ⟨hg.1.comp ht, hg.2.comp ht⟩

theorem mem_directedRays_suffix {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hg : g ∈ directedRays ω (contactArc μ ρ) x) (j : ℕ) :
    (fun n => g (j + n)) ∈ directedRays ω (contactArc μ ρ) (g j) :=
  ⟨mem_rays_suffix hg.1 j, isDirectedIn_suffix hg.2 j⟩

end AhlbergHoffman.R418.Trap
