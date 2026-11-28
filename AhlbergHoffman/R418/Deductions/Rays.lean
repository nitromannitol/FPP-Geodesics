/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.Statements.Realized
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.BiDir
public import Mathlib.Analysis.Real.Cardinality

/-!
# Conclusions of the main theorem about rays

* `Deductions.all_rays_linear` and the realization clause of `Deductions.realized_eq`:
  the `allrays` theorem at the root `0`;
* fixed functional, `Deductions.unique_at_support`: on the event of the sector theorem for the
  fixed `ρ`, a ray from `0` with Busemann slope `ρ` is directed in `S_ρ` (the `rayb` lemma), hence is
  the selected ray `G_ρ(0)`;
* `Deductions.card_rays`: on the event of the `allrays` theorem, distinct supporting functionals are
  realized by distinct rays at every root, there are continuum many supports, and at most continuum
  many paths;
* `Deductions.no_disjoint_rays_no_bigeodesic`: for a fixed unit `u`, a ray with `u` as an
  accumulation direction has the unique support `ρ_u` at `u` as its slope, so it is directed in
  `S_{ρ_u}` and is the selected ray at its root; two such rays coalesce, and an end of a bigeodesic
  with this property is excluded by part (d) of the sector theorem.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.R418.Deductions

/-- **Every ray has a linear Busemann function** (the `allrays` theorem at the root `0`). -/
theorem all_rays_linear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∃ ρ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
      dir g ⊆ contactArc μ ρ := by
  filter_upwards [Allrays.allrays hP hμ (smooth hP hμ)] with ω h
  exact (h 0).1

/-- **Realization** (the `allrays` theorem at the root `0`): every supporting functional is
realized, and realized functionals are supporting by definition. -/
theorem realized_eq (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, realized μ ω = {ρ | IsSupporting μ ρ} := by
  filter_upwards [Allrays.allrays hP hμ (smooth hP hμ)] with ω h
  ext ρ
  exact ⟨fun hρ => hρ.1, fun hρ => ⟨hρ, (h 0).2 ρ hρ⟩⟩

/-- **Fixed functional**: for a fixed supporting `ρ`, almost surely at
most one ray from `0` has Busemann function asymptotic to `ρ`. -/
theorem unique_at_support (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (ρ : Plane →L[ℝ] ℝ) (hρ : IsSupporting μ ρ) :
    ∀ᵐ ω ∂P, ∀ g ∈ rays ω 0, ∀ h ∈ rays ω 0,
      BusemannLinearTo ω g ρ → BusemannLinearTo ω h ρ → g = h := by
  obtain ⟨G, -, hG⟩ := Sector.sector hP hμ (smooth hP hμ) hρ
  filter_upwards [hG, AhlbergHoffman.ae_pos_and_existsUnique_geodesic P hP, hμ]
    with ω hs hu hshape g hg h hh hgρ hhρ
  rw [hs.unique 0 g ⟨hg, isDirectedIn_of_busemannLinearTo hu.1 hshape hg.2 hgρ⟩,
    hs.unique 0 h ⟨hh, isDirectedIn_of_busemannLinearTo hu.1 hshape hh.2 hhρ⟩]

/-- A continuum of distinct supporting functionals: the supports with normal directions
`(1, t) / |(1, t)|`, `t ∈ ℝ`. -/
theorem exists_injective_isSupporting (μ : PlaneNorm) :
    ∃ σ : ℝ → (Plane →L[ℝ] ℝ), (∀ t, IsSupporting μ (σ t)) ∧ Function.Injective σ := by
  have hv0 : ∀ t : ℝ, (!₂[1, t] : Plane) ≠ 0 := fun t h => by
    have := congrArg (fun w : Plane => w 0) h
    simp at this
  have ha : ∀ t : ℝ, ‖‖(!₂[1, t] : Plane)‖⁻¹ • (!₂[1, t] : Plane)‖ = 1 := fun t => by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 t))
  have hainj : Function.Injective fun t : ℝ => ‖(!₂[1, t] : Plane)‖⁻¹ • (!₂[1, t] : Plane) := by
    intro s t h
    have h0 := congrArg (fun w : Plane => w 0) h
    have h1 := congrArg (fun w : Plane => w 1) h
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0 h1
    rw [h0] at h1
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 (hv0 t))) h1
  choose σ hσ hσa using fun t => Convex.exists_isSupporting_normalDir μ.2 (ha t)
  refine ⟨σ, hσ, fun s t h => hainj ?_⟩
  simp only
  rw [← hσa s, ← hσa t, h]

/-- At most continuum many paths in `ℤ²`. -/
theorem mk_paths : Cardinal.mk (ℕ → ℤ × ℤ) = Cardinal.continuum := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_eq_aleph0 (ℤ × ℤ),
    Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]

/-- **Continuum many rays**: almost surely, simultaneously at all roots, there are
continuum many rays. -/
theorem card_rays (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.mk (rays ω x) = Cardinal.continuum := by
  obtain ⟨μ, hμ⟩ := AhlbergHoffman.exists_isShapeNorm P hP
  have hsm := smooth hP hμ
  obtain ⟨σ, hσ, hσinj⟩ := exists_injective_isSupporting μ
  filter_upwards [Allrays.allrays hP hμ hsm, AhlbergHoffman.ae_pos_and_existsUnique_geodesic P hP,
    hμ] with ω ha hu hshape x
  refine le_antisymm ((Cardinal.mk_set_le _).trans mk_paths.le) ?_
  choose r hr hrl using fun t => (ha x).2 (σ t) (hσ t)
  rw [← Cardinal.mk_real]
  refine Cardinal.mk_le_of_injective (f := fun t => (⟨r t, hr t⟩ : rays ω x)) fun s t hst => ?_
  have hst' : r s = r t := congrArg Subtype.val hst
  refine hσinj (eq_of_busemannLinearTo hsm hu.1 hshape (hr s).2 (hrl s) ?_)
  rw [hst']
  exact hrl t

/-- A cluster point of `f : ℤ → X` along the cofinite filter is a cluster point along one of the
two ends. -/
theorem mapClusterPt_int_cofinite {X : Type*} [TopologicalSpace X] {f : ℤ → X} {u : X}
    (h : MapClusterPt u cofinite f) :
    MapClusterPt u atTop (fun n : ℕ => f n) ∨ MapClusterPt u atTop (fun n : ℕ => f (-n)) := by
  rw [MapClusterPt, Int.cofinite_eq, Filter.map_sup, clusterPt_sup] at h
  rcases h with h | h
  · right
    have hle : (atBot : Filter ℤ) ≤ map (fun n : ℕ => -(n : ℤ)) atTop := by
      intro S hS
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hS
      obtain ⟨N, hN⟩ := hS
      rw [Filter.mem_atBot_sets]
      refine ⟨-(N : ℤ), fun b hb => ?_⟩
      have h1 := hN (-b).toNat (by omega)
      simp only [Set.mem_preimage] at h1
      rwa [show -(((-b).toNat : ℕ) : ℤ) = b by omega] at h1
    refine h.mono ?_
    calc map f atBot ≤ map f (map (fun n : ℕ => -(n : ℤ)) atTop) := Filter.map_mono hle
      _ = map (fun n : ℕ => f (-n)) atTop := by rw [Filter.map_map]; rfl
  · left
    have e : map (fun n : ℕ => f n) atTop = map f atTop := by
      rw [← Nat.map_cast_int_atTop, Filter.map_map]
      rfl
    rw [MapClusterPt, e]
    exact h

/-- **No disjoint rays and no bigeodesic**: for a fixed unit direction `u`, almost surely there are neither
two disjoint rays with `u` as an accumulation direction nor a bigeodesic with `u` as an
accumulation direction. -/
theorem no_disjoint_rays_no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (u : Plane) (hu : ‖u‖ = 1) :
    ∀ᵐ ω ∂P,
      (¬ ∃ (x y : ℤ × ℤ) (g h : ℕ → ℤ × ℤ), g ∈ rays ω x ∧ h ∈ rays ω y ∧
          Disjoint (range g) (range h) ∧ u ∈ dir g ∧ u ∈ dir h) ∧
      (¬ ∃ g : ℤ → ℤ × ℤ, IsBigeodesic ω g ∧ u ∈ biDir g) := by
  obtain ⟨μ, hμ⟩ := AhlbergHoffman.exists_isShapeNorm P hP
  have hsm := smooth hP hμ
  -- `ρ_u`, the (unique) support at `u`
  obtain ⟨ρ, hρ, huρ⟩ := exists_isSupporting_mem_contactArc (μ := μ) hu
  obtain ⟨G, -, hG⟩ := Sector.sector hP hμ hsm hρ
  filter_upwards [Allrays.allrays hP hμ hsm, hG, AhlbergHoffman.ae_pos_and_existsUnique_geodesic P hP]
    with ω ha hs hpos
  -- a ray with `u` as an accumulation direction is directed in `S_{ρ_u}`
  have key : ∀ x (g : ℕ → ℤ × ℤ), g ∈ rays ω x → u ∈ dir g → IsDirectedIn (contactArc μ ρ) g := by
    intro x g hg hug
    obtain ⟨σ, hσ, -, hsub⟩ := (ha x).1 g hg
    rw [eq_of_mem_contactArc hsm hσ hρ (hsub hug) huρ] at hsub
    exact isDirectedIn_of_dir_subset (tendsto_cofinite_of_isRay hpos.1 hg.2) hsub
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, g, h, hg, hh, hdisj, hug, huh⟩
    have e1 := hs.unique x g ⟨hg, key x g hg hug⟩
    have e2 := hs.unique y h ⟨hh, key y h hh huh⟩
    obtain ⟨a, b, hab⟩ := hs.coalesce x y
    refine Set.disjoint_left.1 hdisj (Set.mem_range_self a) ⟨b, ?_⟩
    rw [e1, e2]
    simpa using (hab 0).symm
  · rintro ⟨g, hg, hu', hcl⟩
    rcases mapClusterPt_int_cofinite hcl with hc | hc
    · -- the forward end
      have hr : (fun n : ℕ => g n) ∈ rays ω (g 0) := ⟨by simp, by simpa using hg 0⟩
      exact (hs.no_bigeodesic g hg).1 (key _ _ hr ⟨hu', hc⟩)
    · -- the backward end, the forward end of the reversal
      have hr : (fun n : ℕ => g (-n)) ∈ rays ω (g 0) :=
        ⟨by simp, by simpa using Sector.isBigeodesic_neg hg 0⟩
      exact (hs.no_bigeodesic g hg).2 (key _ _ hr ⟨hu', hc⟩)

end AhlbergHoffman.R418.Deductions
