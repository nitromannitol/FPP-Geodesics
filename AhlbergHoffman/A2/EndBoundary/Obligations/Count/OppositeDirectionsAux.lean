/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmTrichotomy
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OppositeArmDirection
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmCovariance
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.CornersCountable
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique
public import AhlbergHoffman.A2.Prescribed.Main.AllRaysBusemannLinear
public import AhlbergHoffman.A2.PartA.DirAux
public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.R418.Sector.Bigeodesic
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Countable
public import Mathlib.Topology.Separation.Lemmas

/-!
# Helpers for `ae_opposite_singleton_directions`: the groups and the smooth singleton case

The groups of arms (corner directions, and nontrivial faces with a non-corner accumulation direction)
indexed by the countable type `OppDirGroup μ`; their covariance, direction and positivity properties; and
the deduction that the opposite arm of a smooth singleton arm has contact arc `{-u}`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- Index of the groups of arms: corner directions and supporting forms with a nontrivial contact arc. -/
@[expose] def OppDirGroup (μ : PlaneNorm) : Type :=
  {u : Plane // IsCornerDirection μ u} ⊕
    {r : Plane →L[ℝ] ℝ // IsSupporting μ r ∧ (contactArc μ r).Nontrivial}

/-- Membership of a path in the group `a`: directed to the corner `u`, or Busemann-linear to the form `r`
and with an accumulation direction that is not a corner. -/
@[expose] def oppDirGamma (μ : PlaneNorm) (a : OppDirGroup μ) (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  Sum.elim (fun u => dir g = {u.1})
    (fun r => BusemannLinearTo ω g r.1 ∧ ∃ v ∈ dir g, ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial) a

/-- The Borel variant of `oppDirGamma`: the non-corner direction is tested by "not directed to a corner". -/
@[expose] def oppDirGamma' (μ : PlaneNorm) (a : OppDirGroup μ) (ω : Config) (g : ℕ → ℤ × ℤ) : Prop :=
  Sum.elim (fun u => dir g = {u.1})
    (fun r => BusemannLinearTo ω g r.1 ∧ ¬ ∃ u, IsCornerDirection μ u ∧ dir g = {u}) a

/-- The compact set of possible directions of an arm of the group `a`. -/
@[expose] def oppDirK (μ : PlaneNorm) (a : OppDirGroup μ) : Set Plane :=
  Sum.elim (fun u => {u.1}) (fun r => contactArc μ r.1) a

theorem oppDirGroup_countable (μ : PlaneNorm) : Countable (OppDirGroup μ) := by
  have h1 : Countable {u : Plane // IsCornerDirection μ u} :=
    (Prescribed.countable_setOf_isCornerDirection μ).to_subtype
  have h2 : Countable {r : Plane →L[ℝ] ℝ // IsSupporting μ r ∧ (contactArc μ r).Nontrivial} :=
    (AhlbergHoffman.Convex.countable_setOf_nontrivial_contactArc μ.2).to_subtype
  unfold OppDirGroup
  infer_instance

theorem oppDirK_isCompact (μ : PlaneNorm) (a : OppDirGroup μ) : IsCompact (oppDirK μ a) := by
  rcases a with u | r
  · exact isCompact_singleton
  · exact AhlbergHoffman.Convex.isCompact_contactArc (μ := μ.1) r.1

theorem oppDirK_norm (μ : PlaneNorm) (a : OppDirGroup μ) : ∀ v ∈ oppDirK μ a, ‖v‖ = 1 := by
  rcases a with u | r
  · intro v hv
    rw [show v = u.1 from hv]
    exact u.2.1
  · intro v hv
    exact hv.1

theorem oppDir_norm_ne_zero (μ : PlaneNorm) {v : Plane} (hv : ‖v‖ = 1) : μ.1 v ≠ 0 := by
  intro h
  have := μ.2 v h
  rw [this, norm_zero] at hv
  exact zero_ne_one hv

theorem oppDirK_pos (μ : PlaneNorm) (a : OppDirGroup μ) :
    ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ oppDirK μ a, 0 < ρ v := by
  rcases a with u | r
  · refine ⟨innerSL ℝ u.1, fun v hv => ?_⟩
    rw [show v = u.1 from hv, innerSL_apply_apply, real_inner_self_eq_norm_sq, u.2.1]
    norm_num
  · refine ⟨r.1, fun v hv => ?_⟩
    have h1 : μ.1 v ≠ 0 := oppDir_norm_ne_zero μ hv.1
    have h2 : 0 < μ.1 v := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm h1)
    rw [← hv.2]
    exact h2

/-- Group membership is invariant under lattice shifts of escaping paths. -/
theorem oppDirGamma_latticeShift (μ : PlaneNorm) (a : OppDirGroup μ) (ω : Config) (z : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) (hg : Tendsto g atTop cofinite) :
    oppDirGamma μ a (latticeShift z ω) (fun k => g k - z) ↔ oppDirGamma μ a ω g := by
  obtain ⟨hd, hbl, -, -⟩ := arm_properties_latticeShift ω z
  rcases a with u | r
  · show dir (fun k => g k - z) = {u.1} ↔ dir g = {u.1}
    rw [hd g hg]
  · show (BusemannLinearTo (latticeShift z ω) (fun k => g k - z) r.1 ∧
        ∃ v ∈ dir (fun k => g k - z), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial) ↔
      (BusemannLinearTo ω g r.1 ∧ ∃ v ∈ dir g, ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial)
    rw [hd g hg, hbl g r.1]

/-- Both arms of a bigeodesic through `o` are rays from `o`: the forward one. -/
theorem oppDir_fwd_mem_rays {ω : Config} {q : ℤ → ℤ × ℤ} {o : ℤ × ℤ} (h0 : q 0 = o)
    (hb : IsBigeodesic ω q) : (fun k : ℕ => q (k : ℤ)) ∈ rays ω o := by
  have := Bigeo.upperArm_mem_rays hb
  rw [h0] at this
  exact this

/-- Both arms of a bigeodesic through `o` are rays from `o`: the backward one. -/
theorem oppDir_bwd_mem_rays {ω : Config} {q : ℤ → ℤ × ℤ} {o : ℤ × ℤ} (h0 : q 0 = o)
    (hb : IsBigeodesic ω q) : (fun k : ℕ => q (-(k : ℤ))) ∈ rays ω o := by
  have := Bigeo.lowerArm_mem_rays hb
  rw [h0] at this
  exact this

/-- The direction set of a ray Busemann-linear to `r` lies in the contact arc of `r`. -/
theorem oppDir_dir_subset_of_root {P : Measure Config} {μ : PlaneNorm} {ω : Config}
    (hroot : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃! ρ : Plane →L[ℝ] ℝ, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    {y : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω y) {r : Plane →L[ℝ] ℝ}
    (hr : BusemannLinearTo ω g r) : dir g ⊆ contactArc μ r := by
  obtain ⟨ρ, ⟨-, -, hρ, hd⟩, -⟩ := hroot y g hg
  rw [Prescribed.busemannLinearTo_unique ω g r ρ hr hρ]
  exact hd

theorem oppDirGamma_dir_subset {P : Measure Config} {μ : PlaneNorm} {ω : Config}
    (hroot : ∀ y : ℤ × ℤ, ∀ g ∈ rays ω y, ∃! ρ : Plane →L[ℝ] ℝ, ρ ∈ slopeSet P ∧ IsSupporting μ ρ ∧
        BusemannLinearTo ω g ρ ∧ dir g ⊆ contactArc μ ρ)
    {y : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω y) (a : OppDirGroup μ)
    (h : oppDirGamma μ a ω g) : dir g ⊆ oppDirK μ a := by
  rcases a with u | r
  · have h' : dir g = {u.1} := h
    rw [h']
    exact subset_rfl
  · exact oppDir_dir_subset_of_root hroot hg h.1

/-- The three-arm exclusion hypothesis of `ae_opposite_singleton_directions`, in the language of the groups. -/
theorem oppDir_not_forall_gamma (μ : PlaneNorm) (ω : Config) (arm : Fin 3 → ℕ → ℤ × ℤ)
    (h : ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧ ∀ i, dir (arm i) = {u}) ∨
      ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (arm i) r ∧
        ∃ v ∈ dir (arm i), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (a : OppDirGroup μ) : ¬ ∀ i, oppDirGamma μ a ω (arm i) := by
  intro hall
  rcases a with u | r
  · exact h (Or.inl ⟨u.1, u.2.2.2, fun i => hall i⟩)
  · exact h (Or.inr ⟨r.1, fun i => hall i⟩)

/-- On a ray, the existence of a non-corner accumulation direction is the same as not being directed to
a single corner. -/
theorem oppDir_exists_nonCorner_iff (μ : PlaneNorm) {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    (∃ v ∈ dir g, ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial) ↔
      ¬ ∃ u, IsCornerDirection μ u ∧ dir g = {u} := by
  constructor
  · rintro ⟨v, hv, hnc⟩ ⟨u, hu, hd⟩
    rw [hd, mem_singleton_iff] at hv
    subst hv
    exact hnc hu.2.2
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨u₀, hu₀⟩, -, hconn⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hω hg
    have hsub : dir g ⊆ {u | IsCornerDirection μ u} := by
      intro v hv
      have hv1 : ‖v‖ = 1 := hv.1
      have hne : μ.1 v ≠ 0 := oppDir_norm_ne_zero μ hv1
      refine ⟨hv1, ?_, hcon v hv⟩
      rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg (apply_nonneg _ _), inv_mul_cancel₀ hne]
    have hss : (dir g).Subsingleton :=
      Set.Countable.isTotallyDisconnected (Prescribed.countable_setOf_isCornerDirection μ) (dir g) hsub
        hconn.isPreconnected
    exact h ⟨u₀, hsub hu₀, hss.eq_singleton_of_mem hu₀⟩

/-- The form `-ρ'` is supporting when `ρ'` is. -/
theorem oppDir_isSupporting_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ} (h : IsSupporting μ ρ) :
    IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := h
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp1, by simp [hp2], fun q hq => ?_⟩
  have := hp3 (-q) (by rw [map_neg_eq_map]; exact hq)
  simpa using this

/-- If `ρ` is the only support at `u` and `ρ'` is a supporting form touching the unit sphere at `-u`, then
the contact arc of `ρ'` is `{-u}`. -/
theorem oppDir_contactArc_eq_neg {μ : PlaneNorm} {ρ ρ' : Plane →L[ℝ] ℝ} {u : Plane}
    (hu1 : ‖u‖ = 1) (hu : contactArc μ ρ = {u}) (hs : supportSet μ ((μ.1 u)⁻¹ • u) = {ρ})
    (hρ' : IsSupporting μ ρ') (hneg : -u ∈ contactArc μ ρ') : contactArc μ ρ' = {-u} := by
  have hμu : μ.1 u ≠ 0 := oppDir_norm_ne_zero μ hu1
  have hρ'u : ρ' u = -μ.1 u := by
    have := hneg.2
    rw [map_neg_eq_map, map_neg] at this
    linarith
  have hmem : -ρ' ∈ supportSet μ ((μ.1 u)⁻¹ • u) := by
    refine ⟨oppDir_isSupporting_neg hρ', ?_⟩
    simp [hρ'u, hμu]
  rw [hs, mem_singleton_iff, neg_eq_iff_eq_neg] at hmem
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    have hx : -x ∈ contactArc μ ρ := by
      refine ⟨by rw [norm_neg]; exact hx1, ?_⟩
      rw [map_neg_eq_map, hx2, hmem]
      simp
    rw [hu, mem_singleton_iff, neg_eq_iff_eq_neg] at hx
    exact hx
  · intro hx
    rw [mem_singleton_iff] at hx
    rw [hx]
    exact hneg

/-- The opposite arm of a smooth singleton arm has contact arc `{-u}`. -/
theorem oppDir_contactArc_backward {μ : PlaneNorm} {ω : Config} (hω : IsShapeConfig μ ω)
    {q : ℤ → ℤ × ℤ} (hinj : Function.Injective q) (hbi : IsBigeodesic ω q)
    {ρ ρ' : Plane →L[ℝ] ℝ} {u : Plane}
    (hl : BusemannLinearTo ω (fun k : ℕ => q (k : ℤ)) ρ) (hρ' : IsSupporting μ ρ')
    (hd' : dir (fun k : ℕ => q (-(k : ℤ))) ⊆ contactArc μ ρ')
    (hu : contactArc μ ρ = {u}) (hs : supportSet μ ((μ.1 u)⁻¹ • u) = {ρ}) :
    contactArc μ ρ' = {-u} := by
  have hsub := dir_oppositeArm_subset_neg μ ω hω q hinj hbi ρ hl u hu
  obtain ⟨⟨h, hh⟩, -, -⟩ := PartA.dir_nonempty_isCompact_isConnected_aux hω.1
    (oppDir_bwd_mem_rays rfl hbi)
  have hu1 : ‖u‖ = 1 := by
    have : u ∈ contactArc μ ρ := by rw [hu]; exact mem_singleton u
    exact this.1
  have hneg : -u ∈ contactArc μ ρ' := by
    have := hsub h hh
    rw [← this]
    exact hd' hh
  exact oppDir_contactArc_eq_neg hu1 hu hs hρ' hneg

end AhlbergHoffman.A2.EndBoundary
