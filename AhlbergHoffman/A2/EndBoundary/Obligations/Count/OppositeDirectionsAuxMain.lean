/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OppositeDirectionsAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.NoLineBetweenGroups
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmEvents
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent

/-!
# Assembly for `ae_opposite_singleton_directions`

The Borel events of the groups, the exclusion of a line with its two arms in two prescribed groups
(countably many pairs), and the case analysis on the arm trichotomy.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- The Borel variant of group membership defines a measurable event. -/
theorem oppDirGamma'_measurableSet (μ : PlaneNorm) (a : OppDirGroup μ) (g : Config → ℕ → ℤ × ℤ)
    (hg : ∀ k, Measurable fun ω => g ω k) : MeasurableSet {ω | oppDirGamma' μ a ω (g ω)} := by
  obtain ⟨h1, h2, -⟩ := measurableSet_arm_events g hg
  rcases a with u | r
  · exact h1 u.1
  · have hc : MeasurableSet {ω | ∃ u, IsCornerDirection μ u ∧ dir (g ω) = {u}} := by
      have := MeasurableSet.biUnion (Prescribed.countable_setOf_isCornerDirection μ)
        (fun u _ => h1 u)
      convert this using 1
      ext ω
      simp
    exact (h2 r.1).inter hc.compl

/-- On a ray of a metric configuration the Borel variant agrees with group membership. -/
theorem oppDirGamma'_iff (μ : PlaneNorm) (a : OppDirGroup μ) {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω x) :
    oppDirGamma' μ a ω g ↔ oppDirGamma μ a ω g := by
  rcases a with u | r
  · exact Iff.rfl
  · exact and_congr_right fun _ => (oppDir_exists_nonCorner_iff μ hω hg).symm

/-- Alternative of the arm trichotomy: the arm lies in a group, or is a smooth singleton. -/
theorem oppDir_group_or_smooth {μ : PlaneNorm} {ω : Config} {g : ℕ → ℤ × ℤ}
    {ρ : Plane →L[ℝ] ℝ} (hρs : IsSupporting μ ρ) (hρl : BusemannLinearTo ω g ρ)
    (h : (∃ u : Plane, IsCornerDirection μ u ∧ dir g = {u}) ∨
      ((contactArc μ ρ).Nontrivial ∧ ∃ v ∈ dir g, ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial) ∨
      (∃ u : Plane, contactArc μ ρ = {u} ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {ρ} ∧ dir g = {u})) :
    (∃ a : OppDirGroup μ, oppDirGamma μ a ω g) ∨
      ∃ u : Plane, contactArc μ ρ = {u} ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {ρ} ∧ dir g = {u} := by
  rcases h with ⟨u, hu, hd⟩ | ⟨hnt, hv⟩ | hs
  · exact Or.inl ⟨Sum.inl ⟨u, hu⟩, hd⟩
  · exact Or.inl ⟨Sum.inr ⟨ρ, hρs, hnt⟩, hρl, hv⟩
  · exact Or.inr hs

/-- Almost surely no line has its forward arm in the group `a` and its backward arm in the group `b`. -/
theorem oppDir_ae_no_line (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o →
      q ω o 0 = o ∧ Function.Injective (q ω o) ∧ IsBigeodesic ω (q ω o))
    (hthree : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => q ω (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => q ω (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => q ω (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (a b : OppDirGroup μ) :
    ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o →
      ¬ (oppDirGamma μ a ω (fun k : ℕ => q ω o k) ∧
        oppDirGamma μ b ω (fun k : ℕ => q ω o (-(k : ℤ)))) := by
  have hroot := Prescribed.Main.all_rays_busemann_linear P hP μ hμ
  refine ae_no_line_with_arms_in_two_groups P hP q hqc hql (oppDirGamma μ a) (oppDirGamma μ b)
    (oppDirK μ a) (oppDirK μ b) ?_ (fun ω z g hg => oppDirGamma_latticeShift μ a ω z g hg)
    (fun ω z g hg => oppDirGamma_latticeShift μ b ω z g hg) (oppDirK_isCompact μ a)
    (oppDirK_isCompact μ b) (oppDirK_norm μ a) (oppDirK_norm μ b) (oppDirK_pos μ a)
    (oppDirK_pos μ b) ?_ ?_ ?_
  · intro o
    have hS' : MeasurableSet {ω | IsOccupied ω o ∧
        oppDirGamma' μ a ω (fun k : ℕ => q ω o k) ∧
        oppDirGamma' μ b ω (fun k : ℕ => q ω o (-(k : ℤ)))} :=
      (measurableSet_isOccupied o).inter
        ((oppDirGamma'_measurableSet μ a _ (fun k => hqm o k)).inter
          (oppDirGamma'_measurableSet μ b _ (fun k => hqm o (-(k : ℤ)))))
    refine hS'.nullMeasurableSet.congr ?_
    filter_upwards [hql, ae_isShapeConfig P hP hμ] with ω hq hsh
    refine propext ?_
    by_cases ho : IsOccupied ω o
    · obtain ⟨h0, -, hbi⟩ := hq o ho
      exact and_congr_right fun _ => and_congr (oppDirGamma'_iff μ a hsh.1 (oppDir_fwd_mem_rays h0 hbi))
        (oppDirGamma'_iff μ b hsh.1 (oppDir_bwd_mem_rays h0 hbi))
    · exact ⟨fun h => absurd h.1 ho, fun h => absurd h.1 ho⟩
  · filter_upwards [hql, hroot] with ω hq hr o ho
    obtain ⟨h0, -, hbi⟩ := hq o ho
    exact ⟨fun h => oppDirGamma_dir_subset hr.1 (oppDir_fwd_mem_rays h0 hbi) a h,
      fun h => oppDirGamma_dir_subset hr.1 (oppDir_bwd_mem_rays h0 hbi) b h⟩
  · filter_upwards [hthree] with ω h o s ho hs hnc
    exact oppDir_not_forall_gamma μ ω (fun i k => q ω (o i) (s i * k)) (h o s ho hs hnc) a
  · filter_upwards [hthree] with ω h o s ho hs hnc
    exact oppDir_not_forall_gamma μ ω (fun i k => q ω (o i) (s i * k)) (h o s ho hs hnc) b

/-- **Assembly** of `ae_opposite_singleton_directions`. -/
theorem oppDir_main (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq)
    (hthree : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => q ω (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => q ω (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => q ω (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial)) :
    ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → ∃ (v : Plane) (r₁ r₂ : Plane →L[ℝ] ℝ),
      contactArc μ r₁ = {v} ∧ contactArc μ r₂ = {-v} ∧
      BusemannLinearTo ω (fun k : ℕ => q ω o k) r₁ ∧ BusemannLinearTo ω (fun k : ℕ => q ω o (-(k : ℤ))) r₂ := by
  have hql3 : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o →
      q ω o 0 = o ∧ Function.Injective (q ω o) ∧ IsBigeodesic ω (q ω o) :=
    hql.mono fun ω h o ho => by
      obtain ⟨a, b, c, -⟩ := h o ho
      exact ⟨a, b, c⟩
  have hpairs : ∀ᵐ ω ∂P, ∀ a b : OppDirGroup μ, ∀ o, IsOccupied ω o →
      ¬ (oppDirGamma μ a ω (fun k : ℕ => q ω o k) ∧
        oppDirGamma μ b ω (fun k : ℕ => q ω o (-(k : ℤ)))) := by
    have := oppDirGroup_countable μ
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    exact oppDir_ae_no_line P hP μ hμ q hqm hqc hql3 hthree a b
  filter_upwards [ae_isShapeConfig P hP hμ, Prescribed.Main.all_rays_busemann_linear P hP μ hμ,
    hql3, hpairs] with ω hsh hroot hqω hp o ho
  obtain ⟨h0, hinj, hbi⟩ := hqω o ho
  have hf := oppDir_fwd_mem_rays h0 hbi
  have hb := oppDir_bwd_mem_rays h0 hbi
  obtain ⟨ρ, ⟨-, hρs, hρl, hρd⟩, -⟩ := hroot.1 o _ hf
  obtain ⟨ρ', ⟨-, hρs', hρl', hρd'⟩, -⟩ := hroot.1 o _ hb
  have hf0 : (fun k : ℕ => q ω o (k : ℤ)) ∈ rays ω ((fun k : ℕ => q ω o (k : ℤ)) 0) := by
    simpa only [Nat.cast_zero, h0] using hf
  have hb0 : (fun k : ℕ => q ω o (-(k : ℤ))) ∈ rays ω ((fun k : ℕ => q ω o (-(k : ℤ))) 0) := by
    simpa only [Nat.cast_zero, neg_zero, h0] using hb
  have T := oppDir_group_or_smooth hρs hρl
    (arm_corner_face_or_smoothSingleton μ ω hsh.1 _ hf0 ρ hρs hρd)
  have T' := oppDir_group_or_smooth hρs' hρl'
    (arm_corner_face_or_smoothSingleton μ ω hsh.1 _ hb0 ρ' hρs' hρd')
  rcases T with ⟨a, ha⟩ | ⟨u, hu, hs, -⟩
  · rcases T' with ⟨b, hb'⟩ | ⟨u', hu', hs', -⟩
    · exact absurd ⟨ha, hb'⟩ (hp a b o ho)
    · have hbi' : IsBigeodesic ω (fun n : ℤ => q ω o (-n)) := R418.Sector.isBigeodesic_neg hbi
      have hinj' : Function.Injective (fun n : ℤ => q ω o (-n)) := fun x y h =>
        neg_injective (hinj h)
      have hd : dir (fun k : ℕ => q ω o (-(-(k : ℤ)))) ⊆ contactArc μ ρ := by
        simpa only [neg_neg] using hρd
      have key := oppDir_contactArc_backward hsh hinj' hbi' hρl' hρs hd hu' hs'
      exact ⟨-u', ρ, ρ', key, by rw [neg_neg]; exact hu', hρl, hρl'⟩
  · exact ⟨u, ρ, ρ', hu, oppDir_contactArc_backward hsh hinj hbi hρl hρs' hρd' hu hs, hρl, hρl'⟩

end AhlbergHoffman.A2.EndBoundary
