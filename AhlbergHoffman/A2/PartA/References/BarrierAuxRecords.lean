/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxCheap
public import AhlbergHoffman.A2.PartA.References.ThreeRaysAuxMain
public import AhlbergHoffman.A2.PartA.References.NarrowAux

/-! # First-hit and finite-record facts for the barrier event -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private noncomputable def barrierNormalFunctional (n : Z2) : Plane →L[ℝ] ℝ :=
  innerSL ℝ (toPlane n)

private theorem barrierNormalFunctional_apply (n : Z2) (x : Plane) :
    barrierNormalFunctional n x = (n.1 : ℝ) * x 0 + (n.2 : ℝ) * x 1 := by
  simp [barrierNormalFunctional, innerSL_apply_apply, PiLp.inner_apply, toPlane]
  ring

private theorem barrierNormalFunctional_toPlane (n x : Z2) :
    barrierNormalFunctional n (toPlane x) = (normalCoord n x : ℝ) := by
  rw [barrierNormalFunctional_apply]
  simp [normalCoord, toPlane]

theorem barrier_normal_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {π : Ω → Config} {d : Ω → Z2 → Z2}
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r) (n : Z2)
    (w : Ω) (x : Z2)
    (hmetric : IsMetricConfig (π w)) (hgeo : arrowPath (d w) x ∈ rays (π w) x)
    (hdir : dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (hcone : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1) :
    Tendsto (fun k => normalCoord n (arrowPath (d w) x k)) atTop atTop := by
  obtain ⟨hstart, hray⟩ := hgeo
  have hdirection := R418.Deductions.isDirectedIn_of_dir_subset
    (R418.Deductions.tendsto_cofinite_of_isRay hmetric.1 hray) hdir
  have hcompact : IsCompact (contactArc μ r) :=
    Convex.isCompact_contactArc (μ := μ.1) r
  have hnonempty : (contactArc μ r).Nonempty :=
    Convex.IsSupporting.contactArc_nonempty (μ := μ.1) hr
  have hcone' : ∀ u ∈ contactArc μ r,
      0 < barrierNormalFunctional n u := by
    intro u hu
    simpa only [barrierNormalFunctional_apply] using hcone u hu
  have htop := tendsto_linear_atTop_of_directed hcompact hnonempty hdirection
    (barrierNormalFunctional n) hcone'
  have htop' : Tendsto (fun k => (normalCoord n (arrowPath (d w) x k) : ℝ)) atTop atTop := by
    simpa only [barrierNormalFunctional_toPlane] using htop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_atTop.1 htop') (b : ℝ)] with k hk
  exact_mod_cast hk

/-- The first-hit formula. -/
noncomputable def barrierHit (n : Z2) (g : ℕ → Z2) (m : ℤ) : Z2 :=
  g (sInf {k : ℕ | normalCoord n (g k) = m})

theorem barrierHit_spec {n : Z2} (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (ht : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    {m : ℤ} (h0 : normalCoord n (g 0) ≤ m) :
    normalCoord n (barrierHit n g m) = m ∧
      ∀ k < sInf {k : ℕ | normalCoord n (g k) = m}, normalCoord n (g k) < m := by
  obtain ⟨j, hj, hpre⟩ := barrier_first_hit (f := fun k => normalCoord n (g k))
    (fun k => barrier_normal_step_bound hn (hg k)) ht h0
  have hne : {k : ℕ | normalCoord n (g k) = m}.Nonempty := ⟨j, hj⟩
  have hle : sInf {k : ℕ | normalCoord n (g k) = m} ≤ j := Nat.sInf_le hj
  have hge : j ≤ sInf {k : ℕ | normalCoord n (g k) = m} := by
    by_contra h
    have hlt := hpre _ (lt_of_not_ge h)
    exact (ne_of_lt hlt) (Nat.sInf_mem hne)
  have he := le_antisymm hle hge
  exact ⟨by simpa only [barrierHit, he] using hj, by simpa only [he] using hpre⟩

theorem barrierHit_tendsto_cofinite {n : Z2} (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (ht : Tendsto (fun k => normalCoord n (g k)) atTop atTop) :
    Tendsto (fun m : ℕ => barrierHit n g m) atTop cofinite := by
  intro S hS
  have hfinite : Sᶜ.Finite := mem_cofinite.1 hS
  obtain ⟨b, hb⟩ := (hfinite.image (normalCoord n)).bddAbove
  change ∀ᶠ m : ℕ in atTop, barrierHit n g m ∈ S
  filter_upwards [eventually_gt_atTop (max (normalCoord n (g 0)) b).toNat] with m hm
  have hm0 : normalCoord n (g 0) ≤ (m : ℤ) := by omega
  have hhit := (barrierHit_spec hn hg ht hm0).1
  by_contra hnot
  have hbound := hb ⟨barrierHit n g m, hnot, rfl⟩
  rw [hhit] at hbound
  omega

theorem barrier_exists_transverse_bound {n : Z2} {A C : ℕ → Z2}
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop) (N : ℤ) :
    ∃ R : ℤ, (∀ k, normalCoord n (A k) ≤ N → |transverseCoord n (A k)| ≤ R) ∧
      (∀ k, normalCoord n (C k) ≤ N → |transverseCoord n (C k)| ≤ R) := by
  obtain ⟨KA, hKA⟩ := eventually_atTop.1 (htA.eventually (eventually_gt_atTop N))
  obtain ⟨KC, hKC⟩ := eventually_atTop.1 (htC.eventually (eventually_gt_atTop N))
  let RA : ℤ := ∑ k ∈ Finset.range KA, |transverseCoord n (A k)|
  let RC : ℤ := ∑ k ∈ Finset.range KC, |transverseCoord n (C k)|
  have hRA : 0 ≤ RA := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRC : 0 ≤ RC := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨RA + RC, ?_, ?_⟩
  · intro k hk
    have hkKA : k < KA := by by_contra h; have := hKA k (by omega); omega
    exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hkKA)).trans
      (le_add_of_nonneg_right hRC)
  · intro k hk
    have hkKC : k < KC := by by_contra h; have := hKC k (by omega); omega
    exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hkKC)).trans
      (le_add_of_nonneg_left hRA)

theorem barrier_root_normal_eq {n : Z2} (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : Planar.squareLattice.Adj (g 0) (g 1))
    (h0 : normalCoord n (g 0) ≤ cutThickness n)
    (h1 : cutThickness n < normalCoord n (g 1)) :
    normalCoord n (g 0) = cutThickness n := by
  have hb := abs_le.mp (barrier_normal_step_bound hn hg)
  omega

theorem barrier_first_exits_order {n : Z2} (hn : n ∈ eightNormals) {A C : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (horder : transverseCoord n (A 0) < transverseCoord n (C 0))
    (hdisj : ∀ i j, A i ≠ C j)
    {m : ℤ} (hm : cutThickness n < m) {ia ic : ℕ}
    (hia : normalCoord n (A ia) = m) (hic : normalCoord n (C ic) = m)
    (hpreA : ∀ k < ia, normalCoord n (A k) < m)
    (hpreC : ∀ k < ic, normalCoord n (C k) < m) :
    transverseCoord n (A ia) < transverseCoord n (C ic) := by
  by_contra hnot
  rcases (not_lt.1 hnot).lt_or_eq with hrev | heq
  · have hpA (z : Z2) (hz : z ∈ (Planar.seqWalk A hA 0 ia).support) :
        cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m := by
      obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff A hA 0 ia).1 hz
      simp only [Nat.zero_add]
      refine ⟨hAs _, ?_⟩
      rcases hk.lt_or_eq with hk | rfl
      · exact (hpreA _ hk).le
      · exact hia.le
    have hpC (z : Z2) (hz : z ∈ (Planar.seqWalk C hC 0 ic).support) :
        cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ m := by
      obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff C hC 0 ic).1 hz
      simp only [Nat.zero_add]
      refine ⟨hCs _, ?_⟩
      rcases hk.lt_or_eq with hk | rfl
      · exact (hpreC _ hk).le
      · exact hic.le
    obtain ⟨z, hza, hzc⟩ := barrier_strip_meet hn (Planar.seqWalk A hA 0 ia)
      (Planar.seqWalk C hC 0 ic) hm hpA hpC hA0 hC0 (by simpa using hia)
      (by simpa using hic) horder (by simpa using hrev)
    obtain ⟨i, _, rfl⟩ := (Planar.mem_support_seqWalk_iff A hA 0 ia).1 hza
    obtain ⟨j, _, hj⟩ := (Planar.mem_support_seqWalk_iff C hC 0 ic).1 hzc
    exact hdisj i j (by simpa only [Nat.zero_add] using hj.symm)
  · exact hdisj ia ic (barrier_coordinates_injective hn (hia.trans hic.symm) heq.symm)

end AhlbergHoffman.A2.PartA
