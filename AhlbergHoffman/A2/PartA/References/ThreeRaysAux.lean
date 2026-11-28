/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.CutAux
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.Infra.Planar
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Three disjoint forward roots on a periodic lattice cut
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private noncomputable def normalFunctional (n : Z2) : Plane →L[ℝ] ℝ :=
  innerSL ℝ (toPlane n)

private theorem normalFunctional_apply (n : Z2) (x : Plane) :
    normalFunctional n x = (n.1 : ℝ) * x 0 + (n.2 : ℝ) * x 1 := by
  simp [normalFunctional, innerSL_apply_apply, PiLp.inner_apply, toPlane]
  ring

private theorem normalFunctional_toPlane (n x : Z2) :
    normalFunctional n (toPlane x) = (normalCoord n x : ℝ) := by
  rw [normalFunctional_apply]
  simp [normalCoord, toPlane]

private theorem arrowPath_tendsto_normal_of_dir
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
      0 < normalFunctional n u := by
    intro u hu
    simpa only [normalFunctional_apply] using hcone u hu
  have htop := tendsto_linear_atTop_of_directed hcompact hnonempty hdirection
    (normalFunctional n) hcone'
  have htop' : Tendsto (fun k => (normalCoord n (arrowPath (d w) x k) : ℝ)) atTop atTop := by
    simpa only [normalFunctional_toPlane] using htop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_atTop.1 htop') (b : ℝ)] with k hk
  exact_mod_cast hk

private theorem not_coalesce_iff_disjoint (d : Z2 → Z2) (x y : Z2) :
    ¬ Coalesce (arrowPath d x) (arrowPath d y) ↔
      Disjoint (Set.range (arrowPath d x)) (Set.range (arrowPath d y)) := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i, rfl⟩ := hz1
    obtain ⟨j, hj⟩ := hz2
    apply h
    refine ⟨i, j, fun k => ?_⟩
    rw [← arrowPath_add, ← arrowPath_add, hj]
  · intro h hc
    obtain ⟨i, j, hij⟩ := hc
    have hnot : arrowPath d x i ∉ Set.range (arrowPath d y) :=
      (Set.disjoint_left.1 h) ⟨i, rfl⟩
    exact hnot ⟨j, (hij 0).symm⟩

private theorem measurableSet_disjoint_arrowPath {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x) (x y : Z2) :
    MeasurableSet {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} := by
  have hm : ∀ a k, Measurable fun w => arrowPath (d w) a k := fun a k =>
    measurable_arrowPath hd a k
  have heq : {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} =
      ⋂ i, ⋂ j, {w | arrowPath (d w) x i ≠ arrowPath (d w) y j} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change Disjoint (Set.range (arrowPath (d w) x)) (Set.range (arrowPath (d w) y)) ↔
      ∀ i j, arrowPath (d w) x i ≠ arrowPath (d w) y j
    rw [Set.disjoint_left]
    constructor
    · intro h i j hij
      have hnot : arrowPath (d w) x i ∉ Set.range (arrowPath (d w) y) := h ⟨i, rfl⟩
      exact hnot ⟨j, hij.symm⟩
    · intro h a ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, hj⟩ := hb
      exact h i j hj.symm
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_eq_fun (hm x i) (hm y j)).compl

private theorem normalCoord_step_bound {n x y : Z2} (hn : n ∈ eightNormals)
    (hadj : Planar.squareLattice.Adj x y) :
    |normalCoord n y - normalCoord n x| ≤ 1 := by
  have hadj' := (Planar.squareLattice_adj_iff).1 hadj
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [normalCoord]
    rcases hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all

private theorem exists_disjoint_pair_pos
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {d : Ω → Z2 → Z2} (hnc : ¬ (∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y))) :
    ∃ x y, 0 < Q {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} := by
  by_contra hall
  have hzero : ∀ x y, Q {w | Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))} = 0 := by
    intro x y
    have hn : ¬ 0 < Q {w | Disjoint (Set.range (arrowPath (d w) x))
        (Set.range (arrowPath (d w) y))} := fun hp => hall ⟨x, y, hp⟩
    exact le_antisymm (le_of_not_gt hn) bot_le
  have hae : ∀ᵐ w ∂Q, ∀ x y,
      ¬ Disjoint (Set.range (arrowPath (d w) x)) (Set.range (arrowPath (d w) y)) := by
    apply ae_all_iff.2
    intro x
    apply ae_all_iff.2
    intro y
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, not_not] using hzero x y
  have hcoal : ∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y) := by
    filter_upwards [hae] with w hw x y
    by_contra hc
    exact hw x y ((not_coalesce_iff_disjoint (d w) x y).1 hc)
  exact hnc hcoal

private theorem arrowPath_adj_of_rays {ω : Config} {d : Z2 → Z2} {x : Z2}
    (hgeo : arrowPath d x ∈ rays ω x) (k : ℕ) :
    Planar.squareLattice.Adj (arrowPath d x k) (arrowPath d x (k + 1)) := by
  obtain ⟨_, ⟨hadj, _⟩⟩ := hgeo
  have hstep := (AhlbergHoffman.Shape.grid_adj_iff).1 (hadj k)
  rw [Planar.squareLattice_adj_iff]
  simp only [AhlbergHoffman.Shape.IsStep] at hstep
  rcases hstep with ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ <;> omega

private theorem arrowPath_step_normal_bound {d : Z2 → Z2} {x n : Z2}
    (hn : n ∈ eightNormals) {ω : Config} (hgeo : arrowPath d x ∈ rays ω x) (k : ℕ) :
    |normalCoord n (arrowPath d x (k + 1)) - normalCoord n (arrowPath d x k)| ≤ 1 :=
  normalCoord_step_bound hn (arrowPath_adj_of_rays hgeo k)

def forwardPairEvent {Ω : Type*} (d : Ω → Z2 → Z2) (n : Z2) (t : ℤ)
    (c : ℤ → ℤ → Z2) (j k : ℤ) : Set Ω :=
  {w | Disjoint (Set.range (arrowPath (d w) (c 0 j)))
      (Set.range (arrowPath (d w) (c 0 k))) ∧
    (∀ m : ℕ, 0 < m → t < normalCoord n (arrowPath (d w) (c 0 j) m)) ∧
    ∀ m : ℕ, 0 < m → t < normalCoord n (arrowPath (d w) (c 0 k) m)}

private theorem normalCoord_sub (n x y : Z2) :
    normalCoord n (x - y) = normalCoord n x - normalCoord n y := by
  simp [normalCoord, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem normalCoord_zsmul (n : Z2) (m : ℤ) :
    normalCoord n (m • n) = m * normalCoord n n := by
  simp [normalCoord]
  ring

private theorem normalCoord_self_ge_one {n : Z2} (hn : n ∈ eightNormals) :
    1 ≤ normalCoord n n := by
  have hn' := hn
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
  rcases hn' with h | h | h | h | h | h | h | h <;>
    rw [h] <;> norm_num [normalCoord]

private theorem exists_lastVisit_normal {f : ℕ → ℤ} (hf : ∀ k, |f (k + 1) - f k| ≤ 1)
    (ht : Tendsto f atTop atTop) (h0 : f 0 ≤ 0) (t : ℤ) (ht0 : 0 ≤ t) :
    ∃ l, 0 ≤ f l ∧ f l ≤ t ∧ ∀ k, l < k → t < f k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 ht) (t + 1))
  have hbound : ∀ k, f k ≤ t → k < N := by
    intro k hk
    by_contra h
    have := hN k (Nat.le_of_not_gt h)
    omega
  let l := Nat.findGreatest (fun k => f k ≤ t) N
  have hl : f l ≤ t := Nat.findGreatest_spec (P := fun k => f k ≤ t)
    (Nat.zero_le N) (le_trans h0 ht0)
  have hafter : ∀ k, l < k → t < f k := by
    intro k hlk
    by_contra hk
    have hkle : k ≤ N := by
      by_contra hkn
      have := hN k (le_of_lt (Nat.lt_of_not_ge hkn))
      omega
    have hmax := Nat.findGreatest_is_greatest (P := fun j => f j ≤ t) hlk hkle
    exact hmax (le_of_not_gt hk)
  have hnonneg : 0 ≤ f l := by
    by_contra hneg
    have hstep := abs_le.mp (hf l)
    have hnext : f (l + 1) ≤ t := by omega
    have := hafter (l + 1) (by omega)
    omega
  exact ⟨l, hnonneg, hl, hafter⟩

private theorem exists_arrowPath_lastVisit_normal
    {Ω : Type*} [MeasurableSpace Ω] {w : Ω} {d : Ω → Z2 → Z2} {π : Ω → Config}
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals) (hcone : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (x : Z2) (hmetric : IsMetricConfig (π w))
    (hgeo : arrowPath (d w) x ∈ rays (π w) x)
    (hdir : dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (hx0 : normalCoord n x ≤ 0) (t : ℤ) (ht0 : 0 ≤ t) :
    ∃ l, 0 ≤ normalCoord n (arrowPath (d w) x l) ∧
      normalCoord n (arrowPath (d w) x l) ≤ t ∧
      ∀ k, l < k → t < normalCoord n (arrowPath (d w) x k) := by
  let f : ℕ → ℤ := fun k => normalCoord n (arrowPath (d w) x k)
  have hstep : ∀ k : ℕ, |f (k + 1) - f k| ≤ 1 := by
    intro k
    exact arrowPath_step_normal_bound hn hgeo k
  have htend : Tendsto f atTop atTop := by
    simpa only [f] using
      (arrowPath_tendsto_normal_of_dir μ r hr n w x hmetric hgeo hdir hcone)
  have hroot : f 0 ≤ 0 := by simpa [f, arrowPath_zero] using hx0
  obtain ⟨l, hl0, hlt, hlast⟩ := exists_lastVisit_normal hstep htend hroot t ht0
  exact ⟨l, by simpa [f] using hl0, by simpa [f] using hlt,
    fun k hk => by simpa [f] using hlast k hk⟩

private theorem forwardPairEvent_symm {Ω : Type*} (d : Ω → Z2 → Z2) (n : Z2) (t : ℤ)
    (c : ℤ → ℤ → Z2) (j k : ℤ) :
    forwardPairEvent d n t c j k = forwardPairEvent d n t c k j := by
  ext w
  change (Disjoint _ _ ∧ _ ∧ _) ↔ (Disjoint _ _ ∧ _ ∧ _)
  constructor
  · rintro ⟨hdis, hj, hk⟩
    exact ⟨disjoint_comm.mp hdis, hk, hj⟩
  · rintro ⟨hdis, hk, hj⟩
    exact ⟨disjoint_comm.mp hdis, hj, hk⟩

private theorem exists_forwardPairEvent_of_lastVisits
    {Ω : Type*} {w : Ω} {d : Ω → Z2 → Z2} {n : Z2}
    (c : ℤ → ℤ → Z2) (t : ℤ)
    (hcut : Set.range (c 0) = {z | 0 ≤ normalCoord n z ∧ normalCoord n z ≤ t})
    (x y : Z2) (hdis : Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y)))
    (lx ly : ℕ)
    (hlx0 : 0 ≤ normalCoord n (arrowPath (d w) x lx))
    (hlxt : normalCoord n (arrowPath (d w) x lx) ≤ t)
    (hlxlast : ∀ k, lx < k → t < normalCoord n (arrowPath (d w) x k))
    (hly0 : 0 ≤ normalCoord n (arrowPath (d w) y ly))
    (hlyt : normalCoord n (arrowPath (d w) y ly) ≤ t)
    (hlylast : ∀ k, ly < k → t < normalCoord n (arrowPath (d w) y k)) :
    ∃ j k, j < k ∧ w ∈ forwardPairEvent d n t c j k := by
  let px := arrowPath (d w) x lx
  let py := arrowPath (d w) y ly
  have hpxband : px ∈ Set.range (c 0) := by
    rw [hcut]
    exact ⟨hlx0, by simpa [px] using hlxt⟩
  have hpyband : py ∈ Set.range (c 0) := by
    rw [hcut]
    exact ⟨hly0, by simpa [py] using hlyt⟩
  obtain ⟨j, hj⟩ := hpxband
  obtain ⟨k, hk⟩ := hpyband
  have htailx : ∀ m, arrowPath (d w) (c 0 j) m = arrowPath (d w) x (lx + m) := by
    intro m
    rw [hj]
    change arrowPath (d w) (arrowPath (d w) x lx) m = _
    exact arrowPath_add (d w) x lx m
  have htaily : ∀ m, arrowPath (d w) (c 0 k) m = arrowPath (d w) y (ly + m) := by
    intro m
    rw [hk]
    change arrowPath (d w) (arrowPath (d w) y ly) m = _
    exact arrowPath_add (d w) y ly m
  have hdis' : Disjoint (Set.range (arrowPath (d w) (c 0 j)))
      (Set.range (arrowPath (d w) (c 0 k))) := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨i, hi⟩ := hq1
    obtain ⟨i', hi'⟩ := hq2
    have heq : arrowPath (d w) x (lx + i) = arrowPath (d w) y (ly + i') := by
      calc
        arrowPath (d w) x (lx + i) = arrowPath (d w) (c 0 j) i := (htailx i).symm
        _ = q := hi
        _ = arrowPath (d w) (c 0 k) i' := hi'.symm
        _ = arrowPath (d w) y (ly + i') := htaily i'
    have hnot := (Set.disjoint_left.1 hdis) ⟨lx + i, rfl⟩
    exact hnot ⟨ly + i', heq.symm⟩
  have htailx' : ∀ m, 0 < m → t < normalCoord n (arrowPath (d w) (c 0 j) m) := by
    intro m hm
    rw [htailx]
    exact hlxlast (lx + m) (by omega)
  have htaily' : ∀ m, 0 < m → t < normalCoord n (arrowPath (d w) (c 0 k) m) := by
    intro m hm
    rw [htaily]
    exact hlylast (ly + m) (by omega)
  have hevent : w ∈ forwardPairEvent d n t c j k := ⟨hdis', htailx', htaily'⟩
  have hjk : j ≠ k := by
    intro hEq
    subst k
    exact (Set.disjoint_left.1 hdis') ⟨0, rfl⟩ ⟨0, rfl⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · exact ⟨j, k, h, hevent⟩
  · have hevent' : w ∈ forwardPairEvent d n t c k j := by
      rw [forwardPairEvent_symm d n t c k j]
      exact hevent
    exact ⟨k, j, h, hevent'⟩

private theorem exists_forwardPairEvent_of_disjoint
    {Ω : Type*} [MeasurableSpace Ω] {w : Ω} {d : Ω → Z2 → Z2} {π : Ω → Config}
    (μ : PlaneNorm) (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (n : Z2) (hn : n ∈ eightNormals) (hcone : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (c : ℤ → ℤ → Z2) (t : ℤ)
    (ht0 : 0 ≤ t)
    (hcut : Set.range (c 0) = {z | 0 ≤ normalCoord n z ∧ normalCoord n z ≤ t})
    (x y : Z2) (hdis : Disjoint (Set.range (arrowPath (d w) x))
      (Set.range (arrowPath (d w) y))) (hmetric : IsMetricConfig (π w))
    (hgeo : ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (hdir : ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (hx0 : normalCoord n x ≤ 0) (hy0 : normalCoord n y ≤ 0) :
    ∃ j k, j < k ∧ w ∈ forwardPairEvent d n t c j k := by
  obtain ⟨lx, hlx0, hlxt, hlxlast⟩ := exists_arrowPath_lastVisit_normal μ r hr n hn hcone
    x hmetric (hgeo x) (hdir x) hx0 t ht0
  obtain ⟨ly, hly0, hlyt, hlylast⟩ := exists_arrowPath_lastVisit_normal μ r hr n hn hcone
    y hmetric (hgeo y) (hdir y) hy0 t ht0
  exact exists_forwardPairEvent_of_lastVisits c t hcut x y hdis lx ly hlx0 hlxt hlxlast
    hly0 hlyt hlylast

theorem exists_forwardPairEvent_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm)
    {Q : Measure Ω} {τ : Z2 → Ω → Ω} {π : Ω → Config}
    (hE : R418.IsStationaryExtension P Q τ π)
    {d : Ω → Z2 → Z2} (hd : ∀ x, Measurable fun w => d w x)
    (hcov : ∀ᵐ w ∂Q, ∀ z x, d (τ z w) x = d w (x + z))
    (hgeo : ∀ᵐ w ∂Q, ∀ x, arrowPath (d w) x ∈ rays (π w) x)
    (r : Plane →L[ℝ] ℝ) (hr : IsSupporting μ r)
    (hdir : ∀ᵐ w ∂Q, ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r)
    (n : Z2) (hn : n ∈ eightNormals)
    (hcone : ∀ u ∈ contactArc μ r,
      0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (hnc : ¬ (∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y))) :
    ∃ (c : ℤ → ℤ → Z2) (ell : ℤ), 1 ≤ ell ∧
      (∀ m, Planar.IsLine Planar.squareLattice (c m)) ∧
      (∀ m, Set.range (c m) = {z | m ≤ normalCoord n z ∧
        normalCoord n z ≤ m + cutThickness n}) ∧
      (∀ m j, c m (j + ell) = c m j + (-n.2, n.1)) ∧
      (∀ m i j, i ≤ j → |(c m j).1 - (c m i).1| +
        |(c m j).2 - (c m i).2| = j - i) ∧
      ∃ j k, j < k ∧ 0 < Q (forwardPairEvent d n (cutThickness n) c j k) := by
  classical
  let : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  obtain ⟨c, ell, hellpos, _, _, hline, hcut, hperiod, hdist⟩ :=
    exists_periodic_minimal_cut n hn
  refine ⟨c, ell, hellpos, hline, hcut, hperiod, hdist, ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_disjoint_pair_pos hnc
  let Dxy : Set Ω := {w | Disjoint (Set.range (arrowPath (d w) x))
    (Set.range (arrowPath (d w) y))}
  have hDxy : MeasurableSet Dxy := by
    exact measurableSet_disjoint_arrowPath hd x y
  have hcov' : ∀ᵐ w ∂Q, w ∈ {w | ∀ z x, d (τ z w) x = d w (x + z)} := by
    simpa only [Set.mem_ofPred_eq] using hcov
  let M : ℤ := max 0 (max (normalCoord n x) (normalCoord n y)) + 1
  let z : Z2 := M • n
  have hM0 : 0 ≤ M := by dsimp [M]; omega
  have hMx : normalCoord n x ≤ M := by dsimp [M]; omega
  have hMy : normalCoord n y ≤ M := by dsimp [M]; omega
  have hnn := normalCoord_self_ge_one hn
  have hMx' : normalCoord n x ≤ M * normalCoord n n :=
    hMx.trans (by simpa using mul_le_mul_of_nonneg_left hnn hM0)
  have hMy' : normalCoord n y ≤ M * normalCoord n n :=
    hMy.trans (by simpa using mul_le_mul_of_nonneg_left hnn hM0)
  have hx0 : normalCoord n (x - z) ≤ 0 := by
    rw [normalCoord_sub, normalCoord_zsmul] at *
    exact sub_nonpos.mpr hMx'
  have hy0 : normalCoord n (y - z) ≤ 0 := by
    rw [normalCoord_sub, normalCoord_zsmul] at *
    exact sub_nonpos.mpr hMy'
  let Dshift : Set Ω := {w | Disjoint (Set.range (arrowPath (d w) (x - z)))
    (Set.range (arrowPath (d w) (y - z)))}
  have hDshiftMeas : MeasurableSet Dshift :=
    measurableSet_disjoint_arrowPath hd (x - z) (y - z)
  have hposPre : 0 < Q ((τ z) ⁻¹' Dshift) := by
    have hposInter : 0 < Q (Dxy ∩ {w | ∀ z' x', d (τ z' w) x' = d w (x' + z')}) := by
      have heq : Q ({w | ∀ z' x', d (τ z' w) x' = d w (x' + z')} ∩ Dxy) = Q Dxy := by
        exact Measure.measure_inter_eq_of_ae hcov'
      rw [Set.inter_comm] at heq
      rw [heq]
      exact hxy
    apply lt_of_lt_of_le hposInter
    apply measure_mono
    intro w hw
    rcases hw with ⟨hdis, hcw⟩
    change τ z w ∈ Dshift
    simp only [Dshift, Set.mem_ofPred_eq]
    rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨i, rfl⟩ := hq1
    obtain ⟨j, hj⟩ := hq2
    have hpathx : ∀ k, arrowPath (d (τ z w)) (x - z) k =
        arrowPath (d w) x k - z := by
      intro k
      simpa only [sub_add_cancel] using
        (arrowPath_covariant (d := d w) (e := d (τ z w)) (z := z)
          (fun a => hcw z a) (x - z) k)
    have hpathy : ∀ k, arrowPath (d (τ z w)) (y - z) k =
        arrowPath (d w) y k - z := by
      intro k
      simpa only [sub_add_cancel] using
        (arrowPath_covariant (d := d w) (e := d (τ z w)) (z := z)
          (fun a => hcw z a) (y - z) k)
    have hneq : arrowPath (d w) x i ≠ arrowPath (d w) y j := by
      have hnot := (Set.disjoint_left.1 hdis) ⟨i, rfl⟩
      intro heq
      exact hnot ⟨j, heq.symm⟩
    rw [hpathy, hpathx] at hj
    have heq := congrArg (fun q : Z2 => q + z) hj
    exact hneq (by simpa using heq.symm)
  have hpreEq := (hE.measurePreserving_act z).measure_preimage hDshiftMeas.nullMeasurableSet
  rw [hpreEq] at hposPre
  have hDshift : 0 < Q Dshift := hposPre
  have hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w) :=
    hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP)
  let Good : Set Ω := {w | IsMetricConfig (π w) ∧
    (∀ x, arrowPath (d w) x ∈ rays (π w) x) ∧
    ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r}
  have hGood : ∀ᵐ w ∂Q, w ∈ Good := by
    filter_upwards [hmetric, hgeo, hdir] with w hm hg hd'
    exact ⟨hm, hg, hd'⟩
  have hposCore : 0 < Q (Dshift ∩ Good) := by
    have heq : Q (Good ∩ Dshift) = Q Dshift := by
      exact Measure.measure_inter_eq_of_ae (by simpa [Good] using hGood)
    rw [Set.inter_comm] at heq
    rw [heq]
    exact hDshift
  have hcoverage : Dshift ∩ Good ⊆
      ⋃ j : ℤ, ⋃ k : ℤ, if j < k then forwardPairEvent d n (cutThickness n) c j k else ∅ := by
    intro w hw
    rcases hw with ⟨hwD, hwG⟩
    rcases hwG with ⟨hm, hg, hd'⟩
    have hcut0 : Set.range (c 0) = {z | 0 ≤ normalCoord n z ∧
        normalCoord n z ≤ cutThickness n} := by simpa using hcut 0
    obtain ⟨j, k, hjk, hevent⟩ := exists_forwardPairEvent_of_disjoint μ r hr n hn hcone c
      (cutThickness n) (by unfold cutThickness; split_ifs <;> omega) hcut0
      (x - z) (y - z) hwD hm hg hd' hx0 hy0
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨k, by simpa [hjk] using hevent⟩⟩
  by_contra hnone
  have hzero : ∀ j k : ℤ, Q (if j < k then forwardPairEvent d n (cutThickness n) c j k else ∅) = 0 := by
    intro j k
    by_cases hjk : j < k
    · have hnpos : ¬ 0 < Q (forwardPairEvent d n (cutThickness n) c j k) := by
        intro hp
        exact hnone ⟨j, k, hjk, hp⟩
      simp only [hjk]
      exact le_antisymm (le_of_not_gt hnpos) bot_le
    · simp [hjk]
  have hnull : Q (⋃ j : ℤ, ⋃ k : ℤ,
      if j < k then forwardPairEvent d n (cutThickness n) c j k else ∅) = 0 := by
    apply measure_iUnion_null
    intro j
    apply measure_iUnion_null
    intro k
    exact hzero j k
  have hcorezero : Q (Dshift ∩ Good) = 0 := measure_mono_null hcoverage hnull
  exact (ne_of_gt hposCore) hcorezero

private theorem normalCoord_abs_sum {n : Z2} (hn : n ∈ eightNormals) :
    |n.1| + |n.2| = normalCoord n n := by
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [normalCoord]

private theorem transverseCoord_add (n x y : Z2) :
    transverseCoord n (x + y) = transverseCoord n x + transverseCoord n y := by
  simp [transverseCoord]
  ring

private theorem abs_fst_diff_eq_one_of_adj_of_snd_eq {x y : Z2}
    (hxy : y.2 = x.2) (hadj : Planar.squareLattice.Adj x y) :
    |y.1 - x.1| = 1 := by
  have h := (Planar.squareLattice_adj).1 hadj
  simp [hxy, abs_sub_comm] at h ⊢
  exact h

private theorem abs_snd_diff_eq_one_of_adj_of_fst_eq {x y : Z2}
    (hxy : y.1 = x.1) (hadj : Planar.squareLattice.Adj x y) :
    |y.2 - x.2| = 1 := by
  have h := (Planar.squareLattice_adj).1 hadj
  simp [hxy, abs_sub_comm] at h ⊢
  exact h

private theorem transverseCoord_step_abs_one_of_normal_equal {n x y : Z2}
    (hn : n ∈ eightNormals) (hax : n.1 = 0 ∨ n.2 = 0)
    (hadj : Planar.squareLattice.Adj x y)
    (hnorm : normalCoord n y = normalCoord n x) :
    |transverseCoord n y - transverseCoord n x| = 1 := by
  have hn' := hn
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hxy : y.1 = x.1 := by simpa [normalCoord] using hnorm
    have harg : transverseCoord (1, 0) y - transverseCoord (1, 0) x = y.2 - x.2 := by
      simp [transverseCoord]
    rw [harg]
    exact abs_snd_diff_eq_one_of_adj_of_fst_eq hxy hadj
  · have hxy : y.2 = x.2 := by simpa [normalCoord] using hnorm
    have harg : transverseCoord (0, 1) y - transverseCoord (0, 1) x = -(y.1 - x.1) := by
      simp [transverseCoord]
      ring
    rw [harg, abs_neg]
    exact abs_fst_diff_eq_one_of_adj_of_snd_eq hxy hadj
  · have hxy : y.1 = x.1 := by
      have h : -y.1 = -x.1 := by simpa [normalCoord] using hnorm
      omega
    have harg : transverseCoord (-1, 0) y - transverseCoord (-1, 0) x = -(y.2 - x.2) := by
      simp [transverseCoord]
      ring
    rw [harg, abs_neg]
    exact abs_snd_diff_eq_one_of_adj_of_fst_eq hxy hadj
  · have hxy : y.2 = x.2 := by
      have h : -y.2 = -x.2 := by simpa [normalCoord] using hnorm
      omega
    have harg : transverseCoord (0, -1) y - transverseCoord (0, -1) x = y.1 - x.1 := by
      simp [transverseCoord]
    rw [harg]
    exact abs_fst_diff_eq_one_of_adj_of_snd_eq hxy hadj
  all_goals simp_all

private theorem transverseCoord_step_abs_eq_one {n x y : Z2}
    (hn : n ∈ eightNormals) (hn1 : n.1 ≠ 0) (hn2 : n.2 ≠ 0)
    (hadj : Planar.squareLattice.Adj x y) :
    |transverseCoord n y - transverseCoord n x| = 1 := by
  have hn1cases : n.1 = 1 ∨ n.1 = -1 := by
    have hn' := hn
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
    rcases hn' with h | h | h | h | h | h | h | h <;> simp_all
  have hn2cases : n.2 = 1 ∨ n.2 = -1 := by
    have hn' := hn
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
    rcases hn' with h | h | h | h | h | h | h | h <;> simp_all
  have hadj' := (Planar.squareLattice_adj_iff).1 hadj
  rcases hn1cases with hN1 | hN1
  · rcases hn2cases with hN2 | hN2
    · rcases hadj' with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;>
        simp [transverseCoord, hN1, hN2, h1, h2]
    · rcases hadj' with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;>
        simp [transverseCoord, hN1, hN2, h1, h2]
  · rcases hn2cases with hN2 | hN2
    · rcases hadj' with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;>
        simp [transverseCoord, hN1, hN2, h1, h2]
    · rcases hadj' with h | h | h | h <;> rcases h with ⟨h1, h2⟩ <;>
        simp [transverseCoord, hN1, hN2, h1, h2]

theorem cut_transverse_step_eq_one
    {n : Z2} (hn : n ∈ eightNormals) {c : ℤ → ℤ → Z2} {ell : ℤ}
    (hellpos : 1 ≤ ell) (hellle : ell ≤ 2)
    (hline : ∀ m, Planar.IsLine Planar.squareLattice (c m))
    (hcut : ∀ m, Set.range (c m) = {z | m ≤ normalCoord n z ∧
      normalCoord n z ≤ m + cutThickness n})
    (hperiod : ∀ m j, c m (j + ell) = c m j + (-n.2, n.1))
    (hdist : ∀ m i j, i ≤ j → |(c m j).1 - (c m i).1| +
      |(c m j).2 - (c m i).2| = j - i) :
    ∀ j, transverseCoord n (c 0 (j + 1)) = transverseCoord n (c 0 j) + 1 := by
  have hell : ell = normalCoord n n := by
    have h := hdist 0 0 ell (by omega)
    have hper : c 0 ell = c 0 0 + (-n.2, n.1) := by simpa using hperiod 0 0
    have hfst : (c 0 ell).1 = (c 0 0).1 - n.2 := by
      simpa [sub_eq_add_neg] using congrArg Prod.fst hper
    have hsnd : (c 0 ell).2 = (c 0 0).2 + n.1 := by
      simpa using congrArg Prod.snd hper
    have hfst' : (c 0 ell).1 - (c 0 0).1 = -n.2 := by omega
    have hsnd' : (c 0 ell).2 - (c 0 0).2 = n.1 := by omega
    rw [hfst', hsnd'] at h
    have habs := normalCoord_abs_sum hn
    have hvabs : |(-n.2)| + |n.1| = normalCoord n n := by
      simpa only [abs_neg, add_comm] using habs
    omega
  have hrot : transverseCoord n (-n.2, n.1) = normalCoord n n := by
    have hn' := hn
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [transverseCoord, normalCoord]
  have hTperiod : ∀ j, transverseCoord n (c 0 (j + ell)) =
      transverseCoord n (c 0 j) + ell := by
    intro j
    rw [hperiod 0 j, transverseCoord_add, hrot, hell]
  have hstepabs : ∀ j, |transverseCoord n (c 0 (j + 1)) -
      transverseCoord n (c 0 j)| = 1 := by
    intro j
    have hadj := (hline 0).adj j
    by_cases hax : n.1 = 0 ∨ n.2 = 0
    · have hcur : 0 ≤ normalCoord n (c 0 j) ∧
          normalCoord n (c 0 j) ≤ cutThickness n := by
        have hc := hcut 0
        simp only [zero_add] at hc
        have hmem : c 0 j ∈ Set.range (c 0) := ⟨j, rfl⟩
        rw [hc] at hmem
        simpa using hmem
      have hnext : 0 ≤ normalCoord n (c 0 (j + 1)) ∧
          normalCoord n (c 0 (j + 1)) ≤ cutThickness n := by
        have hc := hcut 0
        simp only [zero_add] at hc
        have hmem : c 0 (j + 1) ∈ Set.range (c 0) := ⟨j + 1, rfl⟩
        rw [hc] at hmem
        simpa using hmem
      have hthick : cutThickness n = 0 := by simp [cutThickness, hax]
      have hnorm : normalCoord n (c 0 (j + 1)) = normalCoord n (c 0 j) := by
        simp only [hthick] at hcur hnext
        omega
      exact transverseCoord_step_abs_one_of_normal_equal hn hax hadj hnorm
    · exact transverseCoord_step_abs_eq_one hn (by
        intro hz
        exact hax (Or.inl hz)) (by
        intro hz
        exact hax (Or.inr hz)) hadj
  intro j
  rcases (show ell = 1 ∨ ell = 2 by omega) with h1 | h2
  · have h := hTperiod j
    rw [h1] at h
    omega
  · have h := hTperiod j
    rw [h2] at h
    have hA := hstepabs j
    have hB₀ := hstepabs (j + 1)
    have hidx : j + 1 + 1 = j + 2 := by omega
    rw [hidx] at hB₀
    have hB : |transverseCoord n (c 0 (j + 2)) -
        transverseCoord n (c 0 (j + 1))| = 1 := hB₀
    have hsum : (transverseCoord n (c 0 (j + 1)) - transverseCoord n (c 0 j)) +
        (transverseCoord n (c 0 (j + 2)) - transverseCoord n (c 0 (j + 1))) = 2 := by
      omega
    have hA' : -1 ≤ transverseCoord n (c 0 (j + 1)) - transverseCoord n (c 0 j) ∧
        transverseCoord n (c 0 (j + 1)) - transverseCoord n (c 0 j) ≤ 1 := by
      have := abs_le.mp (le_of_eq hA)
      exact this
    have hB' : -1 ≤ transverseCoord n (c 0 (j + 2)) -
          transverseCoord n (c 0 (j + 1)) ∧
        transverseCoord n (c 0 (j + 2)) - transverseCoord n (c 0 (j + 1)) ≤ 1 := by
      exact abs_le.mp (le_of_eq hB)
    omega

end AhlbergHoffman.A2.PartA
