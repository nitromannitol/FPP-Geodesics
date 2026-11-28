/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.ThreeRaysAux2Planar
public import AhlbergHoffman.A2.PartA.References.ThreeRaysAux2Recurrence

/-! # Three disjoint forward roots (endpoint slopes) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

private noncomputable def threeRaysMain_normalFunctional (n : Z2) : Plane →L[ℝ] ℝ :=
  innerSL ℝ (toPlane n)

private theorem threeRaysMain_normalFunctional_apply (n : Z2) (x : Plane) :
    threeRaysMain_normalFunctional n x = (n.1 : ℝ) * x 0 + (n.2 : ℝ) * x 1 := by
  simp [threeRaysMain_normalFunctional, innerSL_apply_apply, PiLp.inner_apply, toPlane]
  ring

private theorem threeRaysMain_normalFunctional_toPlane (n x : Z2) :
    threeRaysMain_normalFunctional n (toPlane x) = (normalCoord n x : ℝ) := by
  rw [threeRaysMain_normalFunctional_apply]
  simp [normalCoord, toPlane]

private theorem threeRaysMain_arrowPath_tendsto_normal_of_dir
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
      0 < threeRaysMain_normalFunctional n u := by
    intro u hu
    simpa only [threeRaysMain_normalFunctional_apply] using hcone u hu
  have htop := tendsto_linear_atTop_of_directed hcompact hnonempty hdirection
    (threeRaysMain_normalFunctional n) hcone'
  have htop' : Tendsto (fun k => (normalCoord n (arrowPath (d w) x k) : ℝ)) atTop atTop := by
    simpa only [threeRaysMain_normalFunctional_toPlane] using htop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_atTop.1 htop') (b : ℝ)] with k hk
  exact_mod_cast hk

private theorem threeRaysMain_not_coalesce_iff_disjoint (d : Z2 → Z2) (x y : Z2) :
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

private theorem threeRaysMain_normalCoord_step_bound {n x y : Z2} (hn : n ∈ eightNormals)
    (hadj : Planar.squareLattice.Adj x y) :
    |normalCoord n y - normalCoord n x| ≤ 1 := by
  have hadj' := (Planar.squareLattice_adj_iff).1 hadj
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [normalCoord]
    rcases hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all

private theorem threeRaysMain_arrowPath_adj_of_rays {ω : Config} {d : Z2 → Z2} {x : Z2}
    (hgeo : arrowPath d x ∈ rays ω x) (k : ℕ) :
    Planar.squareLattice.Adj (arrowPath d x k) (arrowPath d x (k + 1)) := by
  obtain ⟨_, ⟨hadj, _⟩⟩ := hgeo
  have hstep := (AhlbergHoffman.Shape.grid_adj_iff).1 (hadj k)
  rw [Planar.squareLattice_adj_iff]
  simp only [AhlbergHoffman.Shape.IsStep] at hstep
  rcases hstep with ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ <;> omega

/-- Three ordered forward roots with pairwise disjoint rays
on an event of positive measure. -/
theorem exists_three_disjoint_forward_roots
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
    (hcone : ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1)
    (hnc : ¬ (∀ᵐ w ∂Q, ∀ x y, Coalesce (arrowPath (d w) x) (arrowPath (d w) y))) :
    ∃ o u v : Z2,
      (∀ x ∈ ({o, u, v} : Set Z2), 0 ≤ normalCoord n x ∧
        normalCoord n x ≤ cutThickness n) ∧
      transverseCoord n o < transverseCoord n u ∧
      transverseCoord n u < transverseCoord n v ∧
      0 < Q {w | Disjoint (Set.range (arrowPath (d w) o)) (Set.range (arrowPath (d w) u)) ∧
        Disjoint (Set.range (arrowPath (d w) u)) (Set.range (arrowPath (d w) v)) ∧
        Disjoint (Set.range (arrowPath (d w) o)) (Set.range (arrowPath (d w) v)) ∧
        ∀ x ∈ ({o, u, v} : Set Z2), ∀ k : ℕ, 0 < k →
          cutThickness n < normalCoord n (arrowPath (d w) x k)} := by
  classical
  have : IsProbabilityMeasure Q := hE.isProbabilityMeasure
  obtain ⟨c, ell, hell, hline, hcut, hperiod, hdist, j₁, j₂, h12, hpos⟩ :=
    exists_forwardPairEvent_pos hP μ hE hd hcov hgeo r hr hdir n hn hcone hnc
  have hellle : ell ≤ 2 := by
    have h := hdist 0 0 ell (by omega)
    have he : c 0 ell = c 0 0 + (-n.2, n.1) := by simpa using hperiod 0 0
    rw [he] at h
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, sub_zero] at h
    have hn' := hn
    simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn'
    rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at h ⊢ <;> omega
  have hmono : StrictMono (fun j => transverseCoord n (c 0 j)) := by
    apply strictMono_int_of_lt_succ
    intro j
    rw [cut_transverse_step_eq_one hn hell hellle hline hcut hperiod hdist j]
    omega
  have hroot (j : ℤ) : 0 ≤ normalCoord n (c 0 j) ∧
      normalCoord n (c 0 j) ≤ cutThickness n := by
    have hmem : c 0 j ∈ Set.range (c 0) := ⟨j, rfl⟩
    rw [hcut 0] at hmem
    simpa only [zero_add, Set.mem_ofPred_eq] using hmem
  obtain ⟨m, h23, hrec⟩ :=
    exists_separated_recurrent_forwardPairEvents hE hd hcov hperiod hell h12 hpos
  let j₃ : ℤ := j₁ + ell * (m : ℤ)
  let j₄ : ℤ := j₂ + ell * (m : ℤ)
  have h34 : j₃ < j₄ := by dsimp [j₃, j₄]; omega
  have h24 : j₂ < j₄ := h23.trans h34
  refine ⟨c 0 j₁, c 0 j₂, c 0 j₄, ?_, hmono h12, hmono h24, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hroot j₁
    · exact hroot j₂
    · exact hroot j₄
  let E : Set Ω := {w | w ∈ forwardPairEvent d n (cutThickness n) c j₁ j₂ ∧
    w ∈ forwardPairEvent d n (cutThickness n) c j₃ j₄}
  let Good : Set Ω := {w | IsMetricConfig (π w) ∧
    (∀ x, arrowPath (d w) x ∈ rays (π w) x) ∧
    ∀ x, dir (arrowPath (d w) x) ⊆ contactArc μ r}
  have hgood : ∀ᵐ w ∂Q, w ∈ Good := by
    filter_upwards [hE.ae_factor (AhlbergHoffman.A2.ae_isMetricConfig P hP),
      hgeo, hdir] with w hw hg hd'
    exact ⟨hw, hg, hd'⟩
  have hposGood : 0 < Q (E ∩ Good) := by
    rw [Set.inter_comm, Measure.measure_inter_eq_of_ae hgood]
    exact hrec
  apply lt_of_lt_of_le hposGood
  apply measure_mono
  intro w hw
  obtain ⟨⟨hp, hq⟩, hmetric, hg, hdir'⟩ := hw
  obtain ⟨hd12, hs1, hs2⟩ := hp
  obtain ⟨hd34, hs3, hs4⟩ := hq
  let G : ℤ → ℕ → Z2 := fun j => arrowPath (d w) (c 0 j)
  have hadj : ∀ j k, Planar.squareLattice.Adj (G j k) (G j (k + 1)) :=
    fun j k => threeRaysMain_arrowPath_adj_of_rays (hg (c 0 j)) k
  have ht : ∀ j, Tendsto (fun k => normalCoord n (G j k)) atTop atTop :=
    fun j => threeRaysMain_arrowPath_tendsto_normal_of_dir μ r hr n w (c 0 j)
      hmetric (hg _) (hdir' _) hcone
  have h0 (j : ℤ) : G j 0 = c 0 j := rfl
  have hnormal (j : ℤ)
      (hs : ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (G j k)) :
      normalCoord n (G j 0) = cutThickness n := by
    -- The normal coordinate increases by at most one on the first edge.
    have hb := abs_le.mp (threeRaysMain_normalCoord_step_bound hn (hadj j 0))
    simp only [Nat.zero_add] at hb
    have h1 := hs 1 (by omega)
    have hle := (hroot j).2
    change normalCoord n (G j 0) ≤ cutThickness n at hle
    omega
  have hge (j : ℤ)
      (hs : ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (G j k)) :
      ∀ k, cutThickness n ≤ normalCoord n (G j k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (hnormal j hs).ge
    · exact (hs k hk).le
  have hbetween {a b e : ℤ} (hab : a < b) (hbe : b < e)
      (hsa : ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (G a k))
      (hsb : ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (G b k))
      (hse : ∀ k : ℕ, 0 < k → cutThickness n < normalCoord n (G e k))
      (hae : ¬ Disjoint (Set.range (G a)) (Set.range (G e))) :
      ¬ Disjoint (Set.range (G b)) (Set.range (G a)) ∨
      ¬ Disjoint (Set.range (G b)) (Set.range (G e)) := by
    rw [Set.not_disjoint_iff] at hae
    obtain ⟨z, ⟨i, rfl⟩, j, hij⟩ := hae
    have heq : G a i = G e j := hij.symm
    have h := exists_meet_of_cut_between hn (hadj a) (hadj b) (hadj e)
      (hnormal a hsa) (hnormal b hsb) (hnormal e hse)
      (by simpa only [h0] using hmono hab) (by simpa only [h0] using hmono hbe)
      (hge a hsa) (hge b hsb) (hge e hse) (ht b) heq
    rcases h with ⟨k, l, h⟩ | ⟨k, l, h⟩
    · exact Or.inl fun hd => (Set.disjoint_left.1 hd) ⟨k, rfl⟩ ⟨l, h.symm⟩
    · exact Or.inr fun hd => (Set.disjoint_left.1 hd) ⟨k, rfl⟩ ⟨l, h.symm⟩
  have hco {a b : ℤ} (h : ¬ Disjoint (Set.range (G a)) (Set.range (G b))) :
      Coalesce (G a) (G b) := by
    by_contra hnco
    exact h ((threeRaysMain_not_coalesce_iff_disjoint (d w) (c 0 a) (c 0 b)).1 hnco)
  have hnot {a b : ℤ} (h : Coalesce (G a) (G b)) :
      ¬ Disjoint (Set.range (G a)) (Set.range (G b)) := by
    intro hd'
    exact ((threeRaysMain_not_coalesce_iff_disjoint (d w) (c 0 a) (c 0 b)).2 hd') h
  have hd24 : Disjoint (Set.range (G j₂)) (Set.range (G j₄)) := by
    by_contra h
    rcases hbetween h23 h34 hs2 hs3 hs4 h with h32 | h34'
    · exact hnot (R418.Coalesce.trans (hco h32) (hco h)) hd34
    · exact h34' hd34
  have hd14 : Disjoint (Set.range (G j₁)) (Set.range (G j₄)) := by
    by_contra h
    rcases hbetween h12 h24 hs1 hs2 hs4 h with h21 | h24'
    · exact h21 hd12.symm
    · exact h24' hd24
  refine ⟨hd12, hd24, hd14, ?_⟩
  intro x hx k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact hs1 k hk
  · exact hs2 k hk
  · exact hs4 k hk

end AhlbergHoffman.A2.PartA
