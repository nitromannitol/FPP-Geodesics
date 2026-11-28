/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainEnds
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.A2.PartB.LateAux.Curve.EndSides
public import AhlbergHoffman.A2.PartA.EndOrderAux
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.Infra.RayGlue

/-!
# The side of the first return and of the tails of `G_α(y)`, `G_{-β}(y)`

For a bigeodesic `q ∈ Qbi_{x,I}(ω)` written as the line of its two halves
`q⁻ n = q(-n)`, `q⁺ n = q n` (directions `∓u`, `u = u_{ρ(q⁺)}` with `u₂ > 0`):

* the first return `y` lies to the right of `q`: the horizontal ray from `y` avoids `Q⁺(x, H₀) ∪ Q⁻(x, H₀) ⊇ range q`
  (cone confinement of the halves) and its end is between the ends of `q⁻` and `q⁺` (`EndsCCW q⁻ g q⁺`);
* the tails of `G_α(y)` and `G_{-β}(y)` lie to the left of `q`: their accumulation directions `d` have
  `det(u, d) > 0` (contact directions move counterclockwise as `r` decreases along `J`; `S_ρ = {u}`,
  `I_{p_ρ} = {ρ}` for a smooth slope), so `EndsCCW q⁺ g q⁻`, and the side lemmas of the lines of rays turn this into
  an eventual left side.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open PartA

namespace TelescopingAux

/-- `ℓ s_J ≥ 2 H₀ + 10`. -/
theorem sJ_mul_ell_ge (H₀ : ℝ) : 2 * H₀ + 10 ≤ sJ * (ell H₀ : ℝ) := by
  unfold ell sJ
  have h := Nat.le_ceil ((2 * H₀ + 10) / (1 / 3 : ℝ))
  generalize ⌈(2 * H₀ + 10) / (1 / 3 : ℝ)⌉₊ = c at h ⊢
  have e : (2 * H₀ + 10) / (1 / 3 : ℝ) = 3 * (2 * H₀ + 10) := by ring
  rw [e] at h
  push_cast
  linarith

/-- The horizontal ray from a later point of the lattice avoids both cones of `x`. -/
theorem horizRay_not_mem_cones {H₀ : ℝ} (hH₀ : 1 ≤ H₀) {x y : Vertex} (hx : x ∈ horizLattice H₀)
    (hy : y ∈ horizLattice H₀) (hxy : x.1 < y.1) (k : ℕ) :
    horizRay y k ∉ Qplus x H₀ ∧ horizRay y k ∉ Qminus x H₀ := by
  obtain ⟨k', rfl⟩ := hx
  obtain ⟨k₀, rfl⟩ := hy
  have hℓ : (0 : ℤ) < (ell H₀ : ℤ) := by
    have := two_le_ell H₀
    omega
  have hkk : k' < k₀ := by
    by_contra hcon
    push Not at hcon
    have : (ell H₀ : ℤ) * k₀ ≤ (ell H₀ : ℤ) * k' := mul_le_mul_of_nonneg_left hcon hℓ.le
    simp only at hxy
    omega
  have hge : (ell H₀ : ℤ) ≤ (ell H₀ : ℤ) * k₀ - (ell H₀ : ℤ) * k' := by
    have : (ell H₀ : ℤ) * (k₀ - k') ≥ (ell H₀ : ℤ) * 1 := mul_le_mul_of_nonneg_left (by omega) hℓ.le
    linarith
  have hrel : (ell H₀ : ℝ) ≤ |(ell H₀ : ℝ) * k₀ + k - (ell H₀ : ℝ) * k'| := by
    refine le_trans ?_ (le_abs_self _)
    have h1 : ((ell H₀ : ℤ) : ℝ) ≤ (((ell H₀ : ℤ) * k₀ : ℤ) : ℝ) - (((ell H₀ : ℤ) * k' : ℤ) : ℝ) := by
      exact_mod_cast hge
    push_cast at h1
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hs := sJ_mul_ell_ge H₀
  have hsJ : (0 : ℝ) < sJ := by norm_num [sJ]
  have hmul : sJ * (ell H₀ : ℝ) ≤ sJ * |(ell H₀ : ℝ) * k₀ + k - (ell H₀ : ℝ) * k'| :=
    mul_le_mul_of_nonneg_left hrel hsJ.le
  constructor
  · intro h
    rw [mem_Qplus] at h
    simp only [horizRay, sub_self] at h
    push_cast at h
    linarith
  · intro h
    rw [mem_Qminus] at h
    simp only [horizRay, sub_self, neg_zero] at h
    push_cast at h
    linarith

theorem mem_rays_root {ω : Config} {x : Vertex} {g : ℕ → Vertex} (h : g ∈ rays ω x) :
    g ∈ rays ω (g 0) := h.1.symm ▸ h

/-- The line of the two halves of an injective `q`. -/
theorem lineOfRays_neg_pos_eq {q : ℤ → Vertex} (hq : Function.Injective q) :
    Planar.lineOfRays (fun n : ℕ => q (-(n : ℤ))) (fun n : ℕ => q n) = q := by
  have hsplit : Planar.splitIndex (fun n : ℕ => q (-(n : ℤ))) (fun n : ℕ => q n) = 0 := by
    refine Planar.splitIndex_eq (d := 0) (fun k hk => ?_) ?_
    · have : k = 0 := by omega
      subst this
      simp
    · intro h
      have := hq h
      simp at this
  funext n
  simp only [Planar.lineOfRays, hsplit, zero_add]
  split_ifs with h
  · rw [Int.toNat_of_nonneg h]
  · congr 1
    omega

theorem posHalf_ne_negHalf {q : ℤ → Vertex} (hq : Function.Injective q) :
    (fun n : ℕ => q n) ≠ (fun n : ℕ => q (-(n : ℤ))) := by
  intro h
  have := hq (congrFun h 1)
  simp at this

/-- The first return lies to the right of `q`: the horizontal ray `y + (k, 0)` avoids both halves of `q`, and its end
lies between the ends `-u` of `q⁻` and `u` of `q⁺`. -/
theorem isRightOf_horiz {ω : Config} (hω : IsMetricConfig ω) {x y : Vertex} {q : ℤ → Vertex}
    (hqi : Function.Injective q) (hqp : (fun n : ℕ => q n) ∈ rays ω x)
    (hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x) {u : Plane} (hu1 : 0 < u 1)
    (hdp : dir (fun n : ℕ => q n) = {u}) (hdm : dir (fun n : ℕ => q (-(n : ℤ))) = {-u})
    (hga : Disjoint (range (horizRay y)) (range (fun n : ℕ => q (-(n : ℤ)))))
    (hgb : Disjoint (range (horizRay y)) (range (fun n : ℕ => q n))) : Planar.IsRightOf q y := by
  have hne := posHalf_ne_negHalf hqi
  have h0 : (fun n : ℕ => q n) 0 = (fun n : ℕ => q (-(n : ℤ))) 0 := by simp
  have hap := Glue.isRay_planar hω.1 hqm.2
  have hbp := Glue.isRay_planar hω.1 hqp.2
  have hat := Glue.treeLike_of_mem_rays hω.2.2 hqm hqp
  have fin1 : (range (fun n : ℕ => q (-(n : ℤ))) ∩ range (horizRay y)).Finite := by
    rw [Set.inter_comm, Set.disjoint_iff_inter_eq_empty.1 hga]
    exact finite_empty
  have fin2 : (range (horizRay y) ∩ range (fun n : ℕ => q n)).Finite := by
    rw [Set.disjoint_iff_inter_eq_empty.1 hgb]
    exact finite_empty
  have fin3 : (range (fun n : ℕ => q (-(n : ℤ))) ∩ range (fun n : ℕ => q n)).Finite :=
    finite_inter_of_treeLike_ne hat h0.symm hne.symm
  have hends := endsCCW_neg_horiz_pos hap (isRay_horizRay y) hbp fin1 fin2 fin3 hu1 hdm
    (dir_horizRay y) hdp
  have hside := (PartB.Late.endsCCW_iff_isRightOf_of_disjoint hap hbp (isRay_horizRay y) h0
    hat hne.symm hga hgb).1 hends
  rw [lineOfRays_neg_pos_eq hqi] at hside
  simpa [horizRay] using hside

/-- The remote tail of a ray whose accumulation directions are strictly counterclockwise of `u` lies to the left
of `q`. -/
theorem tail_isLeftOf {ω : Config} (hω : IsMetricConfig ω) {x y : Vertex} {q : ℤ → Vertex}
    (hqi : Function.Injective q) (hqp : (fun n : ℕ => q n) ∈ rays ω x)
    (hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x) {u : Plane} (hu : ‖u‖ = 1)
    (hdp : dir (fun n : ℕ => q n) = {u}) (hdm : dir (fun n : ℕ => q (-(n : ℤ))) = {-u})
    {g : ℕ → Vertex} (hg : g ∈ rays ω y) (hdg : ∀ d ∈ dir g, 0 < u 0 * d 1 - u 1 * d 0) :
    ∀ᶠ n in atTop, Planar.IsLeftOf q (g n) := by
  have hne := posHalf_ne_negHalf hqi
  have h0 : (fun n : ℕ => q n) 0 = (fun n : ℕ => q (-(n : ℤ))) 0 := by simp
  have hncp : ¬ Coalesce g (fun n : ℕ => q n) := by
    intro hc
    have hu' : u ∈ dir g := by rw [dir_eq_of_coalesce hc, hdp]; exact mem_singleton u
    have := hdg u hu'
    nlinarith
  have hncm : ¬ Coalesce g (fun n : ℕ => q (-(n : ℤ))) := by
    intro hc
    have hu' : -u ∈ dir g := by rw [dir_eq_of_coalesce hc, hdm]; exact mem_singleton _
    have := hdg (-u) hu'
    simp at this
    nlinarith
  have hap := Glue.isRay_planar hω.1 hqp.2
  have hgp := Glue.isRay_planar hω.1 hg.2
  have hmp := Glue.isRay_planar hω.1 hqm.2
  have fin1 : (range (fun n : ℕ => q n) ∩ range g).Finite := by
    rw [Set.inter_comm]
    exact finite_range_inter_of_not_coalesce hω (mem_rays_root hg) (mem_rays_root hqp) hncp
  have fin2 : (range g ∩ range (fun n : ℕ => q (-(n : ℤ)))).Finite :=
    finite_range_inter_of_not_coalesce hω (mem_rays_root hg) (mem_rays_root hqm) hncm
  have fin3 : (range (fun n : ℕ => q n) ∩ range (fun n : ℕ => q (-(n : ℤ)))).Finite :=
    finite_inter_of_treeLike_ne (Glue.treeLike_of_mem_rays hω.2.2 hqp hqm) h0 hne
  have hends := endsCCW_pos_tail_neg hap hgp hmp fin1 fin2 fin3 hu hdp hdg hdm
  have hright := (PartB.Transfer.endsCCW_iff_eventually_isRightOf_lineOfRays hω hqp hqm hne hg hncp
    hncm).1 hends
  filter_upwards [hright] with n hn
  have hleft := PartC.OuterConeArcs.left_of_right_swap h0 hne hn
  rwa [lineOfRays_neg_pos_eq hqi] at hleft

end TelescopingAux

open TelescopingAux

/-- **Sides of the first return and of the tails**: the first return lies to
the right of every `q ∈ Qbi_{x,I}(ω)`, the remote tails of `G_α(y)` and `G_{-β}(y)` to its left. -/
theorem Route.F309 (hF238 : Stmt.F238) (hF239 : Stmt.F239) (hF138 : Stmt.F138) (hF135 : Stmt.F135) :
    Stmt.F309 := by
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB
  have hαD : α ∈ slopeSet P := hQ.1 hαβ.1
  have hβD : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  have hCα := hC α hαD
  have hCβ := hC (-β) hβD
  have hC1 : J.C1 μ := hJ.2.2.2.2.2.1
  have hαarc : α ∈ J.arc μ := hαβ.2.1
  have hβarc : β ∈ J.arc μ := hαβ.2.2.2.1
  filter_upwards [ae_isMetricConfig P hP, hF238 P hP hμ hQ hC hJ, hF239 P hP hμ hQ hC hJ,
    hF138 P hP hμ hQ, hCα.1.1.2.1, hCβ.1.1.2.1, ae_dir_subset_contactArc P hP μ hμ hCα.1,
    ae_dir_subset_contactArc P hP μ hμ hCβ.1] with ω hω h238 h239 h138 hGα hGβ hdα hdβ
  intro x hx hωB y hy q hq
  obtain ⟨hq0, hqi, hqb, ⟨ρ, hρI, hρlin⟩, -⟩ := hq
  obtain ⟨hρarc, hrαρ, hrρβ⟩ := hρI
  obtain ⟨hρsm, ⟨hlinm, -⟩, hρsm', u, huρ, -, hdp, hdm⟩ := h138 q hqi hqb ρ hρlin
  have hqp : (fun n : ℕ => q n) ∈ rays ω x := ⟨by simpa using hq0, by simpa using hqb 0⟩
  have hqm : (fun n : ℕ => q (-(n : ℤ))) ∈ rays ω x :=
    ⟨by simpa using hq0, by simpa using R418.Sector.isBigeodesic_neg hqb 0⟩
  have hcone : coneHeight C J ω x ≤ (H₀ : EReal) := ((hB x hx).2.1 hωB).1
  have hqpQ := h238 x H₀ hcone _ hqp ρ ⟨hρsm.1, hρarc⟩ hρlin
  have hqmQ := h239 x H₀ hcone _ hqm (-ρ) hρsm'.1 (by rwa [neg_neg]) hlinm
  have hga : Disjoint (range (horizRay y)) (range (fun n : ℕ => q (-(n : ℤ)))) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨k, rfl⟩ ⟨n, hn⟩
    have h := hqmQ n
    simp only at hn
    rw [hn] at h
    exact (horizRay_not_mem_cones hH₀ hx hy.1 hy.2.1 k).2 h
  have hgb : Disjoint (range (horizRay y)) (range (fun n : ℕ => q n)) := by
    refine Set.disjoint_left.2 ?_
    rintro z ⟨k, rfl⟩ ⟨n, hn⟩
    have h := hqpQ n
    simp only at hn
    rw [hn] at h
    exact (horizRay_not_mem_cones hH₀ hx hy.1 hy.2.1 k).1 h
  have hu_mem : u ∈ contactArc μ ρ := by rw [huρ]; exact mem_singleton u
  have hu1 : 0 < u 1 := ConeConfinementAux.contact_vertical_pos hC1 hρarc hu_mem
  have hun : ‖u‖ = 1 := hu_mem.1
  have hsupp : supportSet μ ((μ.1 u)⁻¹ • u) = {ρ} := by
    obtain ⟨u', hu'1, -, hsupp'⟩ := hF135 P hP hμ hρsm
    have h : u = u' := Set.singleton_eq_singleton_iff.1 (huρ.symm.trans hu'1)
    rw [h]
    exact hsupp'
  refine ⟨isRightOf_horiz hω hqi hqp hqm hu1 hdp hdm hga hgb, ?_, ?_⟩
  · refine tail_isLeftOf hω hqi hqp hqm hun hdp hdm (hGα y) ?_
    intro d hd
    have hd' := hdα y hd
    exact contact_det_pos_of_r_lt hαarc.1 hρarc.1 hd' hu_mem
      (ConeConfinementAux.contact_vertical_pos hC1 hαarc hd') hu1 hsupp hrαρ
  · refine tail_isLeftOf hω hqi hqp hqm hun hdp hdm (hGβ y) ?_
    intro d hd
    have hd' : -d ∈ contactArc μ β := R418.Allrays.neg_mem_contactArc (hdβ y hd)
    have h := contact_det_neg_of_lt_r hρarc.1 hβarc.1 hd' hu_mem
      (ConeConfinementAux.contact_vertical_pos hC1 hβarc hd') hu1 hsupp hrρβ
    simp only [PiLp.neg_apply] at h
    linarith

end AhlbergHoffman.A2.PartF
