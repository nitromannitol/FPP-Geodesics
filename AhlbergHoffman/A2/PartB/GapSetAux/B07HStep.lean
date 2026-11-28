/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.B07HFrame
public import AhlbergHoffman.A2.PartB.IdealAux.DirConv
public import AhlbergHoffman.A2.PartB.Planar.DigitalWest

/-!
# The angular step and west rays (B07H)
-/

@[expose] public section

open Filter Set Complex Real
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB AhlbergHoffman.A2.PartB.Late

namespace AhlbergHoffman.A2.PartB.B07H

/-- A ray whose accumulation directions avoid a cone twice as wide eventually avoids the cone. -/
theorem eventually_not_inWestCone (A : Plane ≃ₗᵢ[ℝ] Plane) {τ : ℝ} (hτ : 0 < τ)
    {g : ℕ → ℤ × ℤ} (hg : Function.Injective g)
    (hsub : ∀ u ∈ dir g, ¬ InWestCone A (2 * τ) u) :
    ∀ᶠ k in atTop, ¬ InWestCone A τ (toPlane (g k)) := by
  have hopen : IsOpen {u : Plane | τ * -(A u) 0 < |(A u) 1|} := by
    have h0 : Continuous fun u : Plane => (A u) 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp A.continuous
    have h1 : Continuous fun u : Plane => (A u) 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp A.continuous
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hdir : dir g ⊆ {u : Plane | τ * -(A u) 0 < |(A u) 1|} := by
    intro u hu
    have hn := hu.1
    have hs : ‖A u‖ ^ 2 = (A u 0) ^ 2 + (A u 1) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [A.norm_map, hn] at hs
    have hc := hsub u hu
    unfold InWestCone at hc
    push Not at hc
    show τ * -(A u) 0 < |(A u) 1|
    rcases le_or_gt (-(A u) 0) 0 with h | h
    · by_contra hcon
      push Not at hcon
      have h1 : |(A u) 1| = 0 := le_antisymm (by nlinarith [abs_nonneg ((A u) 1)]) (abs_nonneg _)
      have h2 : (A u) 1 = 0 := abs_eq_zero.mp h1
      have h3 : (A u) 0 = 0 := by nlinarith
      rw [h2, h3] at hs; norm_num at hs
    · nlinarith
  filter_upwards [eventually_unitDir_mem_of_dir_subset hg hopen hdir] with k hk
  intro hcone
  unfold InWestCone at hcone
  have e : A (unitDir (g k)) = ‖toPlane (g k)‖⁻¹ • A (toPlane (g k)) := by
    rw [unitDir, map_smul]
  have hk' : τ * -(A (unitDir (g k))) 0 < |(A (unitDir (g k))) 1| := hk
  rw [e] at hk'
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul] at hk'
  have hpos : 0 ≤ ‖toPlane (g k)‖⁻¹ := by positivity
  rw [abs_of_nonneg hpos] at hk'
  nlinarith

/-- An `A`-west lattice ray eventually in any cone around west. -/
theorem exists_west_ray (A : Plane ≃ₗᵢ[ℝ] Plane) {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : ℕ → ℤ × ℤ, Planar.IsRay Planar.squareLattice E ∧
      ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)) := by
  obtain ⟨S, hS, -, hdir, -⟩ := exists_digital_west_ray A 0
  refine ⟨S, hS, ?_⟩
  have hopen := isOpen_inWestCone A τ
  have hsub : dir S ⊆ {x | InWestCone A τ x} := by
    rw [hdir]
    intro u hu
    rw [mem_singleton_iff] at hu
    subst hu
    show |(A (A.symm (EuclideanSpace.single 0 (-1)))) 1| < τ * -(A (A.symm (EuclideanSpace.single 0 (-1)))) 0
    rw [A.apply_symm_apply]
    simp [hτ]
  filter_upwards [eventually_unitDir_mem_of_dir_subset hS.2 hopen hsub] with k hk
  exact inWestCone_of_unitDir A hk


theorem norm_sub_sq_dot {x p : ℂ} (hx : ‖x‖ = 1) :
    ‖x - p‖ ^ 2 = 1 - 2 * (x.re * p.re + x.im * p.im) + ‖p‖ ^ 2 := by
  have h1 : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖x - p‖ ^ 2 = (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h3 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hx] at h1
  rw [h2, h3]; nlinarith

theorem ball_between {z w v p : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hv : ‖v‖ = 1) (mz : ‖z - p‖ < r) (mw : ‖w - p‖ < r) (hzv : z.arg ≤ v.arg)
    (hvw : v.arg ≤ w.arg) (hwz : w.arg ≤ z.arg + π) : ‖v - p‖ < r := by
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) mz
  set k := (1 + ‖p‖ ^ 2 - r ^ 2) / 2 with hk
  have hk0 : 0 < k := by rw [hk]; nlinarith [sq_nonneg ‖p‖]
  have key : ∀ x : ℂ, ‖x‖ = 1 → (‖x - p‖ < r ↔ k < x.re * p.re + x.im * p.im) := by
    intro x hx
    have e := norm_sub_sq_dot (p := p) hx
    constructor
    · intro h
      have : ‖x - p‖ ^ 2 < r ^ 2 := by gcongr
      rw [hk]; nlinarith
    · intro h
      have : ‖x - p‖ ^ 2 < r ^ 2 := by rw [hk] at h; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hr0.le this
  rw [key _ hv]
  rw [key _ hz] at mz
  rw [key _ hw] at mw
  exact dot_between hk0 hz hw hv mz mw hzv hvw hwz


/-- The angular step for a small ball, with the directions of the two outer rays in a window of
length `π` of arguments in the frame `A`. -/
theorem hit_step {A : Plane ≃ₗᵢ[ℝ] Plane} (hdet : LinearMap.det A.toLinearMap = 1)
    {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ') {g₁ g g₂ E : ℕ → ℤ × ℤ}
    (hg₁ : Planar.IsRay Planar.squareLattice g₁) (hg : Planar.IsRay Planar.squareLattice g)
    (hg₂ : Planar.IsRay Planar.squareLattice g₂) (hE : Planar.IsRay Planar.squareLattice E)
    (hd₁ : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → g₁ j ≠ g k)
    (hd₂ : ∃ K : ℕ, ∀ j k, K ≤ j → K ≤ k → g j ≠ g₂ k)
    (hEc : ∀ᶠ k in atTop, InWestCone A τ (toPlane (E k)))
    (h₁c : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (g₁ k)))
    (hc : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (g k)))
    (h₂c : ∀ᶠ k in atTop, ¬ InWestCone A τ' (toPlane (g₂ k)))
    (h1 : EndsCCW E g₁ g) (h2 : EndsCCW E g g₂)
    (hne : (dir g).Nonempty) (hcpt : IsCompact (dir g)) (hcon : IsConnected (dir g))
    (s : ℝ) (hwin : ∀ u ∈ dir g₁ ∪ dir g₂, s ≤ (toC (A u)).arg ∧ (toC (A u)).arg ≤ s + π)
    {q : Plane} {r : ℝ} (hr : r < 1)
    (hao : (dir g₁ ∩ Metric.ball q r).Nonempty) (hbo : (dir g₂ ∩ Metric.ball q r).Nonempty) :
    (dir g ∩ Metric.ball q r).Nonempty := by
  have hd : ∀ x : Plane, dist x q = ‖toC (A x) - toC (A q)‖ := fun x => by
    rw [dist_eq_norm, ← toC_sub, norm_toC, ← map_sub, A.norm_map]
  have hnorm : ∀ x : Plane, ‖toC (A x)‖ = ‖x‖ := fun x => by rw [norm_toC, A.norm_map]
  set O : Set Plane := {x | x ∈ Metric.ball q r ∧ ‖x‖ = 1 ∧ s ≤ (toC (A x)).arg ∧
    (toC (A x)).arg ≤ s + π} with hO
  have hOconv : ∀ u ∈ O, ∀ w ∈ O, ∀ v : Plane, ‖v‖ = 1 → ¬ InWestCone A τ' v →
      angW A u ≤ angW A v → angW A v ≤ angW A w → v ∈ O := by
    intro u hu w hw v hv _ huv hvw
    obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
    have a1 : (toC (A u)).arg ≤ (toC (A v)).arg := by unfold angW at huv; linarith
    have a2 : (toC (A v)).arg ≤ (toC (A w)).arg := by unfold angW at hvw; linarith
    refine ⟨?_, hv, by linarith, by linarith⟩
    rw [Metric.mem_ball, hd]
    rw [Metric.mem_ball, hd] at hu1 hw1
    exact ball_between hr ((hnorm u).trans hu2) ((hnorm w).trans hw2) ((hnorm v).trans hv)
      hu1 hw1 a1 a2 (by linarith)
  obtain ⟨pa, hpa, hpaO⟩ := hao
  obtain ⟨pb, hpb, hpbO⟩ := hbo
  have hres := dir_meets_of_bracket (O := O) hdet hτ hττ' hg₁ hg hg₂ hE hd₁ hd₂ hEc h₁c hc h₂c h1 h2
    hne hcpt hcon (fun u hu _ w hw _ v hv hv' h1 h2 => hOconv u hu w hw v hv hv' h1 h2)
    ⟨pa, hpa, hpaO, hpa.1, (hwin pa (Or.inl hpa)).1, (hwin pa (Or.inl hpa)).2⟩
    ⟨pb, hpb, hpbO, hpb.1, (hwin pb (Or.inr hpb)).1, (hwin pb (Or.inr hpb)).2⟩
  obtain ⟨v, hv, hvO⟩ := hres
  exact ⟨v, hv, hvO.1⟩

end AhlbergHoffman.A2.PartB.B07H
