/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
import AhlbergHoffman.R413.Chunk.Path
import AhlbergHoffman.R418.Back.Anc
import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.R418.Rayb.Cocycle

/-!
# Successors and ancestors of a coalescing family of rays

Pathwise helper facts for the characterization of bigeodesic arms by infinite ancestry.
-/

@[expose] public section

open scoped NNReal

namespace AhlbergHoffman.A2.PartC

/-- The first-step successor associated with a family of rays. -/
def raySuccessor (H : ℤ × ℤ → ℕ → ℤ × ℤ) (x : ℤ × ℤ) : ℤ × ℤ := H x 1

/-- In a coalescing family, every step is tight for the common Busemann function. -/
theorem isTightSuccessor_ray_step {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (hcoal : ∀ y z, Coalesce (H y) (H z))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B) (z : ℤ × ℤ) (k : ℕ) :
    IsTightSuccessor ω B (H z k) (H z (k + 1)) := by
  have hBz : IsBusemann ω (H z) B := R418.IsBusemann.of_coalesce hB (hcoal 0 z)
  obtain ⟨-, hRay⟩ := hH z
  have hcal := R418.isBusemann_calibration hBz hRay (Nat.le_succ k)
  obtain ⟨hadj, hgeo⟩ := hRay
  have hgeo1 := hgeo k 1
  have hgeo1R := congrArg (fun t : ℝ≥0 => (t : ℝ)) hgeo1
  have hcost : (walkCost ω (raySegment (H z) hadj k 1) : ℝ) =
      (ω ⟨s(H z k, H z (k + 1)), hadj k⟩ : ℝ) := by
    rw [R418.Exist.walkCost_raySegment]
    simp
  refine ⟨hadj k, ?_⟩
  calc
    B (H z k) (H z (k + 1)) = passageTime ω (H z k) (H z (k + 1)) := hcal
    _ = (walkCost ω (raySegment (H z) hadj k 1) : ℝ) := hgeo1R.symm
    _ = (ω ⟨s(H z k, H z (k + 1)), hadj k⟩ : ℝ) := hcost

/-- A Busemann function is tight on every step of the ray along which it is defined. -/
theorem isTightSuccessor_of_isBusemann_ray {ω : Config} {g : ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hRay : IsRay ω g) (hB : IsBusemann ω g B) (k : ℕ) :
    IsTightSuccessor ω B (g k) (g (k + 1)) := by
  have hcal := R418.isBusemann_calibration hB hRay (Nat.le_succ k)
  obtain ⟨hadj, hgeo⟩ := hRay
  have hgeo1 := hgeo k 1
  have hgeo1R := congrArg (fun t : ℝ≥0 => (t : ℝ)) hgeo1
  have hcost : (walkCost ω (raySegment g hadj k 1) : ℝ) =
      (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) := by
    rw [R418.Exist.walkCost_raySegment]
    simp
  refine ⟨hadj k, ?_⟩
  calc
    B (g k) (g (k + 1)) = passageTime ω (g k) (g (k + 1)) := hcal
    _ = (walkCost ω (raySegment g hadj k 1) : ℝ) := hgeo1R.symm
    _ = (ω ⟨s(g k, g (k + 1)), hadj k⟩ : ℝ) := hcost

/-- The first-step map iterates exactly along every ray of the family. -/
theorem iterate_raySuccessor {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (hcoal : ∀ y z, Coalesce (H y) (H z))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    (huniq : ∀ y z, IsTightSuccessor ω B y z → z = H y 1) (x : ℤ × ℤ) (k : ℕ) :
    (raySuccessor H)^[k] x = H x k := by
  have hcompat (z : ℤ × ℤ) (j : ℕ) :
      raySuccessor H (H z j) = H z (j + 1) := by
    exact (huniq _ _ (isTightSuccessor_ray_step hH hcoal hB z j)).symm
  induction k with
  | zero =>
      obtain ⟨hroot, -⟩ := hH x
      simp [hroot]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [ih, hcompat]

/-- A ray from a vertex of a compatible family is the corresponding tail. -/
theorem rayFamily_tail {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (hcoal : ∀ y z, Coalesce (H y) (H z))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    (huniq : ∀ y z, IsTightSuccessor ω B y z → z = H y 1)
    (x : ℤ × ℤ) (i j : ℕ) : H (H x i) j = H x (i + j) := by
  have hcompat (z : ℤ × ℤ) (k : ℕ) :
      raySuccessor H (H z k) = H z (k + 1) := by
    exact (huniq _ _ (isTightSuccessor_ray_step hH hcoal hB z k)).symm
  induction j with
  | zero => exact (hH (H x i)).1
  | succ j ih =>
      calc
        H (H x i) (j + 1) = raySuccessor H (H (H x i) j) := (hcompat (H x i) j).symm
        _ = raySuccessor H (H x (i + j)) := by rw [ih]
        _ = H x ((i + j) + 1) := hcompat x (i + j)
        _ = H x (i + (j + 1)) := by congr 1

/-- Every vertex of the square lattice has finitely many neighbors. -/
theorem finite_grid_neighbors (v : ℤ × ℤ) : {u : ℤ × ℤ | grid.Adj u v}.Finite := by
  refine Set.Finite.subset
    ((Set.finite_singleton (v + (0, 1))).insert (v + (1, 0)) |>.insert (v - (0, 1)) |>.insert
      (v - (1, 0))) ?_
  intro u hu
  rcases R413.grid_adj_iff.mp hu with hv | hv | hv | hv
  · have heq : u = v - (1, 0) := by rw [hv]; simp
    simp [heq]
  · have heq : u = v - (0, 1) := by rw [hv]; simp
    simp [heq]
  · simp [hv]
  · simp [hv]

/-- There are finitely many predecessors under the first-step map. -/
theorem finite_raySuccessor_predecessors {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (v : ℤ × ℤ) :
    {u : ℤ × ℤ | raySuccessor H u = v}.Finite := by
  refine (finite_grid_neighbors v).subset ?_
  intro u hu
  change grid.Adj u v
  obtain ⟨hroot, hr⟩ := hH u
  obtain ⟨hadj, -⟩ := hr
  have h := hadj 0
  rw [hroot] at h
  change H u 1 = v at hu
  rw [hu] at h
  exact h

/-- Infinite ancestry has an infinite backward chain for the first-step map. -/
theorem exists_backward_chain {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (hcoal : ∀ y z, Coalesce (H y) (H z))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    (huniq : ∀ y z, IsTightSuccessor ω B y z → z = H y 1) {x : ℤ × ℤ}
    (hx : (ancestors H x).Infinite) :
    ∃ z : ℕ → ℤ × ℤ, z 0 = x ∧ ∀ n, raySuccessor H (z (n + 1)) = z n := by
  let F := raySuccessor H
  have hOrbit (y : ℤ × ℤ) (k : ℕ) : F^[k] y = H y k :=
    iterate_raySuccessor hH hcoal hB huniq y k
  have hAnc (y : ℤ × ℤ) : ancestors H y = R418.Back.anc F y := by
    ext u
    simp only [ancestors, R418.Back.anc, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k, by rw [hOrbit u k]; exact hk⟩
    · exact ⟨k, by rw [hOrbit u k] at hk; exact hk⟩
  have hpred (v : ℤ × ℤ) (hv : (ancestors H v).Infinite) :
      ∃ u, F u = v ∧ (ancestors H u).Infinite := by
    have hv' : v ∈ R418.Back.infAnc F := by
      change (R418.Back.anc F v).Infinite
      rw [← hAnc v]
      exact hv
    obtain ⟨u, hu, hui⟩ :=
      R418.Back.exists_pred_mem_infAnc (finite_raySuccessor_predecessors hH v) hv'
    refine ⟨u, hu, ?_⟩
    change (R418.Back.anc F u).Infinite at hui
    rw [hAnc u]
    exact hui
  let P : {v : ℤ × ℤ // (ancestors H v).Infinite} → {v : ℤ × ℤ // (ancestors H v).Infinite} :=
    fun v => ⟨Classical.choose (hpred v.1 v.2), (Classical.choose_spec (hpred v.1 v.2)).2⟩
  have hP (v : {v : ℤ × ℤ // (ancestors H v).Infinite}) : F (P v).1 = v.1 :=
    (Classical.choose_spec (hpred v.1 v.2)).1
  let a : {v : ℤ × ℤ // (ancestors H v).Infinite} := ⟨x, hx⟩
  let z : ℕ → ℤ × ℤ := fun n => (P^[n] a).1
  refine ⟨z, ?_, ?_⟩
  · rfl
  · intro n
    change F (P^[n + 1] a).1 = (P^[n] a).1
    rw [Function.iterate_succ_apply']
    exact hP (P^[n] a)

/-- A shift of a two-sided path eventually agrees with its nonnegative arm. -/
theorem coalesce_integer_shift_nat_arm {L : ℤ → ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (hforward : ∀ k : ℕ, L (k : ℤ) = g k) (t : ℤ) :
    Coalesce (fun k : ℕ => L (t + (k : ℤ))) g := by
  let a := (-t).toNat
  let b := t.toNat
  have ht : t + (a : ℤ) = (b : ℤ) := by
    by_cases ht : 0 ≤ t
    · have hneg : -t ≤ 0 := by omega
      have ha : a = 0 := by simp [a, Int.toNat_of_nonpos hneg]
      have hb : (b : ℤ) = t := Int.toNat_of_nonneg ht
      omega
    · have ha : (a : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      have htle : t ≤ 0 := le_of_not_ge ht
      have hb : b = 0 := by simp [b, Int.toNat_of_nonpos htle]
      omega
  refine ⟨a, b, fun n => ?_⟩
  have hindex : t + ((a + n : ℕ) : ℤ) = ((b + n : ℕ) : ℤ) := by
    push_cast
    omega
  change L (t + ((a + n : ℕ) : ℤ)) = g (b + n)
  rw [hindex]
  exact hforward (b + n)

/-- Infinite ancestry supplies a simple bigeodesic with the prescribed forward ray. -/
theorem exists_bigeodesic_extension_of_infinite_ancestors {ω : Config}
    (hω : IsMetricConfig ω) {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH : ∀ z, H z ∈ rays ω z) (hcoal : ∀ y z, Coalesce (H y) (H z))
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H 0) B)
    (huniq : ∀ y z, IsTightSuccessor ω B y z → z = H y 1) (x : ℤ × ℤ)
    (hx : (ancestors H x).Infinite) :
    ∃ L : ℤ → ℤ × ℤ, Function.Injective L ∧ IsBigeodesic ω L ∧ L 0 = x ∧
      ∀ k : ℕ, L k = H x k := by
  obtain ⟨z, hz0, hzstep⟩ := exists_backward_chain hH hcoal hB huniq hx
  let F := raySuccessor H
  have hOrbit (y : ℤ × ℤ) (k : ℕ) : F^[k] y = H y k :=
    iterate_raySuccessor hH hcoal hB huniq y k
  have hchainLE (k m : ℕ) (hkm : k ≤ m) : F^[k] (z m) = z (m - k) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
        have hmpos : 1 ≤ m := by omega
        have hstepm : F (z m) = z (m - 1) := by
          have h := hzstep (m - 1)
          simpa [Nat.sub_add_cancel hmpos] using h
        calc
          F^[k + 1] (z m) = F^[k] (F (z m)) := by rw [Function.iterate_succ_apply]
          _ = F^[k] (z (m - 1)) := by rw [hstepm]
          _ = z ((m - 1) - k) := ih (m - 1) (by omega)
          _ = z (m - (k + 1)) := by congr 1; omega
  have hchainGE (m k : ℕ) (hmk : m ≤ k) : F^[k] (z m) = H x (k - m) := by
    have hdecomp : k = m + (k - m) := by omega
    calc
      F^[k] (z m) = F^[m + (k - m)] (z m) := congrArg (fun n => F^[n] (z m)) hdecomp
      _ = F^[k - m] (F^[m] (z m)) := by
        calc
          F^[m + (k - m)] (z m) = F^[(k - m) + m] (z m) :=
            congrArg (fun n => F^[n] (z m)) (Nat.add_comm m (k - m))
          _ = F^[k - m] (F^[m] (z m)) :=
            Function.iterate_add_apply (f := F) (k - m) m (z m)
      _ = F^[k - m] x := by
        rw [hchainLE m m (le_refl m), Nat.sub_self, hz0]
      _ = H x (k - m) := hOrbit x (k - m)
  let L : ℤ → ℤ × ℤ := fun n => H (z (-n).toNat) n.toNat
  have hLnat (n : ℕ) : L n = H x n := by
    simp [L, hz0]
  have hLzero : L 0 = x := by
    change H (z 0) 0 = x
    rw [hz0]
    exact (hH x).1
  have hLneg (n : ℕ) : L (-(n : ℤ)) = z n := by
    have hroot : H (z n) 0 = z n := (hH (z n)).1
    simp [L, hroot]
  have hbig : IsBigeodesic ω L := by
    intro i
    by_cases hi : 0 ≤ i
    · have hiNat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
      have hshift : (fun k : ℕ => L (i + (k : ℤ))) = H (H x i.toNat) := by
        funext k
        have hindex : i + (k : ℤ) = ((i.toNat + k : ℕ) : ℤ) := by
          rw [← hiNat]
          push_cast
          omega
        rw [hindex, hLnat]
        exact (rayFamily_tail hH hcoal hB huniq x i.toNat k).symm
      rw [hshift]
      exact (hH (H x i.toNat)).2
    · have hiNeg : i < 0 := lt_of_not_ge hi
      let m := (-i).toNat
      have hmcast : (m : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      have hiEq : i = -(m : ℤ) := by omega
      have hshift : (fun k : ℕ => L (i + (k : ℤ))) = H (z m) := by
        funext k
        by_cases hkm : k ≤ m
        · have hindex : i + (k : ℤ) = -((m - k : ℕ) : ℤ) := by
            rw [hiEq]
            omega
          calc
            L (i + (k : ℤ)) = L (-((m - k : ℕ) : ℤ)) := by rw [hindex]
            _ = z (m - k) := hLneg (m - k)
            _ = F^[k] (z m) := (hchainLE k m hkm).symm
            _ = H (z m) k := hOrbit (z m) k
        · have hmk : m ≤ k := by omega
          have hindex : i + (k : ℤ) = ((k - m : ℕ) : ℤ) := by
            rw [hiEq]
            omega
          calc
            L (i + (k : ℤ)) = L ((k - m : ℕ) : ℤ) := by rw [hindex]
            _ = H x (k - m) := hLnat (k - m)
            _ = H (z m) k := (hchainGE m k hmk).symm.trans (hOrbit (z m) k)
      rw [hshift]
      exact (hH (z m)).2
  have hLi : Function.Injective L := (Glue.isLine_planar hω.1 hbig).injective
  exact ⟨L, hLi, hbig, hLzero, hLnat⟩

end AhlbergHoffman.A2.PartC
