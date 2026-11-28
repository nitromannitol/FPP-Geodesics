/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Geometry.Exits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import AhlbergHoffman.Statements.Plane
import Mathlib.Tactic

/-! # Horizontal submotions of a fine partition and terminal-arc tests

The coordinate identities put good fine displacements in `𝒢_κ`, under the strict mesh
condition `H_m > 2(1+κ)δ_f/(1-κ)`. The polygon calculation applies to any submotion of
a regular piece; with `δ_f = 2ϱ` it gives horizontal drawdown at most `4dϱ`, and the
first coordinate realizes the max-norm displacement.

Access points are written as `ℝ × ℝ`. The corollary `FinePartition.submotion` connects
this to the fine partitions of `Geometry/Exits.lean`.
Plain real and planar inequalities; no measure appears.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.R415.Geometry

theorem horizontal_submotion {κ δ x y px py : ℝ} (hκ : 0 ≤ κ)
    (hpx : 0 ≤ px) (hpy : |py| ≤ κ*px)
    (hx : |x-px| ≤ 2*δ) (hy : |y-py| ≤ 2*δ) :
    -2*δ ≤ x ∧ |y| ≤ κ*x+2*(1+κ)*δ := by
  have hxl := (abs_le.mp hx).1
  have hxu := (abs_le.mp hx).2
  have hyl := (abs_le.mp hy).1
  have hyu := (abs_le.mp hy).2
  have hpyl := (abs_le.mp hpy).1
  have hpyu := (abs_le.mp hpy).2
  have hk := mul_le_mul_of_nonneg_left (show px ≤ x+2*δ by linarith) hκ
  exact ⟨by linarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem exists_fine_interval {M : ℕ} (τ : Fin (M+1) → ℝ)
    (hτ : StrictMono τ) (hM : 0 < M) {s : ℝ}
    (hs : s ∈ Icc (τ 0) (τ (Fin.last M))) :
    ∃ i : Fin M, s ∈ Icc (τ i.castSucc) (τ i.succ) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hh : s ≤ τ ⟨1,by omega⟩
    · exact ⟨0,hs.1,hh⟩
    · by_cases hm : M = 0
      · subst M
        exact False.elim (hh hs.2)
      · have ht : StrictMono (fun i : Fin (M+1) => τ i.succ) :=
          hτ.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
        obtain ⟨i,hi⟩ := ih (fun i => τ i.succ) ht (by omega)
          ⟨(lt_of_not_ge hh).le,hs.2⟩
        exact ⟨i.succ,by simpa only [Fin.succ_castSucc] using hi⟩

theorem fin_interval_le {M : ℕ} (f : Fin (M+1) → ℝ) (i j : Fin (M+1))
    (hij : i ≤ j)
    (hstep : ∀ k : Fin M, i.val ≤ k.val → k.val < j.val → f k.castSucc ≤ f k.succ) :
    f i ≤ f j := by
  have hp : ∀ k, i.val ≤ k → k ≤ j.val → ∀ hk : k < M+1, f i ≤ f ⟨k,hk⟩ := by
    intro k hik
    induction k,hik using Nat.le_induction with
    | base => intro _ _; exact le_rfl
    | succ k hik ih =>
      intro hkj hk
      have hkm : k < M := by omega
      have hh := hstep ⟨k,hkm⟩ hik (show k < j.val by omega)
      exact (ih (by omega) (by omega)).trans hh
  exact hp j.val hij le_rfl j.isLt

theorem fine_partition_submotion {M : ℕ} (τ : Fin (M+1) → ℝ)
    (hτ : StrictMono τ) (hM : 0 < M) (γ : ℝ → Fin 2 → ℝ)
    {A B κ δ a b : ℝ} (hκ : 0 ≤ κ)
    (hmesh : ∀ i : Fin M, ∀ s ∈ Icc (τ i.castSucc) (τ i.succ),
      ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      dist (γ s) (γ t) ≤ δ)
    (hgood : ∀ i : Fin M, τ i.castSucc ≤ B → A ≤ τ i.succ →
      0 ≤ γ (τ i.succ) 0-γ (τ i.castSucc) 0 ∧
      |γ (τ i.succ) 1-γ (τ i.castSucc) 1| ≤ κ*(γ (τ i.succ) 0-γ (τ i.castSucc) 0))
    (hcover : τ 0 ≤ A ∧ B ≤ τ (Fin.last M))
    (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    -2*δ ≤ γ b 0-γ a 0 ∧
      |γ b 1-γ a 1| ≤ κ*(γ b 0-γ a 0)+2*(1+κ)*δ := by
  obtain ⟨i,hia,hai⟩ := exists_fine_interval τ hτ hM
    ⟨hcover.1.trans ha,hab.trans (hb.trans hcover.2)⟩
  obtain ⟨j,hjb,hbj⟩ := exists_fine_interval τ hτ hM
    ⟨hcover.1.trans (ha.trans hab),hb.trans hcover.2⟩
  have hδ : 0 ≤ δ := (dist_nonneg.trans (hmesh i (τ i.castSucc) ⟨le_rfl,(hτ i.castSucc_lt_succ).le⟩
    (τ i.castSucc) ⟨le_rfl,(hτ i.castSucc_lt_succ).le⟩))
  by_cases heq : a = b
  · subst b
    simp only [sub_self,abs_zero,mul_zero,zero_add]
    exact ⟨by linarith only [hδ],mul_nonneg (by positivity) hδ⟩
  have hij : i.castSucc ≤ j.castSucc := by
    by_contra hh
    have hji : j.succ ≤ i.castSucc := by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc] at *; omega
    have ht := hτ.monotone hji
    have hab' : a < b := lt_of_le_of_ne hab heq
    linarith only [ht,hia,hbj,hab']
  have hcone (k : Fin M) (hik : i.castSucc.val ≤ k.val) (hkj : k.val < j.castSucc.val) :=
    hgood k ((hτ.monotone (show k.castSucc ≤ j.castSucc by simpa using hkj.le)).trans hjb |>.trans hb)
      (ha.trans (hai.trans (hτ.monotone (show i.succ ≤ k.succ by simpa using hik))))
  have hpx : 0 ≤ γ (τ j.castSucc) 0-γ (τ i.castSucc) 0 := by
    have hh := fin_interval_le (fun k => γ (τ k) 0) i.castSucc j.castSucc hij
      (fun k hik hkj => by linarith only [(hcone k hik hkj).1])
    linarith only [hh]
  have hpy : |γ (τ j.castSucc) 1-γ (τ i.castSucc) 1| ≤
      κ*(γ (τ j.castSucc) 0-γ (τ i.castSucc) 0) := by
    have hlo := fin_interval_le (fun k => κ*γ (τ k) 0+γ (τ k) 1) i.castSucc j.castSucc hij
      (fun k hik hkj => by have hh := (abs_le.mp (hcone k hik hkj).2).1; linarith only [hh])
    have hhi := fin_interval_le (fun k => κ*γ (τ k) 0-γ (τ k) 1) i.castSucc j.castSucc hij
      (fun k hik hkj => by have hh := (abs_le.mp (hcone k hik hkj).2).2; linarith only [hh])
    exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩
  have herror (l : Fin 2) :
      |(γ b l-γ a l)-(γ (τ j.castSucc) l-γ (τ i.castSucc) l)| ≤ 2*δ := by
    have he (i : Fin M) s (hs : s ∈ Icc (τ i.castSucc) (τ i.succ)) :
        |γ s l-γ (τ i.castSucc) l| ≤ δ := by
      calc
        _ ≤ dist (γ s) (γ (τ i.castSucc)) := by
          simpa only [Real.dist_eq] using dist_le_pi_dist (γ s) (γ (τ i.castSucc)) l
        _ ≤ δ := hmesh i s hs (τ i.castSucc) ⟨le_rfl,(hτ i.castSucc_lt_succ).le⟩
    have hx := abs_sub (γ b l-γ (τ j.castSucc) l) (γ a l-γ (τ i.castSucc) l)
    have hy := add_le_add (he j b ⟨hjb,hbj⟩) (he i a ⟨hia,hai⟩)
    calc
      _ = |(γ b l-γ (τ j.castSucc) l)-(γ a l-γ (τ i.castSucc) l)| := by congr 1; ring
      _ ≤ _ := hx
      _ ≤ 2*δ := by linarith only [hy]
  exact horizontal_submotion hκ hpx hpy (herror 0) (herror 1)

theorem fin_two_norm (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).2
    refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 1)

/-- **Polygon calculation on a fine partition**. If every fine
interval meeting the occurrence window `[A, B]` is good (nonnegative first coordinate,
second coordinate within `κ` times the first), then every submotion `a ≤ b` inside the
window has backward first-coordinate motion at most `2·(2 radius)` and transverse motion
at most `κ` times the forward motion plus `2(1+κ)·(2 radius)`. -/
theorem FinePartition.submotion {γ : ℝ → Fin 2 → ℝ} {radius a₀ b₀ : ℝ} {M : ℕ}
    (p : FinePartition γ radius a₀ b₀ M) (hM : 0 < M) {A B κ a b : ℝ} (hκ : 0 ≤ κ)
    (hgood : ∀ i : Fin M, p.time i.castSucc ≤ B → A ≤ p.time i.succ →
      0 ≤ γ (p.time i.succ) 0 - γ (p.time i.castSucc) 0 ∧
      |γ (p.time i.succ) 1 - γ (p.time i.castSucc) 1| ≤
        κ * (γ (p.time i.succ) 0 - γ (p.time i.castSucc) 0))
    (hA : a₀ ≤ A) (hB : B ≤ b₀) (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    -2 * (2 * radius) ≤ γ b 0 - γ a 0 ∧
      |γ b 1 - γ a 1| ≤ κ * (γ b 0 - γ a 0) + 2 * (1 + κ) * (2 * radius) :=
  fine_partition_submotion p.time p.increasing hM γ hκ
    (fun i _ hs _ ht => p.trace_diameter i hs ht) hgood
    ⟨by rw [p.first]; exact hA, by rw [p.last]; exact hB⟩ ha hab hb

end AhlbergHoffman.Strict.R415.Geometry
