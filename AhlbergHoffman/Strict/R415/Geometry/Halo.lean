/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Plane
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Density halos of bad index intervals

Greedy disjoint witnesses and their triple intervals prove the
cardinal estimate before any gauge is chosen. Everything is finite combinatorics on
index sets and real sequences; no measure appears.
-/

@[expose] public noncomputable section

open Finset

namespace AhlbergHoffman.Strict.R415.Geometry

/-- Finite greedy selection in decreasing size, retaining the domination
witness for every discarded interval. -/
theorem disjoint_witness_selection {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (I : ι → Finset α) :
    ∃ T ⊆ S, (T : Set ι).Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i ∈ S, ∃ j ∈ T, ((I i ∩ I j).Nonempty ∨ I i = ∅) ∧
        (I i).card ≤ (I j).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha,hmax⟩ := S.exists_max_image (fun i => (I i).card) hS
      let U := S.filter (fun i => Disjoint (I i) (I a) ∧ i ≠ a)
      have hUS : U ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _,by
        intro he
        have h := he ▸ ha
        exact (mem_filter.1 h).2.2 rfl⟩
      obtain ⟨T,hTU,hdis,hcover⟩ := ih U hUS
      refine ⟨insert a T,insert_subset ha (hTU.trans (filter_subset _ _)),?_,?_⟩
      · intro i hi j hj hij
        rcases mem_insert.1 hi with rfl | hi
        · have hjT : j ∈ T := (mem_insert.1 hj).resolve_left (Ne.symm hij)
          exact ((mem_filter.1 (hTU hjT)).2.1).symm
        · have hiT : i ∈ T := hi
          rcases mem_insert.1 hj with hja | hj
          · subst j
            exact (mem_filter.1 (hTU hiT)).2.1
          · exact hdis hiT hj hij
      · intro i hi
        by_cases hiU : i ∈ U
        · obtain ⟨j,hj,hmeet,hsize⟩ := hcover i hiU
          exact ⟨j,mem_insert_of_mem hj,hmeet,hsize⟩
        · refine ⟨a,mem_insert_self _ _,?_,hmax i hi⟩
          by_cases he : I i = ∅
          · exact Or.inr he
          · left
            have hn : ¬ Disjoint (I i) (I a) := by
              intro hd
              have hia : i ≠ a := by
                intro hia
                subst i
                exact he (disjoint_self.1 hd)
              exact hiU (mem_filter.2 ⟨hi,hd,hia⟩)
            exact not_disjoint_iff_nonempty_inter.1 hn
    · refine ⟨∅,empty_subset _,by intro i hi; exact (Finset.notMem_empty i hi).elim,?_⟩
      intro i hi
      exact (hS ⟨i,hi⟩).elim

/-- Triple enlargement of an integer half-open interval. Nat subtraction
truncates at zero and therefore only decreases its cardinality. -/
def tripleInterval (p : ℕ × ℕ) : Finset ℕ := Ico (p.1-(p.2-p.1)) (p.2+(p.2-p.1))

theorem tripleInterval_card (p : ℕ × ℕ) : (tripleInterval p).card ≤ 3*(Ico p.1 p.2).card := by
  simp only [tripleInterval,Nat.card_Ico]
  omega

theorem interval_subset_triple {p q : ℕ × ℕ}
    (hmeet : (Ico p.1 p.2 ∩ Ico q.1 q.2).Nonempty)
    (hsize : (Ico p.1 p.2).card ≤ (Ico q.1 q.2).card) :
    Ico p.1 p.2 ⊆ tripleInterval q := by
  obtain ⟨x,hx⟩ := hmeet
  have hx₁ := mem_Ico.1 (mem_inter.1 hx).1
  have hx₂ := mem_Ico.1 (mem_inter.1 hx).2
  simp only [Nat.card_Ico] at hsize
  intro y hy
  have hy' := mem_Ico.1 hy
  rw [tripleInterval,mem_Ico]
  change q.1-(q.2-q.1) ≤ y ∧ y < q.2+(q.2-q.1)
  omega

/-- All witness intervals in the original index range. -/
def haloWitnesses (m : ℕ) (B : Finset ℕ) (θ : ℝ) : Finset (ℕ × ℕ) :=
  ((range (m+1)) ×ˢ (range (m+1))).filter (fun p =>
    p.1 < p.2 ∧ θ*((Ico p.1 p.2).card : ℝ) < (Ico p.1 p.2 ∩ B).card)

def densityHalo (m : ℕ) (B : Finset ℕ) (θ : ℝ) : Finset ℕ :=
  (haloWitnesses m B θ).biUnion (fun p => Ico p.1 p.2)

theorem densityHalo_subset (m : ℕ) (B : Finset ℕ) (θ : ℝ) :
    densityHalo m B θ ⊆ range m := by
  intro i hi
  obtain ⟨p,hp,hip⟩ := mem_biUnion.1 hi
  have hb := mem_range.1 (mem_product.1 (mem_filter.1 hp).1).2
  have hi' := (mem_Ico.1 hip).2
  exact mem_range.2 (by omega)

theorem bad_subset_densityHalo (m : ℕ) (B : Finset ℕ) (hB : B ⊆ range m)
    {θ : ℝ} (hθ : θ < 1) : B ⊆ densityHalo m B θ := by
  intro i hi
  have him := mem_range.1 (hB hi)
  apply mem_biUnion.2
  refine ⟨(i,i+1),mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega),mem_range.2 (by omega)⟩,?_,?_⟩,?_⟩
  · omega
  · simpa only [Nat.Ico_succ_singleton,card_singleton,Nat.cast_one,mul_one,
      singleton_inter_of_mem hi] using hθ
  · exact mem_Ico.2 ⟨le_rfl,Nat.lt_succ_self i⟩

/-- Every interval containing a retained index has bad density at most θ. -/
theorem retained_interval_density (m : ℕ) (B : Finset ℕ) (θ : ℝ)
    {i a b : ℕ} (hi : i ∉ densityHalo m B θ) (hb : b ≤ m) (hia : a ≤ i) (hib : i < b) :
    ((Ico a b ∩ B).card : ℝ) ≤ θ*(Ico a b).card := by
  by_contra! hbad
  apply hi
  apply mem_biUnion.2
  refine ⟨(a,b),mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega),mem_range.2 (by omega)⟩,?_,hbad⟩,
    mem_Ico.2 ⟨hia,hib⟩⟩
  omega

/-- The exact one-dimensional weak maximal bound. The halo depends only
on the bad set and θ, before every effective-gauge assignment. -/
theorem densityHalo_card_bound (m : ℕ) (B : Finset ℕ) {θ : ℝ} (hθ : 0 < θ) :
    θ*(densityHalo m B θ).card ≤ 3*(B.card : ℝ) := by
  classical
  let S := haloWitnesses m B θ
  let I (p : ℕ × ℕ) := Ico p.1 p.2
  obtain ⟨T,hTS,hdis,hcover⟩ := disjoint_witness_selection S I
  have hsubset : densityHalo m B θ ⊆ T.biUnion tripleInterval := by
    intro i hi
    obtain ⟨p,hp,hip⟩ := mem_biUnion.1 hi
    obtain ⟨q,hq,hmeet,hsize⟩ := hcover p hp
    rcases hmeet with hmeet | he
    · exact mem_biUnion.2 ⟨q,hq,interval_subset_triple hmeet hsize hip⟩
    · exact (notMem_empty i (he ▸ hip)).elim
  have hcard : (densityHalo m B θ).card ≤ ∑ p ∈ T, 3*(I p).card :=
    (card_le_card hsubset).trans (card_biUnion_le.trans (sum_le_sum (fun p _ => tripleInterval_card p)))
  have hdensity (p : ℕ × ℕ) (hp : p ∈ T) : θ*((I p).card : ℝ) ≤ (I p ∩ B).card :=
    (mem_filter.1 (hTS hp)).2.2.le
  have hbadDis : (T : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => I p ∩ B) := by
    intro p hp q hq hpq
    exact (hdis hp hq hpq).mono inter_subset_left inter_subset_left
  have hsumBad : (∑ p ∈ T, (I p ∩ B).card) ≤ B.card := by
    rw [← card_biUnion hbadDis]
    apply card_le_card
    intro i hi
    obtain ⟨p,hp,hip⟩ := mem_biUnion.1 hi
    exact (mem_inter.1 hip).2
  have hsum : θ*(∑ p ∈ T, ((I p).card : ℝ)) ≤ (B.card : ℝ) := by
    rw [mul_sum]
    exact (sum_le_sum hdensity).trans (by exact_mod_cast hsumBad)
  have hcard' : ((densityHalo m B θ).card : ℝ) ≤ 3*(∑ p ∈ T, ((I p).card : ℝ)) := by
    have h := Nat.cast_le (α := ℝ).2 hcard
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,mul_sum] using h
  have hmul := mul_le_mul_of_nonneg_left hcard' hθ.le
  nlinarith only [hmul,hsum]

/-- Interval sums are positive whenever their bad density is small.
This applies separately to each cone coordinate and to the fixed h-form. -/
theorem increment_sum_lower_bound (I B : Finset ℕ) (v : ℕ → ℝ)
    {κ C K θ : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgood : ∀ i ∈ I, i ∉ B → κ*K ≤ v i)
    (hbad : ∀ i ∈ I, -C*K ≤ v i)
    (hdensity : ((I ∩ B).card : ℝ) ≤ θ*I.card)
    (hθ : (C+κ)*θ ≤ κ/2) :
    κ*K*(I.card : ℝ)/2 ≤ ∑ i ∈ I, v i := by
  classical
  have hpoint (i : ℕ) (hi : i ∈ I) :
      κ*K-(if i ∈ B then (C+κ)*K else 0) ≤ v i := by
    by_cases hb : i ∈ B
    · rw [ite_eq_left hb]
      have h := hbad i hi
      linarith only [h]
    · rw [ite_eq_right hb,sub_zero]
      exact hgood i hi hb
  have hs := sum_le_sum hpoint
  have heq : (∑ i ∈ I, (κ*K-(if i ∈ B then (C+κ)*K else 0))) =
      κ*K*I.card-(C+κ)*K*(I ∩ B).card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hb : (∑ i ∈ I, if i ∈ B then (C+κ)*K else 0) =
        ((I ∩ B).card : ℝ)*((C+κ)*K) := by
      rw [← sum_filter]
      have he : I.filter (fun i => i ∈ B) = I ∩ B := by ext i; simp only [mem_filter,mem_inter]
      rw [he,sum_const,nsmul_eq_mul]
    rw [hb]
    ring
  rw [heq] at hs
  have hcoef : 0 ≤ (C+κ)*K := mul_nonneg (add_nonneg hC hκ) hK
  have hd := mul_le_mul_of_nonneg_left hdensity hcoef
  have ht := mul_le_mul_of_nonneg_right hθ (mul_nonneg hK (Nat.cast_nonneg I.card))
  nlinarith only [hs,hd,ht]

/-- Every original bad piece pays its penalty in the removed sum. Gauge
bounds are pointwise and simultaneous over every permitted assignment. -/
theorem removed_gauge_cost_bound (R B : Finset ℕ) (hBR : B ⊆ R)
    (Q g : ℕ → ℝ) {n c ε lam ref : ℝ} (hn : 0 ≤ n)
    (hε : 0 ≤ ε)
    (hraw : ∀ i ∈ R, -ε*n ≤ Q i) (hbad : ∀ i ∈ B, c*n ≤ Q i)
    (hg : ∀ i ∈ R, |g i-ref| ≤ lam*n ∧ |g (i+1)-ref| ≤ lam*n) :
    n*(c*B.card-(ε+2*lam)*R.card) ≤ ∑ i ∈ R, (Q i-g (i+1)+g i) := by
  have hpoint (i : ℕ) (hi : i ∈ R) :
      n*((if i ∈ B then c else 0)-(ε+2*lam)) ≤ Q i-g (i+1)+g i := by
    have hgi := (abs_le.1 (hg i hi).1).1
    have hgj := (abs_le.1 (hg i hi).2).2
    by_cases hb : i ∈ B
    · rw [ite_eq_left hb]
      have h := hbad i hb
      have hp := mul_nonneg hε hn
      nlinarith only [h,hgi,hgj,hp]
    · rw [ite_eq_right hb]
      have h := hraw i hi
      nlinarith only [h,hgi,hgj]
  have hs := sum_le_sum hpoint
  have heq : (∑ i ∈ R, n*((if i ∈ B then c else 0)-(ε+2*lam))) =
      n*(c*B.card-(ε+2*lam)*R.card) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter]
    have he : R.filter (fun i => i ∈ B) = B := by ext i; simp only [mem_filter]; exact ⟨And.right,fun hi => ⟨hBR hi,hi⟩⟩
    rw [he,sum_const,nsmul_eq_mul]
    ring
  rwa [heq] at hs

/-- Applying the halo cardinal estimate makes the removed corrected cost
nonnegative uniformly over every effective-gauge assignment. -/
theorem densityHalo_removed_cost_nonneg (m : ℕ) (B : Finset ℕ) (hB : B ⊆ range m)
    {θ n c ε lam ref : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hn : 0 ≤ n)
    (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hsmall : 3*(ε+2*lam) ≤ c*θ)
    (Q g : ℕ → ℝ)
    (hraw : ∀ i ∈ range m, -ε*n ≤ Q i) (hbad : ∀ i ∈ B, c*n ≤ Q i)
    (hg : ∀ i ∈ range m, |g i-ref| ≤ lam*n ∧ |g (i+1)-ref| ≤ lam*n) :
    0 ≤ ∑ i ∈ densityHalo m B θ, (Q i-g (i+1)+g i) := by
  have hR := densityHalo_subset m B θ
  have hb := bad_subset_densityHalo m B hB hθ1
  have hcost := removed_gauge_cost_bound (densityHalo m B θ) B hb Q g hn hε
    (fun i hi => hraw i (hR hi)) hbad (fun i hi => hg i (hR hi))
  have hcard := densityHalo_card_bound m B hθ
  have he : 0 ≤ ε+2*lam := by linarith only [hε,hlam]
  have h₁ := mul_le_mul_of_nonneg_left hcard he
  have h₂ := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
  have hbracket : 0 ≤ c*B.card-(ε+2*lam)*(densityHalo m B θ).card := by
    apply nonneg_of_mul_nonneg_right (a := θ) ?_ hθ
    nlinarith only [h₁,h₂]
  exact (mul_nonneg hn hbracket).trans hcost

/-- The elementary bad-count bound used before the halo: every bad piece
pays c*n, every other piece pays at least -e. -/
theorem bad_piece_count_bound (I B : Finset ℕ) (hB : B ⊆ I) (Q : ℕ → ℝ)
    {c n e total : ℝ} (he : 0 ≤ e)
    (hbad : ∀ i ∈ B, c*n ≤ Q i) (hraw : ∀ i ∈ I, -e ≤ Q i)
    (htotal : (∑ i ∈ I, Q i) ≤ total) :
    c*n*(B.card : ℝ) ≤ total+e*I.card := by
  have hp (i : ℕ) (hi : i ∈ I) : (if i ∈ B then c*n else 0)-e ≤ Q i := by
    by_cases hb : i ∈ B
    · rw [ite_eq_left hb]
      have h := hbad i hb
      linarith only [h,he]
    · rw [ite_eq_right hb,zero_sub]
      exact hraw i hi
  have hs := (sum_le_sum hp).trans htotal
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter] at hs
  have heq : I.filter (fun i => i ∈ B) = B := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun hi => ⟨hB hi,hi⟩⟩
  rw [heq,sum_const,nsmul_eq_mul] at hs
  nlinarith only [hs]

end AhlbergHoffman.Strict.R415.Geometry
