/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.ForkCountAux6

/-!
# Fork counting: the counting step for the absence of forks

On the event `Ω_opp ∩ U_n^edge ∩ ⋂ R̃_e(H)`, the number of upper fork
sites in `[-n, n]²` times `n/4` is at most the sum of the edge–label multiplicities over the edges of
`[-2n, 2n]²`. Here the deterministic hypotheses are explicit (unique finite geodesics, coalescence of lower
rays of exceptional labels, labels of bigeodesics, and the usable event).
-/

@[expose] public section

open Filter AhlbergHoffman AhlbergHoffman.R418 AhlbergHoffman.Bigeo
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

open ForkCount in
open Classical in
theorem fork_count_le {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (ω : Config)
    (b₀ : ℝ≥0) (n : ℕ) (hn : 2 ≤ n)
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    (hcoal : ∀ ρ ∈ exceptional J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
      BusemannLinearTo ω g (-ρ) → BusemannLinearTo ω h (-ρ) → R418.Coalesce g h)
    (hlab : ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω (upperArm g) ρ ∧ BusemannLinearTo ω (lowerArm g) (-ρ))
    (husable : ω ∈ usableBox b₀ n) :
    ((n : ℝ≥0∞) / 4) * ({x : ℤ × ℤ | |x.1| ≤ n ∧ |x.2| ≤ n ∧ IsUpperFork J ω x}.encard : ℝ≥0∞) ≤
      ∑' e : Edge, if (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * n ∧ |w.2| ≤ 2 * n) ∧ b₀ ≤ ω e
        then ((edgeLabels J ω e).encard : ℝ≥0∞) else 0 := by
  set Fk : Set (ℤ × ℤ) := {x : ℤ × ℤ | |x.1| ≤ n ∧ |x.2| ≤ n ∧ IsUpperFork J ω x} with hFk
  have hfin : Fk.Finite := by
    refine (Set.finite_Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ))).subset ?_
    rintro x ⟨h1, h2, -⟩
    rw [abs_le] at h1 h2
    simp only [Set.mem_Icc, Prod.le_def]
    omega
  set F := hfin.toFinset with hF
  have hFmem : ∀ x, x ∈ F ↔ x ∈ Fk := fun x => hfin.mem_toFinset
  have hencard : Fk.encard = (F.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hF, Set.Finite.coe_toFinset]
  -- witnesses
  have hW : ∀ x ∈ F, ∃ ρ ∈ J.arc, |x.1| ≤ n ∧ |x.2| ≤ n ∧ ∃ p q : ℤ → ℤ × ℤ,
      Function.Injective p ∧ IsBigeodesic ω p ∧ Function.Injective q ∧ IsBigeodesic ω q ∧
      BusemannLinearTo ω (upperArm p) ρ ∧ BusemannLinearTo ω (upperArm q) ρ ∧
      (∀ k : ℤ, k ≤ 0 → p k = q k) ∧ p 0 = x ∧ p 1 ≠ q 1 := by
    intro x hx
    obtain ⟨h1, h2, p, q, hp, hpb, hq, hqb, ⟨ρ, hρ, hpl, hql⟩, hag, hp0, hne⟩ := (hFmem x).1 hx
    exact ⟨ρ, hρ, h1, h2, p, q, hp, hpb, hq, hqb, hpl, hql, hag, hp0, hne⟩
  choose! lab hlabJ hbx1 hbx2 hwit using hW
  set R : Finset (Plane →L[ℝ] ℝ) := F.image lab with hR
  have hgrp : ∀ ρ ∈ R, ∃ E : Finset Edge, n * (F.filter fun x => lab x = ρ).card ≤ 4 * E.card ∧
      ∀ e ∈ E, b₀ ≤ ω e ∧
      (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧
      ρ ∈ edgeLabels J ω e := by
    intro ρ hρ
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hρ
    refine group_credit J hn huniq hcoal hlab husable (hlabJ x1 hx1) (F.filter fun x => lab x = lab x1) ?_
    intro x hx
    obtain ⟨hxF, hxl⟩ := Finset.mem_filter.1 hx
    obtain ⟨p, q, hp, hpb, hq, hqb, hpl, hql, hag, hp0, hne⟩ := hwit x hxF
    rw [hxl] at hpl hql
    exact ⟨hbx1 x hxF, hbx2 x hxF, p, q, hp, hpb, hq, hqb, hpl, hql, hag, hp0, hne⟩
  choose! E hE1 hE2 using hgrp
  set E0 : Finset Edge := R.biUnion E with hE0
  have hcardF : F.card = ∑ ρ ∈ R, (F.filter fun x => lab x = ρ).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx => Finset.mem_image_of_mem lab hx
  have h4 : n * F.card ≤ 4 * ∑ ρ ∈ R, (E ρ).card := by
    rw [hcardF, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun ρ hρ => hE1 ρ hρ
  -- double counting
  have hsub : ∀ ρ ∈ R, E ρ ⊆ E0 := fun ρ hρ => Finset.subset_biUnion_of_mem E hρ
  have hdc : ∑ ρ ∈ R, (E ρ).card = ∑ e ∈ E0, (R.filter fun ρ => e ∈ E ρ).card := by
    have : ∀ ρ ∈ R, (E ρ).card = ∑ e ∈ E0, if e ∈ E ρ then 1 else 0 := by
      intro ρ hρ
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hsub ρ hρ)]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_filter]
  have hcond : ∀ e ∈ E0, ((∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧
      b₀ ≤ ω e) ∧ ((R.filter fun ρ => e ∈ E ρ).card : ℝ≥0∞) ≤ ((edgeLabels J ω e).encard : ℝ≥0∞) := by
    intro e he
    obtain ⟨ρ0, hρ0, he0⟩ := Finset.mem_biUnion.1 he
    obtain ⟨h1, h2, -⟩ := hE2 ρ0 hρ0 e he0
    refine ⟨⟨h2, h1⟩, ?_⟩
    have hs : ((R.filter fun ρ => e ∈ E ρ : Finset _) : Set (Plane →L[ℝ] ℝ)) ⊆ edgeLabels J ω e := by
      intro ρ hρ
      obtain ⟨hρR, heρ⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hρ)
      exact (hE2 ρ hρR e heρ).2.2
    have := Set.encard_le_encard hs
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    calc ((R.filter fun ρ => e ∈ E ρ).card : ℝ≥0∞)
        = (((R.filter fun ρ => e ∈ E ρ).card : ℕ∞) : ℝ≥0∞) := by simp
      _ ≤ _ := ENat.toENNReal_le.2 this
  have hsum : ((∑ ρ ∈ R, (E ρ).card : ℕ) : ℝ≥0∞) ≤ ∑' e : Edge,
      if (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧ b₀ ≤ ω e
        then ((edgeLabels J ω e).encard : ℝ≥0∞) else 0 := by
    rw [hdc]
    push_cast
    refine le_trans (Finset.sum_le_sum (g := fun e : Edge =>
      if (∀ w ∈ (e : Sym2 (ℤ × ℤ)), |w.1| ≤ 2 * (n : ℤ) ∧ |w.2| ≤ 2 * (n : ℤ)) ∧ b₀ ≤ ω e
        then ((edgeLabels J ω e).encard : ℝ≥0∞) else 0) fun e he => ?_) (ENNReal.sum_le_tsum E0)
    obtain ⟨hc, hle⟩ := hcond e he
    rw [ite_eq_left hc]; exact hle
  rw [hencard]
  have h4' : (n : ℝ≥0∞) * (F.card : ℝ≥0∞) ≤ 4 * ((∑ ρ ∈ R, (E ρ).card : ℕ) : ℝ≥0∞) := by
    exact_mod_cast h4
  calc (n : ℝ≥0∞) / 4 * ((F.card : ℕ∞) : ℝ≥0∞) = 4⁻¹ * ((n : ℝ≥0∞) * (F.card : ℝ≥0∞)) := by
        rw [ENNReal.div_eq_inv_mul, mul_assoc]; simp
    _ ≤ 4⁻¹ * (4 * ((∑ ρ ∈ R, (E ρ).card : ℕ) : ℝ≥0∞)) := by gcongr
    _ = ((∑ ρ ∈ R, (E ρ).card : ℕ) : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ _ := hsum

end AhlbergHoffman.Bigeo.Part2
