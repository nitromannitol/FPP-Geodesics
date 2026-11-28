/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.EdgeMultBoundAux

/-!
# Helpers for the expected edge–label multiplicity: the bin count dominates the edge-label multiplicity
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The occupied-bin count `K_j(e, H)`. -/
noncomputable def binCount (S : CanonicalData μ D₀) (J : Chart μ D₀) (b₀ : ℝ≥0) (H : ℝ) (e : Edge)
    (j : ℕ) (ω : Config) : ℝ≥0∞ :=
  ∑ p ∈ binsAt (S.DJ J) j, (binEvent S J b₀ H e p.1 p.2).indicator 1 ω

theorem exists_bin_of_mem {J : Chart μ D₀} (hinj : Set.InjOn J.r J.arc) (DJ : ChartPartition J) (j : ℕ)
    {ρ : Plane →L[ℝ] ℝ} (hρ : ρ ∈ J.arc) (hρ' : ρ ∉ (↑(DJ.D j) : Set (Plane →L[ℝ] ℝ))) :
    ∃ α β, DJ.IsBin j α β ∧ J.r α < J.r ρ ∧ J.r ρ < J.r β := by
  classical
  have hl : J.r J.ρl < J.r ρ := by
    have h1 : J.r J.ρl ≤ J.r ρ := hρ.2.1
    refine lt_of_le_of_ne h1 fun h => ?_
    have := hinj J.ρl_mem_arc hρ h
    exact hρ' (this ▸ DJ.ends.1 |> fun h0 => DJ.mono (Nat.zero_le j) h0)
  have hr : J.r ρ < J.r J.ρr := by
    have h1 : J.r ρ ≤ J.r J.ρr := hρ.2.2
    refine lt_of_le_of_ne h1 fun h => ?_
    have := hinj hρ J.ρr_mem_arc h
    exact hρ' (this ▸ DJ.mono (Nat.zero_le j) DJ.ends.2)
  have hne1 : ((DJ.D j).filter fun a => J.r a < J.r ρ).Nonempty :=
    ⟨J.ρl, Finset.mem_filter.2 ⟨DJ.mono (Nat.zero_le j) DJ.ends.1, hl⟩⟩
  have hne2 : ((DJ.D j).filter fun a => J.r ρ < J.r a).Nonempty :=
    ⟨J.ρr, Finset.mem_filter.2 ⟨DJ.mono (Nat.zero_le j) DJ.ends.2, hr⟩⟩
  obtain ⟨α, hα, hαmax⟩ := Finset.exists_max_image _ J.r hne1
  obtain ⟨β, hβ, hβmin⟩ := Finset.exists_min_image _ J.r hne2
  rw [Finset.mem_filter] at hα hβ
  refine ⟨α, β, ⟨hα.1, hβ.1, hα.2.trans hβ.2, fun γ hγ ⟨h1, h2⟩ => ?_⟩, hα.2, hβ.2⟩
  rcases lt_trichotomy (J.r γ) (J.r ρ) with h | h | h
  · exact absurd (hαmax γ (Finset.mem_filter.2 ⟨hγ, h⟩)) (not_le.2 h1)
  · have := hinj (DJ.sub j hγ) hρ h
    exact hρ' (this ▸ hγ)
  · exact absurd (hβmin γ (Finset.mem_filter.2 ⟨hγ, h⟩)) (not_le.2 h2)

theorem eventually_le_binCount
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    {P : Measure Config} {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S) {J : Chart μ D₀}
    (hJ : J ∈ S.C) (hinj : Set.InjOn J.r J.arc) (b₀ : ℝ≥0) (H : ℝ) (e : Edge) {ω : Config}
    (hC : ω ∈ S.Ω₀ ∧ (∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ∧ b₀ ≤ ω e) (N : ℕ)
    (hN : (N : ℕ∞) ≤ (edgeLabels J ω e).encard) :
    ∀ᶠ j in atTop, (N : ℝ≥0∞) ≤ binCount S J b₀ H e j ω := by
  classical
  obtain ⟨f, hf, hmem⟩ := (le_encard_iff_fin _ N).1 hN
  choose harc g hgi hgb hgt hgl using hmem
  have hnot : ∀ i, f i ∉ (S.DJ J).all := fun i hi =>
    label_not_mem_all hS hJ hC.1 hi (hgi i) (hgb i) (hgl i)
  have hsep : ∀ i k : Fin N, ∃ j, i ≠ k → ∃ γ ∈ (S.DJ J).D j,
      (J.r (f i) < J.r γ ∧ J.r γ < J.r (f k)) ∨ (J.r (f k) < J.r γ ∧ J.r γ < J.r (f i)) := by
    intro i k
    by_cases hik : i = k
    · exact ⟨0, fun h => absurd hik h⟩
    · have hne : J.r (f i) ≠ J.r (f k) := fun h => hik (hf (hinj (harc i) (harc k) h))
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨γ, hγ, h1, h2⟩ := exists_mem_all_between_of h16 (S.DJ J) (harc i) (harc k) h
        obtain ⟨j, hj⟩ := mem_iUnion.1 hγ
        exact ⟨j, fun _ => ⟨γ, hj, Or.inl ⟨h1, h2⟩⟩⟩
      · obtain ⟨γ, hγ, h1, h2⟩ := exists_mem_all_between_of h16 (S.DJ J) (harc k) (harc i) h
        obtain ⟨j, hj⟩ := mem_iUnion.1 hγ
        exact ⟨j, fun _ => ⟨γ, hj, Or.inr ⟨h1, h2⟩⟩⟩
  choose jj hjj using hsep
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun p : Fin N × Fin N => jj p.1 p.2)] with j hj
  have hjj' : ∀ i k, jj i k ≤ j := fun i k =>
    (Finset.le_sup (f := fun p : Fin N × Fin N => jj p.1 p.2) (Finset.mem_univ (i, k))).trans hj
  have hbin : ∀ i, ∃ α β, (S.DJ J).IsBin j α β ∧ J.r α < J.r (f i) ∧ J.r (f i) < J.r β := fun i =>
    exists_bin_of_mem hinj (S.DJ J) j (harc i) fun h => hnot i (mem_iUnion.2 ⟨j, h⟩)
  choose α β hbn h1 h2 using hbin
  let F : Fin N → (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ) := fun i => (α i, β i)
  have hFinj : Function.Injective F := by
    intro i k hik
    by_contra hne
    obtain ⟨γ, hγ, hb⟩ := hjj i k hne
    have hγj : γ ∈ (S.DJ J).D j := (S.DJ J).mono (hjj' i k) hγ
    have ha : α i = α k := (Prod.ext_iff.1 hik).1
    have hb' : β i = β k := (Prod.ext_iff.1 hik).2
    rcases hb with ⟨u, v⟩ | ⟨u, v⟩
    · exact (hbn i).2.2.2 γ hγj ⟨by linarith [h1 i], by rw [hb']; linarith [h2 k]⟩
    · exact (hbn i).2.2.2 γ hγj ⟨by rw [ha]; linarith [h1 k], by linarith [h2 i]⟩
  have hmemB : ∀ i, ω ∈ binEvent S J b₀ H e (α i) (β i) := fun i =>
    ⟨hC, g i, hgi i, hgb i, hgt i, f i, ⟨harc i, h1 i, h2 i⟩, hgl i⟩
  have hsub : Finset.univ.image F ⊆ binsAt (S.DJ J) j := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact (mem_binsAt _ _ _).2 (hbn i)
  calc (N : ℝ≥0∞) = ∑ p ∈ Finset.univ.image F, (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_image_of_injective _ hFinj]; simp
    _ = ∑ p ∈ Finset.univ.image F, (binEvent S J b₀ H e p.1 p.2).indicator 1 ω := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
        simp [F, Set.indicator_of_mem (hmemB i)]
    _ ≤ binCount S J b₀ H e j ω := Finset.sum_le_sum_of_subset hsub

theorem edgeMult_le_liminf
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    {P : Measure Config} {S : CanonicalData μ D₀} (hS : IsCanonicalData P μ D₀ S) {J : Chart μ D₀}
    (hJ : J ∈ S.C) (hinj : Set.InjOn J.r J.arc) (b₀ : ℝ≥0) (H : ℝ) (e : Edge) (ω : Config) :
    (edgeMult S J b₀ H ω e : ℝ≥0∞) ≤ liminf (fun j => binCount S J b₀ H e j ω) atTop := by
  classical
  unfold edgeMult
  split_ifs with hC
  · have hN : ∀ N : ℕ, (N : ℕ∞) ≤ (edgeLabels J ω e).encard →
        (N : ℝ≥0∞) ≤ liminf (fun j => binCount S J b₀ H e j ω) atTop := fun N hN =>
      le_liminf_of_le (by isBoundedDefault) (eventually_le_binCount h16 hS hJ hinj b₀ H e hC N hN)
    generalize (edgeLabels J ω e).encard = x at hN ⊢
    induction x using ENat.recTopCoe with
    | coe N => simpa using hN N le_rfl
    | top =>
      simp only [ENat.toENNReal_top, top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      have := hN ⌈r⌉₊ (by simp)
      refine le_trans ?_ this
      have h2 : (r : ℝ≥0∞) ≤ ((⌈r⌉₊ : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.le_ceil r
      exact h2
  · simp

end AhlbergHoffman.Bigeo.Part2
