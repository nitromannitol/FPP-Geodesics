/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BasicAux
public import AhlbergHoffman.A2.PartA.References.ThreeRaysAux2Planar
public import AhlbergHoffman.A2.PartA.NonAlternationAuxPaths
public import AhlbergHoffman.R418.Shield.Core

/-! # Elementary geometry for the finite polygon barrier (endpoint slopes) -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_normal_add (n x y : Z2) :
    normalCoord n (x + y) = normalCoord n x + normalCoord n y := by
  simp only [normalCoord, Prod.fst_add, Prod.snd_add]
  ring

theorem barrier_transverse_add (n x y : Z2) :
    transverseCoord n (x + y) = transverseCoord n x + transverseCoord n y := by
  simp only [transverseCoord, Prod.fst_add, Prod.snd_add]
  ring

theorem barrier_normal_sub (n x y : Z2) :
    normalCoord n (x - y) = normalCoord n x - normalCoord n y := by
  simp only [normalCoord, Prod.fst_sub, Prod.snd_sub]
  ring

theorem barrier_transverse_sub (n x y : Z2) :
    transverseCoord n (x - y) = transverseCoord n x - transverseCoord n y := by
  simp only [transverseCoord, Prod.fst_sub, Prod.snd_sub]
  ring

theorem barrier_normal_nsmul (n x : Z2) (k : ℕ) :
    normalCoord n (k • x) = k * normalCoord n x := by
  change n.1 * ((k : ℤ) * x.1) + n.2 * ((k : ℤ) * x.2) = _
  ring

theorem barrier_transverse_nsmul (n x : Z2) (k : ℕ) :
    transverseCoord n (k • x) = k * transverseCoord n x := by
  change -n.2 * ((k : ℤ) * x.1) + n.1 * ((k : ℤ) * x.2) = _
  ring

theorem barrier_normal_step_bound {n x y : Z2} (hn : n ∈ eightNormals)
    (hadj : Planar.squareLattice.Adj x y) :
    |normalCoord n y - normalCoord n x| ≤ 1 := by
  have h := Planar.squareLattice_adj_iff.1 hadj
  simp only [eightNormals, mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [normalCoord]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

theorem barrier_thickness_bounds (n : Z2) : 0 ≤ cutThickness n ∧ cutThickness n ≤ 1 := by
  unfold cutThickness
  split_ifs <;> omega

/-- An integer normal among the eight normals has a unit lattice step of normal increment one. -/
theorem barrier_exists_unit_step {n : Z2} (hn : n ∈ eightNormals) :
    ∃ e : Z2, Planar.squareLattice.Adj 0 e ∧
      normalCoord n e = 1 ∧ |transverseCoord n e| ≤ 1 := by
  simp only [eightNormals, mem_insert_iff, mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(0, 1), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(-1, 0), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(0, -1), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(1, 0), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(1, 0), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(-1, 0), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩
  · exact ⟨(-1, 0), by norm_num [Planar.squareLattice_adj_iff], by norm_num [normalCoord], by norm_num [transverseCoord]⟩

/-- A forward path meeting the middle ray starts between the two outer roots. -/
theorem barrier_root_between {n : Z2} (hn : n ∈ eightNormals)
    {A B C G : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hG : ∀ k, Planar.squareLattice.Adj (G k) (G (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hB0 : normalCoord n (B 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hG0 : normalCoord n (G 0) = cutThickness n)
    (hab : transverseCoord n (A 0) < transverseCoord n (B 0))
    (hbc : transverseCoord n (B 0) < transverseCoord n (C 0))
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hBs : ∀ k, cutThickness n ≤ normalCoord n (B k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (hGs : ∀ k, cutThickness n ≤ normalCoord n (G k))
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop)
    (hAB : ∀ i j, A i ≠ B j) (hCB : ∀ i j, C i ≠ B j)
    (hAG : ∀ i j, A i ≠ G j) (hCG : ∀ i j, C i ≠ G j)
    (hmeet : ∃ i j, G i = B j) :
    transverseCoord n (A 0) ≤ transverseCoord n (G 0) ∧
      transverseCoord n (G 0) ≤ transverseCoord n (C 0) := by
  obtain ⟨i, j, hij⟩ := hmeet
  constructor
  · by_contra h
    have hga : transverseCoord n (G 0) < transverseCoord n (A 0) := lt_of_not_ge h
    rcases exists_meet_of_cut_between hn hG hA hB hG0 hA0 hB0 hga hab
      hGs hAs hBs htA hij with ⟨k, l, hkl⟩ | ⟨k, l, hkl⟩
    · exact hAG k l hkl
    · exact hAB k l hkl
  · by_contra h
    have hcg : transverseCoord n (C 0) < transverseCoord n (G 0) := lt_of_not_ge h
    rcases exists_meet_of_cut_between hn hB hC hG hB0 hC0 hG0 hbc hcg
      hBs hCs hGs htC hij.symm with ⟨k, l, hkl⟩ | ⟨k, l, hkl⟩
    · exact hCB k l hkl
    · exact hCG k l hkl

theorem barrier_prepend_adj {u v : Z2} (p : Planar.squareLattice.Walk u v)
    {g : ℕ → Z2} (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hg0 : g 0 = v) :
    ∀ k, Planar.squareLattice.Adj (prependRay p g k) (prependRay p g (k + 1)) := by
  have htail : ∀ k, p.length ≤ k → prependRay p g k = g (k - p.length) := by
    intro k hk
    have h := prependRay_tail p hg0 (k - p.length)
    rwa [Nat.add_sub_of_le hk] at h
  intro k
  by_cases hk : k < p.length
  · rw [prependRay_prefix p g hk.le, prependRay_prefix p g (by omega)]
    exact p.adj_getVert_succ hk
  · rw [htail k (by omega), htail (k + 1) (by omega),
      show k + 1 - p.length = (k - p.length) + 1 by omega]
    exact hg _

/-- In a fixed normal slab, a path staying forward and meeting the middle ray has bounded
transverse coordinate. Only the two outer rays determine the bound. -/
theorem barrier_transverse_bound {n : Z2} (hn : n ∈ eightNormals)
    {A B C G : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hB : ∀ k, Planar.squareLattice.Adj (B k) (B (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hG : ∀ k, Planar.squareLattice.Adj (G k) (G (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hB0 : normalCoord n (B 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hab : transverseCoord n (A 0) < transverseCoord n (B 0))
    (hbc : transverseCoord n (B 0) < transverseCoord n (C 0))
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hBs : ∀ k, cutThickness n ≤ normalCoord n (B k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (hGs : ∀ k, cutThickness n ≤ normalCoord n (G k))
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop)
    (hAB : ∀ i j, A i ≠ B j) (hCB : ∀ i j, C i ≠ B j)
    (hAG : ∀ i j, A i ≠ G j) (hCG : ∀ i j, C i ≠ G j)
    (hmeet : ∃ i j, G i = B j)
    {N R : ℤ} (hN : cutThickness n ≤ N)
    (hRA : ∀ k, normalCoord n (A k) ≤ N → |transverseCoord n (A k)| ≤ R)
    (hRC : ∀ k, normalCoord n (C k) ≤ N → |transverseCoord n (C k)| ≤ R)
    (hGN : normalCoord n (G 0) ≤ N) :
    |transverseCoord n (G 0)| ≤ R + (N - cutThickness n) := by
  by_contra hnot
  have hlarge : R + (N - cutThickness n) < |transverseCoord n (G 0)| := lt_of_not_ge hnot
  obtain ⟨e, he, hne, hte⟩ := barrier_exists_unit_step hn
  let L : ℕ := (normalCoord n (G 0) - cutThickness n).toNat
  have hL : (L : ℤ) = normalCoord n (G 0) - cutThickness n :=
    Int.toNat_of_nonneg (sub_nonneg.2 (hGs 0))
  have hLN : (L : ℤ) ≤ N - cutThickness n := by omega
  let q : Z2 := G 0 - L • e
  let f : ℕ → Z2 := fun k => q + k • e
  have hf : ∀ k, Planar.squareLattice.Adj (f k) (f (k + 1)) := by
    intro k
    have h := (Planar.squareLattice_adj_add_iff (v := f k)).2 he
    have heq : f (k + 1) = e + f k := by
      dsimp only [f]
      rw [add_nsmul, one_nsmul]
      abel
    simpa only [zero_add, ← heq] using h
  have hf0 : f 0 = q := by simp [f]
  have hfL : f L = G 0 := by simp [f, q]
  have hfn (k : ℕ) : normalCoord n (f k) = cutThickness n + k := by
    simp only [f, q, barrier_normal_add, barrier_normal_sub, barrier_normal_nsmul, hne, mul_one]
    omega
  have hft (k : ℕ) : transverseCoord n (f k) =
      transverseCoord n (G 0) - ((L : ℤ) - k) * transverseCoord n e := by
    simp only [f, q, barrier_transverse_add, barrier_transverse_sub, barrier_transverse_nsmul]
    ring
  have hfar (k : ℕ) (hk : k ≤ L) : R < |transverseCoord n (f k)| := by
    have hdiff : |((L : ℤ) - k) * transverseCoord n e| ≤ N - cutThickness n := by
      rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ (L : ℤ) - k)]
      calc
        ((L : ℤ) - k) * |transverseCoord n e| ≤ ((L : ℤ) - k) * 1 :=
          mul_le_mul_of_nonneg_left hte (by omega)
        _ ≤ N - cutThickness n := by omega
    have htriangle := abs_add_le (transverseCoord n (f k))
      (((L : ℤ) - k) * transverseCoord n e)
    rw [show transverseCoord n (f k) + ((L : ℤ) - k) * transverseCoord n e =
      transverseCoord n (G 0) by rw [hft]; ring] at htriangle
    omega
  let p : Planar.squareLattice.Walk q (G 0) := (Planar.seqWalk f hf 0 L).copy hf0 (by simpa only [zero_add] using hfL)
  have hp (z : Z2) (hz : z ∈ p.support) :
      cutThickness n ≤ normalCoord n z ∧ normalCoord n z ≤ N ∧ R < |transverseCoord n z| := by
    rw [SimpleGraph.Walk.support_copy] at hz
    obtain ⟨k, hk, rfl⟩ := (Planar.mem_support_seqWalk_iff f hf 0 L).1 hz
    simp only [zero_add]
    refine ⟨?_, ?_, hfar k hk⟩ <;> rw [hfn] <;> omega
  let H : ℕ → Z2 := prependRay p G
  have hH := barrier_prepend_adj p hG rfl
  have hH0 : H 0 = q := prependRay_zero p G
  have hHn : normalCoord n (H 0) = cutThickness n := by
    rw [hH0, ← hf0, hfn]
    omega
  have hcases (k : ℕ) : H k ∈ p.support ∨ ∃ j, H k = G j := by
    by_cases hk : k ≤ p.length
    · left
      rw [show H k = p.getVert k from prependRay_prefix p G hk]
      exact p.getVert_mem_support k
    · exact Or.inr ⟨k - p.length, by simp [H, prependRay, hk]⟩
  have hHs (k : ℕ) : cutThickness n ≤ normalCoord n (H k) := by
    rcases hcases k with hk | ⟨j, hj⟩
    · exact (hp _ hk).1
    · rw [hj]; exact hGs j
  have hAH : ∀ i j, A i ≠ H j := by
    intro i j hij
    rcases hcases j with hk | ⟨k, hk⟩
    · have hh := hp _ hk
      rw [← hij] at hh
      exact (not_lt_of_ge (hRA i hh.2.1)) hh.2.2
    · exact hAG i k (hij.trans hk)
  have hCH : ∀ i j, C i ≠ H j := by
    intro i j hij
    rcases hcases j with hk | ⟨k, hk⟩
    · have hh := hp _ hk
      rw [← hij] at hh
      exact (not_lt_of_ge (hRC i hh.2.1)) hh.2.2
    · exact hCG i k (hij.trans hk)
  have hHB : ∃ i j, H i = B j := by
    obtain ⟨i, j, hij⟩ := hmeet
    exact ⟨p.length + i, j, (prependRay_tail p rfl i).trans hij⟩
  obtain ⟨hlo, hhi⟩ := barrier_root_between hn hA hB hC hH hA0 hB0 hC0 hHn
    hab hbc hAs hBs hCs hHs htA htC hAB hCB hAH hCH hHB
  change transverseCoord n (A 0) ≤ transverseCoord n (H 0) at hlo
  change transverseCoord n (H 0) ≤ transverseCoord n (C 0) at hhi
  have hfarq : R < |transverseCoord n (H 0)| := by
    rw [hH0, ← hf0]
    exact hfar 0 (Nat.zero_le _)
  have hRlo := abs_le.mp (hRA 0 (by omega))
  have hRhi := abs_le.mp (hRC 0 (by omega))
  have hbounded : |transverseCoord n (H 0)| ≤ R := abs_le.2 ⟨by omega, by omega⟩
  omega

end AhlbergHoffman.A2.PartA
