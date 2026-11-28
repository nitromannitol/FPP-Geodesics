/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.OrderAuxFrames
public import AhlbergHoffman.A2.PartA.NonAlternationAuxPaths

/-! # Tail invariance of the normal-coordinate order and boundary coordinates -/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem fixed_normal_step {n : Z2} (hn : n ∈ eightNormals) {g : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) :
    ∀ k, normalCoord n (g (k + 1)) ≤ normalCoord n (g k) + 1 := by
  intro k
  have h := hg k
  rw [Planar.squareLattice_adj_iff] at h
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [normalCoord] <;> omega

theorem fixed_firstHit_eventually_eq_of_tail {f f' : ℕ → Z2}
    (hf : ∀ k, (f (k + 1)).1 ≤ (f k).1 + 1)
    (hfs : Tendsto (fun k => (f k).1) atTop atTop)
    (hc : Coalesce f f') :
    ∀ᶠ M in atTop, Planar.firstHit f M = Planar.firstHit f' M := by
  obtain ⟨i, j, hij⟩ := hc
  obtain ⟨Af, hAf⟩ := Planar.exists_bound_range (fun k => (f k).1) i
  obtain ⟨Af', hAf'⟩ := Planar.exists_bound_range (fun k => (f' k).1) j
  filter_upwards [eventually_ge_atTop (max (max Af Af') ((f 0).1))] with M hM
  obtain ⟨μ, hμ, hμ1, hμ2⟩ := fixed_firstHit_spec hf hfs (M := M) (by omega)
  have hμi : i < μ := by
    by_contra h; have := hAf μ (by omega); omega
  have hset : sInf {k | (f' k).1 = M} = j + (μ - i) := by
    apply le_antisymm
    · apply Nat.sInf_le
      show (f' (j + (μ - i))).1 = M
      rw [← hij, Nat.add_sub_of_le hμi.le, hμ1]
    · apply le_csInf ⟨j + (μ - i), by
        show (f' (j + (μ - i))).1 = M
        rw [← hij, Nat.add_sub_of_le hμi.le, hμ1]⟩
      intro m hm
      by_contra h
      simp only [Set.mem_ofPred_eq] at hm
      by_cases hmj : m < j
      · have := hAf' m hmj.le; omega
      · have he : f' m = f (i + (m - j)) := by
          rw [hij, Nat.add_sub_of_le (by omega : j ≤ m)]
        rw [he] at hm
        have := hμ2 (i + (m - j)) (by omega)
        omega
  rw [hμ]
  simp only [Planar.firstHit, hset, ← hij, Nat.add_sub_of_le hμi.le]

theorem fixed_below_congr_coalesce {n : Z2} (hn : n ∈ eightNormals)
    {g h g' h' : ℕ → Z2}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hh : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1)))
    (hgs : Tendsto (fun k => normalCoord n (g k)) atTop atTop)
    (hhs : Tendsto (fun k => normalCoord n (h k)) atTop atTop)
    (hcg : Coalesce g g') (hch : Coalesce h h') :
    Planar.EventuallyBelow (fixedCoords n g) (fixedCoords n h) ↔
      Planar.EventuallyBelow (fixedCoords n g') (fixedCoords n h') := by
  have hc {f f' : ℕ → Z2} (h : Coalesce f f') :
      Coalesce (fixedCoords n f) (fixedCoords n f') := by
    obtain ⟨i, j, hij⟩ := h
    exact ⟨i, j, fun k => congrArg (fun z => (normalCoord n z, transverseCoord n z)) (hij k)⟩
  have h₁ := fixed_firstHit_eventually_eq_of_tail (fixed_normal_step hn hg) hgs (hc hcg)
  have h₂ := fixed_firstHit_eventually_eq_of_tail (fixed_normal_step hn hh) hhs (hc hch)
  constructor
  · intro h
    filter_upwards [h, h₁, h₂] with M hM hgM hhM
    rwa [← hgM, ← hhM]
  · intro h
    filter_upwards [h, h₁, h₂] with M hM hgM hhM
    rwa [hgM, hhM]

theorem fixed_prependRay_adj {x y : Z2} (p : Planar.squareLattice.Walk x y)
    {g : ℕ → Z2} (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (hg0 : g 0 = y) :
    ∀ k, Planar.squareLattice.Adj (prependRay p g k) (prependRay p g (k + 1)) := by
  have ht (k : ℕ) (hk : p.length ≤ k) : prependRay p g k = g (k - p.length) := by
    simpa only [Nat.add_sub_of_le hk] using prependRay_tail p hg0 (k - p.length)
  intro k
  by_cases hk : k < p.length
  · rw [prependRay_prefix p g hk.le, prependRay_prefix p g (by omega)]
    exact p.adj_getVert_succ hk
  · rw [ht k (by omega), ht (k + 1) (by omega),
      show k + 1 - p.length = k - p.length + 1 by omega]
    exact hg _

theorem fixed_normal_tendsto_of_coalesce (n : Z2) {g h : ℕ → Z2}
    (hg : Tendsto (fun k => normalCoord n (g k)) atTop atTop) (hc : Coalesce g h) :
    Tendsto (fun k => normalCoord n (h k)) atTop atTop := by
  obtain ⟨i, j, hij⟩ := hc
  apply (tendsto_add_atTop_iff_nat j).mp
  have ht := hg.comp (tendsto_add_atTop_nat i)
  simpa only [Function.comp_def, Nat.add_comm _ i, Nat.add_comm _ j, hij] using ht

theorem fixedBoundaryPoint_normal {n : Z2} (hn : n ∈ eightNormals) (a : Z2) (j : ℤ) :
    normalCoord n (fixedBoundaryPoint n a j) = normalCoord n a + cutThickness n := by
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fixedBoundaryPoint, fixedTau, cutThickness, normalCoord] <;> ring

theorem fixedBoundaryPoint_transverse_lt {n : Z2} (hn : n ∈ eightNormals)
    (a : Z2) {i j : ℤ} (hij : i < j) :
    transverseCoord n (fixedBoundaryPoint n a i) < transverseCoord n (fixedBoundaryPoint n a j) := by
  simp only [eightNormals, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fixedBoundaryPoint, fixedTau, cutThickness, transverseCoord] <;> omega

end AhlbergHoffman.A2.PartA
