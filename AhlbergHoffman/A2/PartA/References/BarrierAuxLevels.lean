/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.References.BarrierAuxRecords

/-! # Choosing cheap finite cut levels on the three-ray event -/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem barrier_first_hit_indices {n : Z2} (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → Z2)
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    (hcoord : ∀ t j, transverseCoord n (c t j) = transverseCoord n (c t 0) + j)
    {A C : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop)
    (horder : transverseCoord n (A 0) < transverseCoord n (C 0))
    (hdisj : ∀ i j, A i ≠ C j) {m : ℤ} (hm : cutThickness n < m) :
    ∃ j k : ℤ, j < k ∧ c m j = barrierHit n A m ∧ c m k = barrierHit n C m := by
  have hsA := barrierHit_spec hn hA htA (hA0.le.trans hm.le)
  have hsC := barrierHit_spec hn hC htC (hC0.le.trans hm.le)
  have hbandA : barrierHit n A m ∈ range (c m) := by
    rw [hrange]
    exact ⟨hsA.1.ge, by rw [hsA.1]; have := (barrier_thickness_bounds n).1; omega⟩
  have hbandC : barrierHit n C m ∈ range (c m) := by
    rw [hrange]
    exact ⟨hsC.1.ge, by rw [hsC.1]; have := (barrier_thickness_bounds n).1; omega⟩
  obtain ⟨j, hj⟩ := hbandA
  obtain ⟨k, hk⟩ := hbandC
  have hord := barrier_first_exits_order hn hA hC hA0 hC0 hAs hCs horder hdisj hm
    hsA.1 hsC.1 hsA.2 hsC.2
  change transverseCoord n (barrierHit n A m) < transverseCoord n (barrierHit n C m) at hord
  rw [← hj, ← hk] at hord
  have hjc := hcoord m j
  have hkc := hcoord m k
  exact ⟨j, k, by omega, hj, hk⟩

theorem barrier_exists_bounded_cheap_level {n : Z2} (hn : n ∈ eightNormals)
    (c : ℤ → ℤ → Z2) (ω : Config)
    (hline : ∀ t, Planar.IsLine Planar.squareLattice (c t))
    (hrange : ∀ t, range (c t) = {z | t ≤ normalCoord n z ∧
      normalCoord n z ≤ t + cutThickness n})
    (hdist : ∀ t a b, a ≤ b → barrierL1 (c t a) (c t b) = b - a)
    (hcoord : ∀ t j, transverseCoord n (c t j) = transverseCoord n (c t 0) + j)
    {A C : ℕ → Z2}
    (hA : ∀ k, Planar.squareLattice.Adj (A k) (A (k + 1)))
    (hC : ∀ k, Planar.squareLattice.Adj (C k) (C (k + 1)))
    (hA0 : normalCoord n (A 0) = cutThickness n)
    (hC0 : normalCoord n (C 0) = cutThickness n)
    (hAs : ∀ k, cutThickness n ≤ normalCoord n (A k))
    (hCs : ∀ k, cutThickness n ≤ normalCoord n (C k))
    (htA : Tendsto (fun k => normalCoord n (A k)) atTop atTop)
    (htC : Tendsto (fun k => normalCoord n (C k)) atTop atTop)
    (hdisj : ∀ i j, A i ≠ C j)
    {a b : ℤ} (hab : a < b) (hAa : A 0 = c 0 a) (hCb : C 0 = c 0 b)
    {M c₀ lam : ℝ} (hc₀ : 0 < c₀) (hcl : c₀ < lam) (hlM : lam < M)
    (hM : ∀ e : Edge, (ω e : ℝ) ≤ M)
    (hfast : ∀ᶠ z in cofinite,
      (passageTime ω (c 0 a) z : ℝ) ≤ c₀ * (barrierL1 (c 0 a) z : ℝ))
    (hnarrow : ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop,
      (barrierL1 (barrierHit n A m) (barrierHit n C m) : ℝ) ≤ ε * m) :
    ∃ (m : ℕ) (j k : ℤ), cutThickness n < m ∧ j < k ∧
      c m j = barrierHit n A m ∧ c m k = barrierHit n C m ∧
      barrierCheap c ω m a b j k lam := by
  have hlam : 0 < lam := hc₀.trans hcl
  have hS : 0 < M + lam := by linarith only [hlam, hlM]
  obtain ⟨ε, hε, hlarge⟩ := barrier_exists_tolerance hS hcl (b - a) (cutThickness n)
  have hfastHit := (barrierHit_tendsto_cofinite hn hA htA).eventually hfast
  have hev := (eventually_gt_atTop (cutThickness n).toNat).and (hlarge.and hfastHit)
  obtain ⟨m, hgapm, hmbig, hlarge_m, hfast_m⟩ := ((hnarrow ε hε).and_eventually hev).exists
  have hm : cutThickness n < (m : ℤ) := by omega
  have hsA := barrierHit_spec hn hA htA (hA0.le.trans hm.le)
  have horder : transverseCoord n (A 0) < transverseCoord n (C 0) := by
    rw [hAa, hCb]
    have ha := hcoord 0 a
    have hb := hcoord 0 b
    omega
  obtain ⟨j, k, hjk, hj, hk⟩ := barrier_first_hit_indices hn c hrange hcoord hA hC
    hA0 hC0 hAs hCs htA htC horder hdisj hm
  have hL : (m : ℤ) - cutThickness n ≤ barrierL1 (c 0 a) (c m j) := by
    have hb := barrier_normal_le_length hn (A 0) (barrierHit n A m)
    rw [hA0, hsA.1, hAa, ← hj] at hb
    have hnonneg : 0 ≤ (m : ℤ) - cutThickness n := by omega
    rwa [abs_of_nonneg hnonneg] at hb
  have htop : ((k - j : ℤ) : ℝ) ≤ ε * m := by
    rw [← hj, ← hk, hdist _ _ _ hjk.le] at hgapm
    exact hgapm
  have hstrict := hlarge_m (barrierL1 (c 0 a) (c m j)) (k - j) hL htop
  refine ⟨m, j, k, hm, hjk, hj, hk, ?_⟩
  apply barrierCheap_of_bounded c ω hline hdist hlam hM m a b j k hab.le hjk.le
  · simpa only [← hj] using hfast_m
  · exact hstrict

end AhlbergHoffman.A2.PartA
