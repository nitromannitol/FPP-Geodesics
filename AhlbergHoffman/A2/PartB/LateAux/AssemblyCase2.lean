/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyCase1

/-!
# Sources in the diamond case

The diamond case of the late-witness lemma: the full-width direction arcs of the
`l^1` geometry. A good source in the strip below the reference has a witness ray confined near
its translated cone `{r ≥ -c |s|}`, while the half-line from the source misses the reference by
the annulus exclusion.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The reference vertices outside the annulus and the eventual cone avoid the band of height `3`
around the west half-line from a source in the strip below the reference. -/
theorem diamond_band_gamma (A : Plane ≃ₗᵢ[ℝ] Plane) {L : ℕ → ℤ × ℤ} {c ε : ℝ} {n : ℕ} {N : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hε1 : ε ≤ 1 / 1000) (hscale : 100 ≤ ε * n)
    (hN : N ≤ (n : ℝ) / 2)
    (hcone : ∀ i, N ≤ ‖toPlane (L i)‖ →
      -(1 / 2 : ℝ) * |(A (toPlane (L i))) 1| ≤ (A (toPlane (L i))) 0)
    (hexclude : Disjoint (range L) (diamondAnnulus A c ε n)) {v : ℤ × ℤ}
    (hvs : -3 * (n : ℝ) / 10 ≤ (A (toPlane v)) 1 ∧ (A (toPlane v)) 1 ≤ -(n : ℝ) / 5)
    (hvr : (A (toPlane v)) 0 - c * |(A (toPlane v)) 1| ≤ 2 * ε * n / 3) :
    ∀ k, (A (toPlane (L k))) 0 ≤ (A (toPlane v)) 0 + 3 →
      3 < |(A (toPlane (L k))) 1 - (A (toPlane v)) 1| := by
  intro k hr
  by_contra hcon
  push Not at hcon
  have hs := hcon
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hepsn : ε * n ≤ (n : ℝ) / 1000 := by
    nlinarith only [mul_le_mul_of_nonneg_right hε1 hn]
  have hnlarge : (100000 : ℝ) ≤ n := by linarith only [hscale, hepsn]
  have hvs0 : (A (toPlane v)) 1 ≤ 0 := by linarith only [hvs.2, hn]
  have hys0 : (A (toPlane (L k))) 1 ≤ 0 := by
    linarith only [(abs_le.mp hs).2, hvs.2, hnlarge]
  have hysU : |(A (toPlane (L k))) 1| ≤ 3 * (n : ℝ) / 10 + 3 := by
    rw [abs_of_nonpos hys0]
    linarith only [(abs_le.mp hs).1, hvs.1]
  have hysL : (n : ℝ) / 5 - 3 ≤ |(A (toPlane (L k))) 1| := by
    rw [abs_of_nonpos hys0]
    linarith only [(abs_le.mp hs).2, hvs.2]
  have hvabs : |(A (toPlane v)) 1| ≤ 3 * (n : ℝ) / 10 := by
    rw [abs_of_nonpos hvs0]
    linarith only [hvs.1]
  have hvrU : (A (toPlane v)) 0 + 3 < (n : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hvabs hc0
    have hm' := mul_le_mul_of_nonneg_right hc1 (by linarith only [hn] : 0 ≤ 3 * (n : ℝ) / 10)
    nlinarith only [hm, hm', hvr, hepsn, hnlarge]
  have hycone : (A (toPlane (L k))) 0 ≤ c * |(A (toPlane (L k))) 1| + ε * n := by
    have hs' := abs_sub_abs_le_abs_sub ((A (toPlane v)) 1) ((A (toPlane (L k))) 1)
    rw [abs_sub_comm] at hs'
    have hm := mul_le_mul_of_nonneg_left (hs'.trans hs) hc0
    nlinarith only [hr, hvr, hm, hc1, hscale]
  have hyinner : 10 * ε * n ≤ |(A (toPlane (L k))) 1| := by
    nlinarith only [hysL, hepsn, hnlarge]
  have hysHalf : |(A (toPlane (L k))) 1| ≤ (n : ℝ) / 2 := by
    linarith only [hysU, hnlarge]
  by_cases hyouter : max |(A (toPlane (L k))) 0| |(A (toPlane (L k))) 1| ≤ (n : ℝ) / 2
  · exact disjoint_left.mp hexclude ⟨k, rfl⟩ ⟨hycone, hyinner.trans (le_max_right _ _), hyouter⟩
  · have hyrLarge : (n : ℝ) / 2 < |(A (toPlane (L k))) 0| := by
      rcases lt_max_iff.mp (lt_of_not_ge hyouter) with h | h
      · exact h
      · exact False.elim (not_lt_of_ge hysHalf h)
    have hyrNeg : (A (toPlane (L k))) 0 < -(n : ℝ) / 2 := by
      rcases le_total 0 ((A (toPlane (L k))) 0) with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hyrLarge
        exact False.elim (by linarith only [hyrLarge, hr, hvrU])
      · rw [abs_of_nonpos hy0] at hyrLarge
        linarith only [hyrLarge]
    have hnorm : N ≤ ‖toPlane (L k)‖ := by
      have h := Convex.abs_apply_le_norm (A (toPlane (L k))) 0
      rw [A.norm_map] at h
      exact hN.trans (hyrLarge.le.trans h)
    have hc := hcone k hnorm
    linarith only [hc, hysU, hyrNeg, hnlarge]

theorem source_case2 {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {C Pr : Config → Set (ℕ → ℤ × ℤ)} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hS : Setup ω (FL ω) (FU ω) A) (hc : CovData ω FL FU C Pr)
    (B : Plane ≃ₗᵢ[ℝ] Plane) (hB0 : ∀ p, (B p) 0 = (A p) 0) (hB1 : ∀ p, |(B p) 1| = |(A p) 1|)
    {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) {m : ℕ}
    {H : ℕ → ℤ × ℤ} {N : ℝ}
    (hcone : ∀ i, N ≤ ‖toPlane (H i)‖ →
      -(1 / 2 : ℝ) * |(B (toPlane (H i))) 1| ≤ (B (toPlane (H i))) 0)
    {R n : ℕ} (hscale : 100 ≤ ε * n) (hN : N ≤ (n : ℝ) / 2)
    (hexclude : Disjoint (range H) (diamondAnnulus B c ε n))
    (hmR : (1 + c) * (m + 2) + 2 * (1 + c) * R + 10 < ε * n / 3)
    {v : ℤ × ℤ} (hv : latticeShift v ω ∈ sourceEvent C Pr FL FU A (-c) m)
    (hvs : -3 * (n : ℝ) / 10 ≤ (B (toPlane v)) 1 ∧ (B (toPlane v)) 1 ≤ -(n : ℝ) / 5)
    (hvr : ε * n / 3 ≤ (B (toPlane v)) 0 - c * |(B (toPlane v)) 1| ∧
      (B (toPlane v)) 0 - c * |(B (toPlane v)) 1| ≤ 2 * ε * n / 3) :
    SourceClaim ω (C ω) (Pr ω) (FL ω 0) (FU ω 0) H B R := by
  obtain ⟨g, hgr, hg0, hgC, hgP, hgs, hconf⟩ :=
    source_unpack hS hc (κ := -c) ⟨by linarith, by linarith⟩ hv
  have hmargin : ∀ i, (B (toPlane v)) 0 - c * |(B (toPlane v)) 1| - (1 + c) * ((m : ℝ) + 1) ≤
      (B (toPlane (g i))) 0 + c * |(B (toPlane (g i))) 1| := by
    intro i
    obtain ⟨p, hp, hd⟩ := hconf i
    have hp' : -c * |(B p) 1| ≤ (B p) 0 := by
      rw [hB0, hB1]; linarith
    exact margin_of_cone_nbhd B hc0.le hp' hd
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : (0 : ℝ) < 1 + c := by linarith
  have hnpos : (0 : ℝ) < n :=
    lt_of_not_ge fun h => by nlinarith [mul_le_mul_of_nonneg_left h hε0.le]
  have hεn : ε * n ≤ (n : ℝ) / 1000 := by
    nlinarith only [mul_le_mul_of_nonneg_right hε1 hnpos.le]
  have ha0 : 10 < (B (toPlane v)) 0 - c * |(B (toPlane v)) 1| - (1 + c) * ((m : ℝ) + 1) := by
    nlinarith [hvr.1]
  refine ⟨v, g, hgr, hg0, hgC, hgP, hgs, by linarith [hvs.2], ?_, ?_, ?_⟩
  · exact diamond_band_gamma B hc0.le hc1 hε1 hscale hN hcone hexclude hvs hvr.2
  · intro i hi
    by_contra hcon
    push Not at hcon
    have h1 := mul_le_mul_of_nonneg_left hcon hc0.le
    have h2 := hmargin i
    linarith
  · intro j
    exact lt_max_of_margin B (c := c)
      (a := (B (toPlane v)) 0 - c * |(B (toPlane v)) 1| - (1 + c) * ((m : ℝ) + 1)) hc0.le R (g j)
      (by nlinarith [hvr.1]) (hmargin j)

end AhlbergHoffman.A2.PartB.Late
