/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Flanks
public import AhlbergHoffman.A2.PartC.Obligations.Compactness

/-! # Prefix exclusion in a finite union of empty intervals

The additivity of rooted wedges decomposes the corner wedge into consecutive wedges. Applying
the prefix squeezing for empty gaps to each of the finitely many intervals gives one
configuration-dependent radius. All canonical-prefix exclusions retain the same deterministic
depth and endpoint radius.
-/

@[expose] public section

open Set Filter

namespace AhlbergHoffman.A2.PartC.Barrier

/-- Finite empty-interval squeezing followed by the canonical-prefix exclusions. This is
pathwise, and all ray-order and empty-interval hypotheses hold simultaneously. -/
theorem eventually_not_mem_finite_empty_wedges {ω : Config} (hω : IsMetricConfig ω)
    {n : ℕ} (hn : 1 ≤ n)
    {G : Fin (n + 1) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ i, G i ω 0 ∈ rays ω 0) {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω 0)
    (hord : ∀ i j : Fin (n + 1), i < j → EndsCCW (G j ω 0) E (G i ω 0))
    (hempty : ∀ j : Fin n, ∀ g ∈ rays ω 0,
      ¬ EndsCCW (G j.castSucc ω 0) g (G j.succ ω 0))
    {m R : ℕ} (hm : 1 ≤ m)
    (hbad : ∀ i, ω ∉ canonicalPrefixBadEvent (G i) m R)
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (G 0 ω 0) (G (Fin.last n) ω 0) E hω (hG 0) (hG (Fin.last n)) hE
        (Or.inr (hord 0 (Fin.last n) (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))) := by
  have hfar (K : ℕ) : ∀ᶠ k in atTop,
      (K : ℤ) ≤ max |(u k).1| |(u k).2| ∧ (K : ℤ) ≤ max |(v k).1| |(v k).2| := by
    filter_upwards [huv.eventually_ge_atTop (K : ℤ)] with k hk
    exact le_min_iff.mp hk
  have hinterval (j : Fin n) : ∀ᶠ k in atTop, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (G j.castSucc ω 0) (G j.succ ω 0) E hω
        (hG j.castSucc) (hG j.succ) hE
        (Or.inr (hord j.castSucc j.succ Fin.castSucc_lt_succ)) := by
    obtain ⟨K, hK⟩ := exists_prefixBadEvent_of_empty hω (hG j.castSucc) (hG j.succ) hE
      (hord j.castSucc j.succ Fin.castSucc_lt_succ) (hempty j) hm R
    filter_upwards [hfar R, hfar K] with k hk hkK hthrough hmem
    rcases hK (u k) (v k) hk.1 hk.2 hkK.2 hthrough hmem with h | h
    · exact hbad j.castSucc h
    · exact hbad j.succ h
  have hall : ∀ᶠ k in atTop, ∀ j : Fin n, 0 ∈ geoSet ω (u k) (v k) →
      v k ∉ wedge (G j.castSucc ω 0) (G j.succ ω 0) E hω
        (hG j.castSucc) (hG j.succ) hE
        (Or.inr (hord j.castSucc j.succ Fin.castSucc_lt_succ)) :=
    eventually_all.mpr hinterval
  have hsplit := wedge_eq_iUnion hω hn hG hE (fun i j hij => Or.inr (hord i j hij))
  filter_upwards [hall] with k hk hthrough hmem
  rw [hsplit] at hmem
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  exact hk j hthrough hj

/-- If none of the finitely many boundary rays is an arm of a bigeodesic, empty consecutive
intervals exclude midpoint geodesics in the whole corner wedge eventually. Both cutoffs
may depend on the configuration; the conclusion is an eventual statement on that configuration. -/
theorem eventually_not_midpoint_in_finite_empty_wedges {ω : Config} (hω : IsMetricConfig ω)
    {n : ℕ} (hn : 1 ≤ n)
    {G : Fin (n + 1) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hG : ∀ i, G i ω 0 ∈ rays ω 0)
    (hnot : ∀ i, G i ω 0 ∉ bigeodesicArms ω 0)
    {E : ℕ → ℤ × ℤ} (hE : E ∈ rays ω 0)
    (hord : ∀ i j : Fin (n + 1), i < j → EndsCCW (G j ω 0) E (G i ω 0))
    (hempty : ∀ j : Fin n, ∀ g ∈ rays ω 0,
      ¬ EndsCCW (G j.castSucc ω 0) g (G j.succ ω 0))
    {u v : ℕ → ℤ × ℤ}
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    ∀ᶠ k in atTop, ¬ (0 ∈ geoSet ω (u k) (v k) ∧
      v k ∈ wedge (G 0 ω 0) (G (Fin.last n) ω 0) E hω (hG 0) (hG (Fin.last n)) hE
        (Or.inr (hord 0 (Fin.last n) (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))) := by
  classical
  have hcut (i : Fin (n + 1)) := exists_prefix_exclusion hω (hG i) (hnot i)
  choose mi Ri hmi hcuti using hcut
  let m := Finset.univ.sup mi
  let R := Finset.univ.sup Ri
  have hmle (i : Fin (n + 1)) : mi i ≤ m := Finset.le_sup (Finset.mem_univ i)
  have hRle (i : Fin (n + 1)) : Ri i ≤ R := Finset.le_sup (Finset.mem_univ i)
  have hm : 1 ≤ m := (hmi 0).trans (hmle 0)
  have hbad (i : Fin (n + 1)) : ω ∉ canonicalPrefixBadEvent (G i) m R := by
    rintro ⟨a, b, ha, hb, hthrough, q, hq, hlen, hprefix⟩
    have hRi : (Ri i : ℤ) ≤ (R : ℤ) := by exact_mod_cast hRle i
    apply hcuti i a b hthrough
      (by simpa only [sub_zero] using hRi.trans ha)
      (by simpa only [sub_zero] using hRi.trans hb) q hq
    exact ⟨(hmle i).trans hlen, fun k hk => hprefix k (hk.trans (hmle i))⟩
  filter_upwards [eventually_not_mem_finite_empty_wedges hω hn hG hE hord hempty hm hbad huv]
    with k hk hthrough
  exact hk hthrough.1 hthrough.2

end AhlbergHoffman.A2.PartC.Barrier
