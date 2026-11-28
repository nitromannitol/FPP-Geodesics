/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.EndOrderAuxSquare

/-!
# Joining disjoint exterior rays along a square boundary

The path follows the clockwise boundary for `L` steps and then follows a given
ray from its last visit. Different boundary lengths give a rooted tree whenever
the exterior tails are disjoint.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartA

open Planar

/-- A boundary arc followed by the tail of `g` beginning at `k`. -/
def boundaryRay (r s : ℤ) (L : ℕ) (g : ℕ → ℤ × ℤ) (k : ℕ) : ℕ → ℤ × ℤ :=
  fun t => if t ≤ L then sqPt r (s + t) else g (k + (t - L))

theorem boundaryRay_prefix (r s : ℤ) (L : ℕ) (g : ℕ → ℤ × ℤ) (k : ℕ)
    {t : ℕ} (ht : t ≤ L) : boundaryRay r s L g k t = sqPt r (s + t) := by
  rw [boundaryRay, ite_eq_left ht]

theorem boundaryRay_zero (r s : ℤ) (L : ℕ) (g : ℕ → ℤ × ℤ) (k : ℕ) :
    boundaryRay r s L g k 0 = sqPt r s := by
  rw [boundaryRay_prefix r s L g k (Nat.zero_le L), Nat.cast_zero, add_zero]

theorem boundaryRay_tail {r s : ℤ} {L : ℕ} {g : ℕ → ℤ × ℤ} {k : ℕ}
    (hp : sqPt r (s + L) = g k) (t : ℕ) :
    boundaryRay r s L g k (L + t) = g (k + t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [add_zero, boundaryRay_prefix _ _ _ _ _ le_rfl, hp, add_zero]
  · rw [boundaryRay, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem isRay_boundaryRay {r s : ℤ} (hr : 0 < r) {L : ℕ} (hL : (L : ℤ) < 8 * r)
    {g : ℕ → ℤ × ℤ} {k : ℕ} (hg : Planar.IsRay squareLattice g)
    (hp : sqPt r (s + L) = g k)
    (hout : ∀ t, 0 < t → ¬ InClosedBox r (g (k + t))) :
    Planar.IsRay squareLattice (boundaryRay r s L g k) := by
  have htail : ∀ t, L ≤ t → boundaryRay r s L g k t = g (k + (t - L)) := by
    intro t ht
    have he : t = L + (t - L) := by omega
    rw [he, boundaryRay_tail hp]
    congr 1
    omega
  refine ⟨fun t => ?_, fun i j he => ?_⟩
  · by_cases ht : t < L
    · rw [boundaryRay_prefix _ _ _ _ _ (by omega), boundaryRay_prefix _ _ _ _ _ (by omega)]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using sqPt_adj hr (s + t)
    · rw [htail t (by omega), htail (t + 1) (by omega)]
      rw [show k + (t + 1 - L) = k + (t - L) + 1 by omega]
      exact hg.adj (k + (t - L))
  · by_cases hi : i ≤ L <;> by_cases hj : j ≤ L
    · rw [boundaryRay_prefix _ _ _ _ _ hi, boundaryRay_prefix _ _ _ _ _ hj] at he
      rcases le_total i j with hij | hji
      · have := sqPt_inj hr (by omega) (by omega) he
        omega
      · have := sqPt_inj hr (by omega) (by omega) he.symm
        omega
    · rw [boundaryRay_prefix _ _ _ _ _ hi, htail j (by omega)] at he
      exact False.elim (hout (j - L) (by omega) (he ▸ (sqPt_mem hr _).1))
    · rw [htail i (by omega), boundaryRay_prefix _ _ _ _ _ hj] at he
      exact False.elim (hout (i - L) (by omega) (he.symm ▸ (sqPt_mem hr _).1))
    · rw [htail i (by omega), htail j (by omega)] at he
      have := hg.injective he
      omega

theorem treeLike_boundaryRay {r s : ℤ} (hr : 0 < r) {L M : ℕ}
    (hL : (L : ℤ) < 8 * r) (hM : (M : ℤ) < 8 * r)
    {g h : ℕ → ℤ × ℤ} {k l : ℕ}
    (houtg : ∀ t, 0 < t → ¬ InClosedBox r (g (k + t)))
    (houth : ∀ t, 0 < t → ¬ InClosedBox r (h (l + t)))
    (hdisj : ∀ i j, k ≤ i → l ≤ j → g i ≠ h j) :
    TreeLike (boundaryRay r s L g k) (boundaryRay r s M h l) := by
  intro i j he
  by_cases hi : i ≤ L <;> by_cases hj : j ≤ M
  · rw [boundaryRay_prefix _ _ _ _ _ hi, boundaryRay_prefix _ _ _ _ _ hj] at he
    have hij : i = j := by
      rcases le_total i j with hij | hji
      · have := sqPt_inj hr (by omega) (by omega) he
        omega
      · have := sqPt_inj hr (by omega) (by omega) he.symm
        omega
    subst j
    refine ⟨rfl, fun t ht => ?_⟩
    rw [boundaryRay_prefix _ _ _ _ _ (by omega), boundaryRay_prefix _ _ _ _ _ (by omega)]
  · rw [boundaryRay_prefix _ _ _ _ _ hi, boundaryRay, ite_eq_right hj] at he
    exact False.elim (houth (j - M) (by omega) (he ▸ (sqPt_mem hr _).1))
  · rw [boundaryRay, ite_eq_right hi, boundaryRay_prefix _ _ _ _ _ hj] at he
    exact False.elim (houtg (i - L) (by omega) (he.symm ▸ (sqPt_mem hr _).1))
  · rw [boundaryRay, ite_eq_right hi, boundaryRay, ite_eq_right hj] at he
    exact False.elim (hdisj _ _ (by omega) (by omega) he)

theorem boundaryRay_ne_of_lt {r s : ℤ} (hr : 0 < r) {L M : ℕ} (hLM : L < M)
    {g h : ℕ → ℤ × ℤ} {k l : ℕ} (hp : sqPt r (s + L) = g k)
    (hout : ¬ InClosedBox r (g (k + 1))) :
    boundaryRay r s L g k ≠ boundaryRay r s M h l := by
  intro he
  have he' := congrFun he (L + 1)
  rw [boundaryRay_tail hp 1, boundaryRay_prefix _ _ _ _ _ hLM] at he'
  exact hout (he'.symm ▸ (sqPt_mem hr _).1)

/-- A ray leaving the clockwise arc earlier has the larger lexicographic code. -/
theorem boundaryRay_code_lt_of_lt {r s : ℤ} (hr : 0 < r) {L M : ℕ}
    (hL : 0 < L) (hLM : L < M) {g h : ℕ → ℤ × ℤ} {k l : ℕ}
    (hp : sqPt r (s + L) = g k) (hg : squareLattice.Adj (g k) (g (k + 1)))
    (hout : ¬ InClosedBox r (g (k + 1))) :
    rayCode (boundaryRay r s M h l) < rayCode (boundaryRay r s L g k) := by
  have hpre : ∀ t ≤ L, boundaryRay r s M h l t = boundaryRay r s L g k t := by
    intro t ht
    rw [boundaryRay_prefix _ _ _ _ _ (by omega), boundaryRay_prefix _ _ _ _ _ ht]
  have hccw := ccwSBtw_sqPt_outward hr (s + L) (hp ▸ hg) hout
  unfold CcwSBtw at hccw
  have hne₁ : dirIndex (sqPt r (s + L + 1) - sqPt r (s + L)) ≠
      dirIndex (g (k + 1) - sqPt r (s + L)) := fun e => sbtw_irrefl_left (e ▸ hccw)
  have hne₂ : dirIndex (sqPt r (s + L + 1) - sqPt r (s + L)) ≠
      dirIndex (sqPt r (s + L - 1) - sqPt r (s + L)) :=
    fun e => sbtw_irrefl_left_right (e ▸ hccw)
  have hne₃ : dirIndex (g (k + 1) - sqPt r (s + L)) ≠
      dirIndex (sqPt r (s + L - 1) - sqPt r (s + L)) :=
    fun e => sbtw_irrefl_right (e ▸ hccw)
  have hdigit : turnDigit (boundaryRay r s M h l) L < turnDigit (boundaryRay r s L g k) L := by
    rw [turnDigit, turnDigit, ite_eq_right (by omega), ite_eq_right (by omega),
      boundaryRay_prefix _ _ _ _ _ (by omega), boundaryRay_prefix _ _ _ _ _ (by omega),
      boundaryRay_prefix _ _ _ _ _ (by omega),
      boundaryRay_tail hp 1,
      boundaryRay_prefix _ _ _ _ _ le_rfl, boundaryRay_prefix _ _ _ _ _ (by omega)]
    rw [show s + ((L + 1 : ℕ) : ℤ) = s + L + 1 by omega,
      show s + ((L - 1 : ℕ) : ℤ) = s + L - 1 by omega]
    exact (fin4_arm _ _ _ hne₁ hne₂ hne₃).mpr hccw
  exact (rayCode_lt_iff_of_split (fun t ht => turnDigit_eq_of_agree hpre ht) hdigit.ne).mpr hdigit

/-- The circular order of the attached rays agrees with that of their boundary points. -/
theorem treeSBtw_boundaryRay_iff {r s : ℤ} (hr : 0 < r) {L M : ℕ}
    (hL : 0 < L) (hM : 0 < M) (hne : L ≠ M)
    (hLr : (L : ℤ) < 8 * r) (hMr : (M : ℤ) < 8 * r)
    {g₁ g₂ g₃ : ℕ → ℤ × ℤ} {k₁ k₂ k₃ : ℕ}
    (hp₁ : sqPt r s = g₁ k₁) (hp₂ : sqPt r (s + L) = g₂ k₂)
    (hp₃ : sqPt r (s + M) = g₃ k₃)
    (hg₁ : squareLattice.Adj (g₁ k₁) (g₁ (k₁ + 1)))
    (hg₂ : squareLattice.Adj (g₂ k₂) (g₂ (k₂ + 1)))
    (hg₃ : squareLattice.Adj (g₃ k₃) (g₃ (k₃ + 1)))
    (hout₁ : ¬ InClosedBox r (g₁ (k₁ + 1)))
    (hout₂ : ¬ InClosedBox r (g₂ (k₂ + 1)))
    (hout₃ : ¬ InClosedBox r (g₃ (k₃ + 1))) :
    TreeSBtw (boundaryRay r s 0 g₁ k₁) (boundaryRay r s L g₂ k₂) (boundaryRay r s M g₃ k₃) ↔
      sbtw (latticeAngle (g₁ k₁)) (latticeAngle (g₂ k₂)) (latticeAngle (g₃ k₃)) := by
  let f₁ := boundaryRay r s 0 g₁ k₁
  let f₂ := boundaryRay r s L g₂ k₂
  let f₃ := boundaryRay r s M g₃ k₃
  have hp₁' : sqPt r (s + (0 : ℕ)) = g₁ k₁ := by simpa only [Nat.cast_zero, add_zero] using hp₁
  have hfirst : turnDigit f₂ 0 = turnDigit f₃ 0 := by
    apply turnDigit_congr
    · exact (boundaryRay_zero _ _ _ _ _).trans (boundaryRay_zero _ _ _ _ _).symm
    · exact (boundaryRay_prefix _ _ _ _ _ hL).trans (boundaryRay_prefix _ _ _ _ _ hM).symm
    · exact (boundaryRay_zero _ _ _ _ _).trans (boundaryRay_zero _ _ _ _ _).symm
  have hdiff : turnDigit f₁ 0 ≠ turnDigit f₂ 0 := by
    change dirIndex (f₁ 1 - f₁ 0) ≠ dirIndex (f₂ 1 - f₂ 0)
    dsimp only [f₁, f₂]
    change dirIndex (boundaryRay r s 0 g₁ k₁ (0 + 1) - boundaryRay r s 0 g₁ k₁ 0) ≠ _
    rw [boundaryRay_tail hp₁' 1, boundaryRay_zero, boundaryRay_prefix _ _ _ _ _ hL,
      boundaryRay_zero]
    intro he
    have hpoint := eq_of_dirIndex_sub_eq (hp₁ ▸ hg₁) (sqPt_adj hr s) he
    exact hout₁ (hpoint.symm ▸ (sqPt_mem hr _).1)
  have hdiff' : turnDigit f₁ 0 ≠ turnDigit f₃ 0 := by rwa [← hfirst]
  have hne₁₂ : rayCode f₁ ≠ rayCode f₂ := by
    intro he
    exact hdiff (congrArg (fun f : Lex (ℕ → Fin 4) => ofLex f 0) he)
  have hne₁₃ : rayCode f₁ ≠ rayCode f₃ := by
    intro he
    exact hdiff' (congrArg (fun f : Lex (ℕ → Fin 4) => ofLex f 0) he)
  have hcmp : rayCode f₁ < rayCode f₂ ↔ rayCode f₁ < rayCode f₃ := by
    rw [rayCode_lt_iff_of_split (k := 0) (by omega) hdiff,
      rayCode_lt_iff_of_split (k := 0) (by omega) hdiff', hfirst]
  have hcyc : TreeSBtw f₁ f₂ f₃ ↔ rayCode f₂ < rayCode f₃ := by
    rw [treeSBtw_iff_cyc, cyc_rotate, cyc_iff_lt_of hcmp hne₁₂ hne₁₃]
    rfl
  have horder : rayCode f₂ < rayCode f₃ ↔ M < L := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hc := boundaryRay_code_lt_of_lt (h := g₃) (l := k₃) hr hL h hp₂ hg₂ hout₂
      exact ⟨fun hh => False.elim (hc.asymm hh), fun hh => False.elim (h.asymm hh)⟩
    · have hc := boundaryRay_code_lt_of_lt (h := g₂) (l := k₂) hr hM h hp₃ hg₃ hout₃
      exact ⟨fun _ => h, fun _ => hc⟩
  have hangle : M < L ↔
      sbtw (latticeAngle (g₁ k₁)) (latticeAngle (g₂ k₂)) (latticeAngle (g₃ k₃)) := by
    rw [← hp₁, ← hp₂, ← hp₃]
    exact (sbtw_latticeAngle_sqPt_iff hr hL hM hLr hMr).symm
  exact hcyc.trans (horder.trans hangle)

end AhlbergHoffman.A2.PartA
