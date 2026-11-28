/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Fine
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Bad
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Extract
public import AhlbergHoffman.Strict.R415.Geometry.Rows
public import AhlbergHoffman.Strict.R415.Geometry.Horizontal

/-! # Hysteresis rows and the marked pieces

The fine polygon of `fp` is tracked by hysteresis (`Geometry.hysteresisRows`) at its
transverse values `y = s ξ₁ + ξ₂` (`fineRows`); a piece's row is the row of the last
fine vertex at or before its starting cut (`pieceRows`). A piece is marked
(`markedSet`) when a row change happens inside it, or when a bad fine interval (its
direction leaves the open set `U`) meets the two mark intervals around it; the second
condition contains both terminal arcs of its cuts. Then

* `pieceRows_succ_eq`: an unmarked piece has the row of its successor;
* `card_markedSet_le`: at most one piece per row change and three per bad fine
  interval are marked (a fine trace of diameter `2ϱ < K` cannot contain two marks);
* `rowVariation_pieceRows_le` and `fineRows_variation_le`: the piece-row variation is at
  most the hysteresis variation, which the transverse variation controls;
* `abs_fineRows_le`: rows stay in the box;
* `cutColumn_lt_of_not_marked`: an unmarked piece moves forward by at least `K/2` in
  the first frame coordinate, so its end column is larger (polygon calculation
  `Geometry.FinePartition.submotion` and `Geometry.regular_piece_forward`).
-/

@[expose] public noncomputable section

open Finset
open scoped NNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

section Marked

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z}
  {K H : ℝ} {N : ℕ} {ϱ : ℝ} {Mf : ℕ}

/-- The fine time of vertex `k`, clamped at the last one. -/
def fineTime (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)
    (k : ℕ) : ℝ :=
  fp.time ⟨min k Mf, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The transverse values of the fine polygon. -/
def fineTransverse (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)
    (s : ℝ) (k : ℕ) : ℝ :=
  transverse s (Geometry.walkCoordinates φ n γ (fineTime fp k))

/-- Hysteresis rows of the fine polygon. -/
def fineRows (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)
    (s σ b : ℝ) : ℕ → ℤ :=
  Geometry.hysteresisRows σ b (fineTransverse fp s)

/-- The last fine vertex at or before time `t`. -/
def lastFine (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)
    (t : ℝ) : ℕ :=
  ((range (Mf + 1)).filter fun k => fineTime fp k ≤ t).sup id

/-- The mark time `h`, clamped at the last mark. -/
def markTime (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (h : ℕ) : ℝ :=
  p.marks.time ⟨min h N, Nat.lt_succ_of_le (min_le_right _ _)⟩

variable (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
  (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)

/-- The row of each piece: the hysteresis row at its starting cut. -/
def pieceRows (s σ b : ℝ) (i : ℕ) : ℤ := fineRows fp s σ b (lastFine fp (cutVisit p i))

/-- A bad fine interval: its direction leaves `U`. -/
def BadFine (μ : PlaneNorm) (U : Set Plane) (j : Fin Mf) : Prop :=
  (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∉ U

/-- The marked pieces `𝓘₀`. -/
def markedSet (μ : PlaneNorm) (U : Set Plane) (s σ b : ℝ) : Finset ℕ :=
  (range (N - 1)).filter fun i =>
    (∃ k ∈ range Mf, fineRows fp s σ b (k + 1) ≠ fineRows fp s σ b k ∧
      (cutVisit p i : ℝ) < fineTime fp (k + 1) ∧ fineTime fp (k + 1) ≤ cutVisit p (i + 1)) ∨
    (∃ j : Fin Mf, BadFine fp μ U j ∧ fp.time j.castSucc ≤ markTime p (i + 2) ∧
      markTime p i ≤ fp.time j.succ)

theorem fineTime_mono : Monotone (fineTime fp) := by
  intro k k' h
  unfold fineTime
  apply fp.increasing.monotone
  exact Fin.mk_le_mk.2 (min_le_min h le_rfl)

theorem fineTime_zero : fineTime fp 0 = 0 := by
  unfold fineTime; simp only [Nat.zero_min]; exact fp.first

theorem lastFine_le (t : ℝ) : lastFine fp t ≤ Mf := by
  apply Finset.sup_le
  intro k hk
  have := mem_range.1 (mem_filter.1 hk).1
  simp only [id]; omega

theorem le_lastFine {t : ℝ} {k : ℕ} (hk : k ≤ Mf) (ht : fineTime fp k ≤ t) : k ≤ lastFine fp t :=
  le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (by omega), ht⟩)

theorem fineTime_lastFine_le {t : ℝ} (ht : 0 ≤ t) : fineTime fp (lastFine fp t) ≤ t := by
  have hne : ((range (Mf + 1)).filter fun k => fineTime fp k ≤ t).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos _), by rw [fineTime_zero]; exact ht⟩⟩
  obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_sup _ hne id
  unfold lastFine
  rw [hkeq]
  exact (mem_filter.1 hk).2

theorem lt_fineTime_of_lastFine_lt {t : ℝ} {k : ℕ} (hk : k ≤ Mf) (hlt : lastFine fp t < k) :
    t < fineTime fp k := by
  by_contra h
  push Not at h
  exact absurd (le_lastFine fp hk h) (not_le.2 hlt)

theorem lastFine_mono : Monotone (lastFine fp) := by
  intro t t' h
  apply sup_mono
  intro k hk
  simp only [mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans h⟩

theorem markTime_mono : Monotone (markTime p) := by
  intro h h' hh
  unfold markTime
  exact p.marks.increasing.monotone (Fin.mk_le_mk.2 (min_le_min hh le_rfl))

/-- Rows are constant across fine vertices without a row change. -/
theorem fineRows_eq_of_no_change {s σ b : ℝ} {a c : ℕ} (hac : a ≤ c)
    (h : ∀ k, a < k → k ≤ c → fineRows fp s σ b k = fineRows fp s σ b (k - 1)) :
    fineRows fp s σ b c = fineRows fp s σ b a := by
  induction c, hac using Nat.le_induction with
  | base => rfl
  | succ c hac ih =>
    rw [h (c + 1) (by omega) le_rfl, Nat.add_sub_cancel]
    exact ih fun k hk hk' => h k hk (by omega)

/-- **An unmarked piece has the row of its successor.** -/
theorem pieceRows_succ_eq {μ : PlaneNorm} {U : Set Plane} {s σ b : ℝ} {i : ℕ}
    (hi : i < N - 1) (hm : i ∉ markedSet p fp μ U s σ b) :
    pieceRows p fp s σ b i = pieceRows p fp s σ b (i + 1) := by
  have hc : cutVisit p i ≤ cutVisit p (i + 1) := (cutVisit_lt p (by omega)).le
  have hmono := lastFine_mono fp (show (cutVisit p i : ℝ) ≤ cutVisit p (i + 1) by exact_mod_cast hc)
  unfold pieceRows
  symm
  apply fineRows_eq_of_no_change fp hmono
  intro k hk hk'
  have hkM : k ≤ Mf := hk'.trans (lastFine_le fp _)
  by_contra hne
  apply hm
  simp only [markedSet, Finset.mem_filter]
  have hk1 : k - 1 + 1 = k := by omega
  refine ⟨mem_range.2 hi, Or.inl ⟨k - 1, mem_range.2 (by omega), by rw [hk1]; exact hne, ?_, ?_⟩⟩
  · rw [hk1]; exact lt_fineTime_of_lastFine_lt fp hkM hk
  · rw [hk1]
    calc fineTime fp k ≤ fineTime fp (lastFine fp (cutVisit p (i + 1))) := fineTime_mono fp hk'
      _ ≤ cutVisit p (i + 1) := fineTime_lastFine_le fp (Nat.cast_nonneg _)

/-- A fine interval meets the mark windows of at most three pieces. -/
theorem card_window_le (hϱK : 2 * ϱ < K) (j : Fin Mf) :
    ((range (N - 1)).filter fun i =>
      fp.time j.castSucc ≤ markTime p (i + 2) ∧ markTime p i ≤ fp.time j.succ).card ≤ 3 := by
  set S := (range (N - 1)).filter fun i =>
    fp.time j.castSucc ≤ markTime p (i + 2) ∧ markTime p i ≤ fp.time j.succ
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]; simp
  have hclose : ∀ i ∈ S, ∀ i' ∈ S, i' ≤ i + 2 := by
    intro i hi i' hi'
    by_contra hlt
    push Not at hlt
    obtain ⟨hir, hi1, _⟩ := mem_filter.1 hi
    obtain ⟨hi'r, _, hi'2⟩ := mem_filter.1 hi'
    have hi'N := mem_range.1 hi'r
    -- two consecutive marks inside one fine trace
    have h2 : markTime p (i + 2) = p.marks.time ⟨i + 2, by omega⟩ := by
      unfold markTime; congr 2; omega
    have h3 : markTime p (i + 3) = p.marks.time ⟨i + 3, by omega⟩ := by
      unfold markTime; congr 2; omega
    have hstep := p.marks.step ⟨i + 2, by omega⟩
    have hm23 : markTime p (i + 2) ≤ markTime p (i + 3) := markTime_mono p (by omega)
    have hm3i' : markTime p (i + 3) ≤ markTime p i' := markTime_mono p (by omega)
    have hb2 := fp.trace_ball j (markTime p (i + 2)) ⟨hi1, hm23.trans (hm3i'.trans hi'2)⟩
    have hb3 := fp.trace_ball j (markTime p (i + 3))
      ⟨hi1.trans hm23, hm3i'.trans hi'2⟩
    have hK : dist (Geometry.walkCoordinates φ n γ (markTime p (i + 3)))
        (Geometry.walkCoordinates φ n γ (markTime p (i + 2))) = K := by
      rw [h2, h3]
      have e1 : (⟨i + 2, by omega⟩ : Fin N).succ = ⟨i + 3, by omega⟩ := rfl
      have e2 : (⟨i + 2, by omega⟩ : Fin N).castSucc = ⟨i + 2, by omega⟩ := rfl
      rw [← e1, ← e2]; exact hstep
    have := dist_triangle_right (Geometry.walkCoordinates φ n γ (markTime p (i + 3)))
      (Geometry.walkCoordinates φ n γ (markTime p (i + 2)))
      (Geometry.walkCoordinates φ n γ (fp.time j.castSucc))
    linarith
  set a := S.min' hS
  have ha : a ∈ S := S.min'_mem hS
  have hsub : S ⊆ Icc a (a + 2) := fun i hi =>
    mem_Icc.2 ⟨S.min'_le i hi, hclose a ha i hi⟩
  calc S.card ≤ (Icc a (a + 2)).card := card_le_card hsub
    _ = 3 := by rw [Nat.card_Icc]; omega

theorem cutVisit_lt_of_lt {h h' : ℕ} (hh : h < h') (hN : h' < N) :
    cutVisit p h < cutVisit p h' := by
  induction h', hh using Nat.le_induction with
  | base => exact cutVisit_lt p hN
  | succ h' hle ih => exact (ih (by omega)).trans (cutVisit_lt p hN)

/-- Each row change marks at most one piece. -/
theorem card_change_window_le (k : ℕ) :
    ((range (N - 1)).filter fun i =>
      (cutVisit p i : ℝ) < fineTime fp k ∧ fineTime fp k ≤ cutVisit p (i + 1)).card ≤ 1 := by
  apply card_le_one.2
  intro i hi i' hi'
  obtain ⟨hir, hi1, hi2⟩ := mem_filter.1 hi
  obtain ⟨hi'r, hi'1, hi'2⟩ := mem_filter.1 hi'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hle : cutVisit p (i + 1) ≤ cutVisit p i' := by
      rcases Nat.eq_or_lt_of_le (show i + 1 ≤ i' by omega) with he | he
      · rw [he]
      · exact (cutVisit_lt_of_lt p he (by have := mem_range.1 hi'r; omega)).le
    have : (cutVisit p (i + 1) : ℝ) ≤ cutVisit p i' := by exact_mod_cast hle
    linarith
  · have hle : cutVisit p (i' + 1) ≤ cutVisit p i := by
      rcases Nat.eq_or_lt_of_le (show i' + 1 ≤ i by omega) with he | he
      · rw [he]
      · exact (cutVisit_lt_of_lt p he (by have := mem_range.1 hir; omega)).le
    have : (cutVisit p (i' + 1) : ℝ) ≤ cutVisit p i := by exact_mod_cast hle
    linarith

theorem cutVisit_mono : Monotone (cutVisit p) := by
  intro h h' hh
  rcases Nat.eq_or_lt_of_le hh with he | hlt
  · rw [he]
  by_cases hN : h' < N
  · exact (cutVisit_lt_of_lt p hlt hN).le
  · have : cutVisit p h' = γ.length := by simp only [cutVisit, hN, ↓reduceDIte]
    rw [this]; exact cutVisit_le_length p h

/-- **The marked count**: one piece per row change, three per bad
fine interval. -/
theorem card_markedSet_le {μ : PlaneNorm} {U : Set Plane} {s σ b : ℝ} (hϱK : 2 * ϱ < K) :
    (markedSet p fp μ U s σ b).card ≤
      ((range Mf).filter fun k => fineRows fp s σ b (k + 1) ≠ fineRows fp s σ b k).card +
        3 * (Finset.univ.filter (BadFine fp μ U)).card := by
  set Ch := (range Mf).filter fun k => fineRows fp s σ b (k + 1) ≠ fineRows fp s σ b k
  set Bd := Finset.univ.filter (BadFine fp μ U)
  have hsub : markedSet p fp μ U s σ b ⊆
      Ch.biUnion (fun k => (range (N - 1)).filter fun i =>
        (cutVisit p i : ℝ) < fineTime fp (k + 1) ∧ fineTime fp (k + 1) ≤ cutVisit p (i + 1)) ∪
      Bd.biUnion (fun j => (range (N - 1)).filter fun i =>
        fp.time j.castSucc ≤ markTime p (i + 2) ∧ markTime p i ≤ fp.time j.succ) := by
    intro i hi
    simp only [markedSet, Finset.mem_filter] at hi
    obtain ⟨hir, ⟨k, hk, hne, h1, h2⟩ | ⟨j, hj, h1, h2⟩⟩ := hi
    · exact mem_union_left _ (mem_biUnion.2 ⟨k, mem_filter.2 ⟨hk, hne⟩, mem_filter.2 ⟨hir, h1, h2⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩,
        mem_filter.2 ⟨hir, h1, h2⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · refine card_biUnion_le.trans ?_
    calc (∑ k ∈ Ch, ((range (N - 1)).filter fun i =>
          (cutVisit p i : ℝ) < fineTime fp (k + 1) ∧ fineTime fp (k + 1) ≤ cutVisit p (i + 1)).card)
        ≤ ∑ _k ∈ Ch, 1 := sum_le_sum fun k _ => card_change_window_le p fp (k + 1)
      _ = Ch.card := by simp
  · refine card_biUnion_le.trans ?_
    calc (∑ j ∈ Bd, ((range (N - 1)).filter fun i =>
          fp.time j.castSucc ≤ markTime p (i + 2) ∧ markTime p i ≤ fp.time j.succ).card)
        ≤ ∑ _j ∈ Bd, 3 := sum_le_sum fun j _ => card_window_le p fp hϱK j
      _ = 3 * Bd.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Row changes are paid by the hysteresis variation. -/
theorem card_changes_le (s σ b : ℝ) :
    (((range Mf).filter fun k => fineRows fp s σ b (k + 1) ≠ fineRows fp s σ b k).card : ℤ) ≤
      ∑ k ∈ range Mf, |fineRows fp s σ b (k + 1) - fineRows fp s σ b k| := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_le_sum
  intro k _
  split_ifs with h
  · have : fineRows fp s σ b (k + 1) - fineRows fp s σ b k ≠ 0 := sub_ne_zero.2 h
    simp only [Nat.cast_one]
    exact Int.one_le_abs this
  · exact abs_nonneg _

/-- **The piece-row variation** is at most the hysteresis variation. -/
theorem rowVariation_pieceRows_le (s σ b : ℝ) (m : ℕ) :
    (∑ i ∈ range m, |pieceRows p fp s σ b (i + 1) - pieceRows p fp s σ b i|) ≤
      ∑ k ∈ range Mf, |fineRows fp s σ b (k + 1) - fineRows fp s σ b k| := by
  have hmono : Monotone fun i => lastFine fp (cutVisit p i) := fun i i' h =>
    lastFine_mono fp (by exact_mod_cast cutVisit_mono p h)
  refine (variation_comp_mono_le (fineRows fp s σ b) hmono m).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have h1 := (mem_Ico.1 hk).2
    have h2 := lastFine_le fp (cutVisit p m)
    exact mem_range.2 (by omega)
  · intro k _ _; exact abs_nonneg _

/-- The transverse increments of the fine polygon are those of the fine increments. -/
theorem sum_fineTransverse_eq (s : ℝ) :
    (∑ k ∈ range Mf, |fineTransverse fp s (k + 1) - fineTransverse fp s k|) =
      ∑ j, |transverse s (φ (fineIncrement fp j))| := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => |fineTransverse fp s (k + 1) - fineTransverse fp s k|)]
  apply sum_congr rfl
  intro j _
  have e1 : fineTime fp ((j : ℕ) + 1) = fp.time j.succ := by
    unfold fineTime; congr 1; exact Fin.ext (by simp)
  have e0 : fineTime fp (j : ℕ) = fp.time j.castSucc := by
    unfold fineTime; congr 1; exact Fin.ext (by simp)
  unfold fineTransverse fineIncrement
  rw [ContinuousLinearEquiv.apply_symm_apply, transverse_sub, e1, e0]

/-- **Hysteresis variation from transverse variation.** -/
theorem fineRows_variation_le {s σ b : ℝ} (hσ : 0 < σ) (hb : σ / 2 < b) :
    σ * ((∑ k ∈ range Mf, |fineRows fp s σ b (k + 1) - fineRows fp s σ b k| : ℤ) : ℝ) ≤
      (1 + σ / (b - σ / 2)) * ((∑ j, |transverse s (φ (fineIncrement fp j))|) + σ / 2) := by
  have h := Geometry.hysteresis_variation_bound hσ hb (fineTransverse fp s) Mf
  rw [sum_fineTransverse_eq] at h
  push_cast
  exact h

/-- **Rows stay in the box.** -/
theorem abs_fineRows_le {s σ b : ℝ} (hs : 0 ≤ s) (hσ : 0 < σ) (hb : σ / 2 ≤ b) (hn : 0 < n)
    (k : ℕ) :
    (((fineRows fp s σ b k).natAbs : ℕ) : ℝ) ≤
      ((s + 1) * (Geometry.frameStepBound φ / n * γ.length) + b) / σ := by
  have herr := Geometry.hysteresisRows_error hσ hb (fineTransverse fp s) k
  have hnorm := Geometry.walkCoordinates_norm_le φ hn γ (fp.time_mem
    ⟨min k Mf, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hY := abs_transverse_le hs (Geometry.walkCoordinates φ n γ (fineTime fp k))
  rw [le_div_iff₀ hσ]
  have hcast : (((fineRows fp s σ b k).natAbs : ℕ) : ℝ) = |((fineRows fp s σ b k : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hcast]
  have h1 : σ * |((fineRows fp s σ b k : ℤ) : ℝ)| ≤ |fineTransverse fp s k| + b := by
    have := abs_sub_abs_le_abs_sub (σ * (fineRows fp s σ b k : ℝ)) (fineTransverse fp s k)
    rw [abs_sub_comm, abs_mul, abs_of_pos hσ] at this
    unfold fineRows at this ⊢
    linarith
  have h2 : |fineTransverse fp s k| ≤ (s + 1) * (Geometry.frameStepBound φ / n * γ.length) :=
    hY.trans (mul_le_mul_of_nonneg_left hnorm (by linarith))
  linarith

/-- **An unmarked piece moves forward**: all its fine intervals are
good, so the polygon calculation and a cut displacement of at least `K/2` force a
first-coordinate increase of at least `K/2 ≥ 1`. -/
theorem cutColumn_lt_of_not_marked {μ : PlaneNorm} {U : Set Plane} {s σ b κ : ℝ}
    (hκ : 0 ≤ κ) (hκ2 : κ ≤ 1 / 2) (hϱ : 0 ≤ ϱ) (hϱK : 12 * ϱ < K / 2) (hK2 : 2 ≤ K)
    (hH10 : H < K / 10) (hMf : 0 < Mf)
    (hU : ∀ x ∈ U, 0 ≤ (φ x) 0 ∧ |(φ x) 1| ≤ κ * (φ x) 0)
    {i : ℕ} (hi : i < N - 1) (hm : i ∉ markedSet p fp μ U s σ b) :
    cutColumn p i < cutColumn p (i + 1) := by
  have hiN : i + 1 < N := by omega
  have hci := cutVisit_cast p (show i < N by omega)
  have hcj := cutVisit_cast p hiN
  -- the piece lies between the marks `i` and `i + 2`
  have hmi : markTime p i ≤ cutVisit p i := by
    rw [hci]
    have h := (p.after ⟨i, by omega⟩).le
    unfold markTime
    convert h using 2
    exact Fin.ext (by simp; omega)
  have hmj : (cutVisit p (i + 1) : ℝ) ≤ markTime p (i + 2) := by
    rw [hcj]
    have h := p.before ⟨i + 1, hiN⟩
    unfold markTime
    convert h using 2
    exact Fin.ext (by simp; omega)
  -- every fine interval meeting the piece is good
  have hgood : ∀ j : Fin Mf, fp.time j.castSucc ≤ cutVisit p (i + 1) →
      (cutVisit p i : ℝ) ≤ fp.time j.succ →
      0 ≤ Geometry.walkCoordinates φ n γ (fp.time j.succ) 0 -
          Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 0 ∧
        |Geometry.walkCoordinates φ n γ (fp.time j.succ) 1 -
          Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 1| ≤
        κ * (Geometry.walkCoordinates φ n γ (fp.time j.succ) 0 -
          Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 0) := by
    intro j h1 h2
    have hnb : ¬ BadFine fp μ U j := by
      intro hbad
      apply hm
      simp only [markedSet, Finset.mem_filter]
      exact ⟨mem_range.2 hi, Or.inr ⟨j, hbad, h1.trans hmj, hmi.trans h2⟩⟩
    have hx : (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∈ U := by
      unfold BadFine at hnb; push Not at hnb; exact hnb
    obtain ⟨hx0, hx1⟩ := hU _ hx
    have hz : fineIncrement fp j = μ.1 (fineIncrement fp j) •
        ((μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j) := by
      by_cases h0 : μ.1 (fineIncrement fp j) = 0
      · have := μ.2 _ h0; rw [this]; simp
      · rw [smul_inv_smul₀ h0]
    have hφz : φ (fineIncrement fp j) = Geometry.walkCoordinates φ n γ (fp.time j.succ) -
        Geometry.walkCoordinates φ n γ (fp.time j.castSucc) := by
      unfold fineIncrement; rw [ContinuousLinearEquiv.apply_symm_apply]
    have hμ0 := apply_nonneg μ.1 (fineIncrement fp j)
    have e0 : Geometry.walkCoordinates φ n γ (fp.time j.succ) 0 -
        Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 0 =
        μ.1 (fineIncrement fp j) * (φ ((μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j)) 0 := by
      have := congrArg (fun v => v 0) hφz
      simp only [Pi.sub_apply] at this
      rw [← this]
      conv_lhs => rw [hz]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have e1 : Geometry.walkCoordinates φ n γ (fp.time j.succ) 1 -
        Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 1 =
        μ.1 (fineIncrement fp j) * (φ ((μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j)) 1 := by
      have := congrArg (fun v => v 1) hφz
      simp only [Pi.sub_apply] at this
      rw [← this]
      conv_lhs => rw [hz]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [e0, e1, abs_mul, abs_of_nonneg hμ0]
    exact ⟨mul_nonneg hμ0 hx0, by nlinarith⟩
  have hc0 : (0 : ℝ) ≤ cutVisit p i := Nat.cast_nonneg _
  have hcl : (cutVisit p (i + 1) : ℝ) ≤ γ.length := by exact_mod_cast cutVisit_le_length p _
  have hcc : (cutVisit p i : ℝ) ≤ cutVisit p (i + 1) := by
    exact_mod_cast (cutVisit_lt p hiN).le
  obtain ⟨hx, hy⟩ := fp.submotion hMf hκ hgood hc0 hcl le_rfl hcc le_rfl
  -- the cut displacement is at least `K / 2`
  have hdisp := p.displacement hH10 ⟨i, by omega⟩ ⟨i + 1, hiN⟩ rfl
  rw [← hci, ← hcj, dist_comm, dist_eq_norm, Geometry.fin_two_norm] at hdisp
  simp only [Pi.sub_apply] at hdisp
  have hfwd := Geometry.regular_piece_forward
    (x := Geometry.walkCoordinates φ n γ (cutVisit p (i + 1)) 0 -
      Geometry.walkCoordinates φ n γ (cutVisit p i) 0)
    (y := Geometry.walkCoordinates φ n γ (cutVisit p (i + 1)) 1 -
      Geometry.walkCoordinates φ n γ (cutVisit p i) 1)
    hκ hκ2 (by linarith : (0 : ℝ) ≤ 2 * ϱ)
    (by linarith : 6 * (2 * ϱ) < K / 2) (by linarith) (by linarith) hdisp.1
  unfold cutColumn
  have h1 : Geometry.walkCoordinates φ n γ (cutVisit p i) 0 + 1 / 2 + 1 ≤
      Geometry.walkCoordinates φ n γ (cutVisit p (i + 1)) 0 + 1 / 2 := by linarith
  have h2 := Int.floor_le_floor h1
  rw [Int.floor_add_one] at h2
  omega

end Marked

end AhlbergHoffman.Strict.R415.Recipes.Extraction
