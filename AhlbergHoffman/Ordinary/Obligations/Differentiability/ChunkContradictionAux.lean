/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Chunk.Corner
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Strict.MI.BK.Config

/-!
# Disjoint witnesses exclude a corner, with atoms allowed

Source: Part I, Section 6 ((6.1), pieces, marked witnesses, itineraries, Borel-Cantelli, contradiction with the shape theorem).

The scale conditions `R413.ChunkHyp`, the pieces, the witness lists and the itinerary count of
`R413.Chunk` do not use that the edge law is atomless. The atomless hypothesis enters only through the
disjoint-witness inequality (6.1), which is here replaced by `Strict.BK.measure_disjPathEvent_le`
(finite families, atoms allowed). This file repeats the Borel--Cantelli step and the final
contradiction with the shape theorem with that replacement.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ChunkContradictionAux

open AhlbergHoffman.R413 AhlbergHoffman.Convex

variable {m₀ aL aR b : ℝ} {L s : ℕ} {η K : ℝ}

/-- **Probability of the bad-path event**, atoms allowed. If every block event has probability at most `q`,
the event has probability at most `196^N q^{⌊N/16⌋}`. -/
theorem measure_chunkEvent_le (H : ChunkHyp m₀ aL aR b L s η K) {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    {q : ℝ≥0∞} (hq : ∀ p, P (pathEvent (famBlock m₀ aL aR b L s η K p)) ≤ q) (N : ℕ) :
    P (chunkEvent m₀ aL aR b L s η N) ≤ 196 ^ N * q ^ (N / 16) := by
  classical
  have hcard : (Fintype.card {m : Fin (N / 16) → Fin (N + 1) // Monotone m} : ℝ≥0∞) ≤ 4 ^ N := by
    have h1 := card_monotone_le (N / 16) N
    have h2 := Nat.choose_le_two_pow (N + N / 16) (N / 16)
    have h3 : 2 ^ (N + N / 16) ≤ 4 ^ N := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans (h2.trans h3)
  calc P (chunkEvent m₀ aL aR b L s η N)
      ≤ P (⋃ d : Fin N → Fin 7 × Fin 7, ⋃ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
          disjPathEvent (fun j => famBlock m₀ aL aR b L s η K (pos d (m.1 j)))) :=
        measure_mono (chunkEvent_subset H N)
    _ ≤ ∑ d : Fin N → Fin 7 × Fin 7, ∑ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
          P (disjPathEvent (fun j => famBlock m₀ aL aR b L s η K (pos d (m.1 j)))) :=
        (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun d _ => measure_iUnion_fintype_le _ _)
    _ ≤ ∑ d : Fin N → Fin 7 × Fin 7, ∑ m : {m : Fin (N / 16) → Fin (N + 1) // Monotone m},
          q ^ (N / 16) := by
        refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun m _ => ?_
        refine (Strict.BK.measure_disjPathEvent_le hP _ fun j => finite_famBlock H.hb _).trans ?_
        calc ∏ j, P (pathEvent (famBlock m₀ aL aR b L s η K (pos d (m.1 j))))
            ≤ ∏ _j : Fin (N / 16), q := Finset.prod_le_prod fun j _ => hq _
          _ = q ^ (N / 16) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = 49 ^ N * Fintype.card {m : Fin (N / 16) → Fin (N + 1) // Monotone m} * q ^ (N / 16) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
          nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring
    _ ≤ 49 ^ N * 4 ^ N * q ^ (N / 16) := by gcongr
    _ = 196 ^ N * q ^ (N / 16) := by
        rw [← mul_pow]; norm_num

/-- **Borel--Cantelli**, atoms allowed: almost surely every sufficiently long simple path from `0`
has `H(P) ≥ Nηs/2`. -/
theorem ae_eventually_notMem_chunkEvent (H : ChunkHyp m₀ aL aR b L s η K) {P : Measure Config}
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    {q : ℝ≥0∞} (hq0 : q ≤ (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞))
    (hq : ∀ p, P (pathEvent (famBlock m₀ aL aR b L s η K p)) ≤ q) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ chunkEvent m₀ aL aR b L s η N := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top tsum_bound_ne_top
    (ENNReal.tsum_le_tsum fun N => ?_))
  refine (measure_chunkEvent_le H hP hq N).trans ?_
  calc (196 : ℝ≥0∞) ^ N * q ^ (N / 16)
      ≤ (196 : ℝ≥0∞) ^ N * (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞) ^ (N / 16) := by gcongr
    _ = (((196 : ℝ≥0) ^ N * ((1 / 392 : ℝ≥0) ^ 16) ^ (N / 16) : ℝ≥0) : ℝ≥0∞) := by
        push_cast; rfl
    _ ≤ _ := ENNReal.coe_le_coe.2 (bound_le_geom N)

/-- **The corner is excluded at one scale**, atoms allowed. Take one scale `s, L` satisfying the scale
conditions, and block events of probability at most `q ≤ 392^{-16}`. Then the shape theorem is
contradicted. -/
theorem false_of_chunkHyp {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {μ : PlaneNorm}
    (hμ : IsShapeNorm P μ) (H : ChunkHyp (μ.1 (dirVec b)) aL aR b L s η K) {q : ℝ≥0∞}
    (hq0 : q ≤ (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞))
    (hq : ∀ p, P (pathEvent (famBlock (μ.1 (dirVec b)) aL aR b L s η K p)) ≤ q) : False := by
  set m₀ := μ.1 (dirVec b) with hm₀
  set a := (aL + aR) / 2 with ha
  have hs1 : 1 ≤ s := by have := H.hs; omega
  have hBC := ae_eventually_notMem_chunkEvent H hP hq0 hq
  obtain ⟨ω, hω1, hω2⟩ := (hBC.and hμ).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω1
  set A : ℝ := η * s with hA
  have hApos : 0 < A := by have := H.hη; have := H.hs; positivity
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast H.hL
  set ε : ℝ := A / (16 * L) with hε
  have hεpos : 0 < ε := by positivity
  -- the shape theorem along `(t, ⌊bt⌋)`
  have hshape : ∀ᶠ t : ℕ in atTop, |(passageTime ω 0 (zt b t) : ℝ) - μ.1 (toPlane (zt b t))| /
      ‖toPlane (zt b t)‖ < ε := by
    have ht : Tendsto (zt b) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]; exact (zt_injective b).tendsto_cofinite
    exact (hω2.comp ht) (Iio_mem_nhds hεpos)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hshape
  set C₀ : ℝ := μ.1 e1 + 1 + |a| + ε with hC₀
  have hC₀pos : 0 ≤ C₀ := by have := apply_nonneg μ.1 e1; positivity
  set t : ℕ := t₀ + 1 + 2 * L * (N₀ + 1) + ⌈(16 * L * C₀ + 8 * A * L + A) / (2 * A)⌉₊ with htdef
  have ht1 : 1 ≤ t := by omega
  have htbig : (16 * L * C₀ + 8 * A * L + A) ≤ 2 * A * t := by
    have h1 := Nat.le_ceil ((16 * L * C₀ + 8 * A * L + A) / (2 * A))
    have h2 : (⌈(16 * L * C₀ + 8 * A * L + A) / (2 * A)⌉₊ : ℝ) ≤ t := by
      have h0 : (0 : ℝ) ≤ 2 * L * (N₀ + 1) := by positivity
      rw [htdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t₀]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  -- a near-geodesic simple path
  obtain ⟨z, n, hz, hsimp, hz0, hzn, hcost⟩ := exists_simple_seq ω (zt b t)
  set Nt := nFull b L s z n with hNt
  have hprog := fst_sub_lt (b := b) (L := L) (s := s) H.hb H.hL hs1 hz
  rw [hzn, hz0] at hprog
  simp only [zt, Prod.fst_zero, sub_zero] at hprog
  have hprogR : (t : ℝ) < 2 * L * (Nt + 1) := by exact_mod_cast hprog
  have hNtN₀ : N₀ ≤ Nt := by
    by_contra h
    push Not at h
    have : (Nt : ℝ) + 1 ≤ N₀ := by exact_mod_cast h
    have h2 : (2 * L * (N₀ + 1) : ℝ) ≤ t := by
      have h0 : (0 : ℝ) ≤ (⌈(16 * L * C₀ + 8 * A * L + A) / (2 * A)⌉₊ : ℝ) := Nat.cast_nonneg _
      rw [htdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t₀]
    nlinarith
  have hnot := hN₀ Nt hNtN₀
  have hdef : (Nt : ℝ) * A / 2 ≤ segDef ω (linZ m₀ a b) z 0 n := by
    by_contra h
    push Not at h
    exact hnot ⟨z, n, hz, hsimp, hz0, rfl, h⟩
  -- upper bound on the defect
  have hseg : segDef ω (linZ m₀ a b) z 0 n ≤ (passageTime ω 0 (zt b t) : ℝ) + 1 -
      linZ m₀ a b (zt b t) := by
    simp only [segDef, hzn, hz0]
    have : linZ m₀ a b 0 = 0 := by simp [linZ]
    rw [this]
    linarith
  have hsh := ht₀ t (by omega)
  have hnpos : 0 < ‖toPlane (zt b t)‖ := by
    refine norm_pos_iff.2 (Shape.toPlane_ne_zero fun h => ?_)
    have := congrArg Prod.fst h
    simp [zt] at this
    omega
  rw [div_lt_iff₀ hnpos] at hsh
  have hnorm := norm_toPlane_zt_le H.hb t
  have hmu := seminorm_toPlane_zt_le (b := b) μ.1 t
  have hlin := linZ_zt_ge (b := b) m₀ a t
  have hT : (passageTime ω 0 (zt b t) : ℝ) ≤ μ.1 (toPlane (zt b t)) + ε * (2 * t + 1) := by
    have := (abs_lt.1 hsh).2
    nlinarith
  -- combine
  have h2 : (Nt : ℝ) * A / 2 ≤ C₀ + 2 * ε * t := by
    have : ε * (2 * t + 1) = 2 * ε * t + ε := by ring
    linarith
  have h2' : 8 * L * Nt * A ≤ 16 * L * C₀ + 2 * A * t := by
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * L)
    have h4 : (16 * L : ℝ) * (2 * ε * t) = 2 * A * t := by
      rw [hε]; field_simp
    nlinarith
  have h1' : 4 * A * t < 8 * A * L * Nt + 8 * A * L := by
    have := mul_lt_mul_of_pos_left hprogR (by positivity : (0 : ℝ) < 4 * A)
    nlinarith
  nlinarith

end AhlbergHoffman.Ordinary.ChunkContradictionAux
