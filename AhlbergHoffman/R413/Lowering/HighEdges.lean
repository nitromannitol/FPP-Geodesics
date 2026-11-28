/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.WeightedBK.Quantile
public import AhlbergHoffman.R413.Chunk.Corner
public import AhlbergHoffman.Bridge.Law
public import AhlbergHoffman.Bridge.Shift

/-!
# Thresholds and high edges

* `exists_thresholds` (A1 case): for an atomless law there are thresholds
  `a_lo < b_hi` with `ν[0, a_lo] > 0`, `ν[0, b_hi] < p_c` and `ν(b_hi, ∞) > 0`.
* `measure_fewHighEvent_le`: there are `θ, C > 0` such that the probability that some
  simple path from `{x = 0, |r| ≤ 8s}` to the column `x = n` has fewer than `θ n` edges of weight
  above `b_hi` is at most `(16 s + 1) e^{-C n}`.

One could derive the second statement from the shape theorem for the bounded Bernoulli weights
`ξ_e = 1{t_e > b_hi}` (whose zero mass `ν[0, b_hi]` is below `p_c`). We use instead Kesten's
estimate for these weights (`AhlbergHoffman.Bridge.measure_exists_isPath_walkCost_lt_le`, from
FPP-variance, valid under `F{0} < p_c` with no moment condition), translated to every starting
point and combined with a union bound over the `16 s + 1` starting points. This gives the same
conclusion with an explicit exponential rate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.R413.WeightedBK

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-! ### Thresholds (5.1) -/

/-- **Thresholds for the lowering** (A1 case). -/
theorem exists_thresholds (hF : ∀ x, F {x} = 0) :
    ∃ aLo bHi : ℝ≥0, aLo < bHi ∧ 0 < F (Iic aLo) ∧
      F (Iic bHi) < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) ∧ 0 < F (Ioi bHi) := by
  have hpc := CurvatureVariance.bondCriticalProb_pos (m := 1) le_rfl
  set v : ℝ := min (CurvatureVariance.bondCriticalProb 1 / 2) (1 / 2) with hv
  have hv0 : 0 < v := lt_min (by linarith) (by norm_num)
  have hv1 : v < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hvpc : v < CurvatureVariance.bondCriticalProb 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hv1⟩
  have hmem' : v / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨tau F (v / 2), tau F v, tau_lt_tau hF hmem' hmem (by linarith), ?_, ?_, ?_⟩
  · rw [← ofReal_G, G_tau hF hmem']
    exact ENNReal.ofReal_pos.2 (by linarith)
  · rw [← ofReal_G, G_tau hF hmem]
    exact (ENNReal.ofReal_lt_ofReal_iff hpc).2 hvpc
  · rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_G, G_tau hF hmem]
    rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
    exact hv1

/-! ### The Bernoulli marking -/

/-- The indicator `1{t > b_hi}` as a weight. -/
noncomputable def mark (bHi t : ℝ≥0) : ℝ≥0 := if bHi < t then 1 else 0

/-- The marked configuration `ξ_e = 1{t_e > b_hi}`. -/
noncomputable def markConfig (bHi : ℝ≥0) (ω : Config) : Config := fun e => mark bHi (ω e)

theorem measurable_mark (bHi : ℝ≥0) : Measurable (mark bHi) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_markConfig (bHi : ℝ≥0) : Measurable (markConfig bHi) :=
  measurable_pi_iff.2 fun e => (measurable_mark bHi).comp (measurable_pi_apply e)

/-- The marks of i.i.d. weights are i.i.d. -/
theorem isIIDWeights_map_markConfig {P : Measure Config} (hP : IsIIDWeights P F) (bHi : ℝ≥0) :
    IsIIDWeights (P.map (markConfig bHi)) (F.map (mark bHi)) := by
  have hPeq : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hP.1 hP.2
  have hmap : P.map (markConfig bHi) = Measure.infinitePi fun _ : Edge => F.map (mark bHi) := by
    rw [hPeq]
    exact Measure.infinitePi_map_pi _ fun _ => measurable_mark bHi
  rw [hmap]
  refine ⟨iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id, fun e => ?_⟩
  exact ⟨(measurable_pi_apply e).aemeasurable, Measure.infinitePi_map_eval _ e⟩

omit [IsProbabilityMeasure F] in
theorem map_mark_zero (bHi : ℝ≥0) : F.map (mark bHi) {0} = F (Iic bHi) := by
  rw [Measure.map_apply (measurable_mark bHi) (measurableSet_singleton 0)]
  congr 1
  ext t
  simp [mark]

/-! ### Walks along vertex sequences -/

/-- The walk along a lattice path. -/
def walkOfSeq (z : ℕ → ℤ × ℤ) : (m : ℕ) → (∀ k < m, grid.Adj (z k) (z (k + 1))) →
    grid.Walk (z 0) (z m)
  | 0, _ => SimpleGraph.Walk.nil
  | m + 1, h => (walkOfSeq z m fun k hk => h k (by omega)).concat (h m (by omega))

theorem length_walkOfSeq (z : ℕ → ℤ × ℤ) (m : ℕ) (h : ∀ k < m, grid.Adj (z k) (z (k + 1))) :
    (walkOfSeq z m h).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [walkOfSeq, ih]

theorem support_walkOfSeq (z : ℕ → ℤ × ℤ) (m : ℕ) (h : ∀ k < m, grid.Adj (z k) (z (k + 1))) :
    (walkOfSeq z m h).support = (List.range (m + 1)).map z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walkOfSeq, SimpleGraph.Walk.support_concat, ih, List.range_succ (n := m + 1), List.map_append]
    simp

theorem isPath_walkOfSeq {z : ℕ → ℤ × ℤ} {m : ℕ} (h : ∀ k < m, grid.Adj (z k) (z (k + 1)))
    (hs : IsSimpleOn z m) : (walkOfSeq z m h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_walkOfSeq]
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  exact hs i (by omega) j (by omega) hij

theorem walkCost_walkOfSeq (ω : Config) (z : ℕ → ℤ × ℤ) (m : ℕ)
    (h : ∀ k < m, grid.Adj (z k) (z (k + 1))) :
    (walkCost ω (walkOfSeq z m h) : ℝ) = segCost ω z 0 m := by
  induction m with
  | zero => simp [walkOfSeq, walkCost, segCost]
  | succ m ih =>
    have e1 : walkCost ω (walkOfSeq z (m + 1) h) =
        walkCost ω (walkOfSeq z m fun k hk => h k (by omega)) +
          ω ⟨s(z m, z (m + 1)), h m (by omega)⟩ := by
      simp [walkOfSeq, walkCost, SimpleGraph.Walk.darts_concat, List.sum_append]
    rw [e1, NNReal.coe_add, ih, ← segCost_add (Nat.zero_le m) (Nat.le_succ m), segCost_succ,
      toEdge_dart]

/-! ### Kesten's estimate from every starting point -/

/-- Kesten's event: a long cheap self-avoiding path from `p`. -/
def kestenEvent (a : ℝ) (n : ℕ) (p : ℤ × ℤ) : Set Config :=
  {ω | ∃ (v : ℤ × ℤ) (γ : grid.Walk p v), γ.IsPath ∧ n ≤ γ.length ∧ (walkCost ω γ : ℝ) < a * n}

theorem kestenEvent_eq_preimage (a : ℝ) (n : ℕ) (p : ℤ × ℤ) :
    kestenEvent a n p = (fun ω : Config => ω ∘ edgeShift p) ⁻¹' kestenEvent a n 0 := by
  ext ω
  simp only [kestenEvent, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨v, γ, hγ, hn, hc⟩
    set γ' : grid.Walk (shiftIso p 0) (shiftIso p (v - p)) :=
      γ.copy (by simp [shiftIso_apply]) (by simp [shiftIso_apply])
    refine ⟨v - p, (walkEquivOfIso (shiftIso p) 0 (v - p)).symm γ', ?_, ?_, ?_⟩
    · rw [← isPath_walkEquivOfIso (shiftIso p), Equiv.apply_symm_apply,
        SimpleGraph.Walk.isPath_copy]
      exact hγ
    · rw [← length_walkEquivOfIso (shiftIso p), Equiv.apply_symm_apply,
        SimpleGraph.Walk.length_copy]
      exact hn
    · rw [walkCost_comp_edgeShift, Equiv.apply_symm_apply]
      have : walkCost ω γ' = walkCost ω γ := walkCost_copy ω γ _ _
      rw [this]
      exact hc
  · rintro ⟨v, γ, hγ, hn, hc⟩
    set γ' := walkEquivOfIso (shiftIso p) 0 v γ
    have h1 : shiftIso p 0 = p := by simp [shiftIso_apply]
    have h2 : shiftIso p v = v + p := rfl
    refine ⟨v + p, γ'.copy h1 h2, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_copy, isPath_walkEquivOfIso]
      exact hγ
    · rw [SimpleGraph.Walk.length_copy, length_walkEquivOfIso]
      exact hn
    · have : walkCost ω (γ'.copy h1 h2) = walkCost ω γ' := walkCost_copy ω γ' _ _
      rw [this, ← walkCost_comp_edgeShift]
      exact hc

theorem measure_kestenEvent_eq {P : Measure Config} (hP : IsIIDWeights P F) (a : ℝ) (n : ℕ)
    (p : ℤ × ℤ) : P (kestenEvent a n p) = P (kestenEvent a n 0) := by
  rw [kestenEvent_eq_preimage]
  have hmp := measurePreserving_edgeShift p hP
  have := hmp.measure_preimage_equiv (kestenEvent a n 0)
  simpa [coe_compEquiv] using this

/-! ### High edges (5.4) -/

theorem fst_le_length {z : ℕ → ℤ × ℤ} {m : ℕ} (hz : IsLPath z m) :
    (z m).1 - (z 0).1 ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun k hk => hz k (by omega)
    have h2 := step_fst_le (hz m (by omega))
    rw [abs_le] at h2
    push_cast
    linarith

/-- The event of few high edges: a simple path from `{x = 0, |y| ≤ 8s}` to the column `x = n`
along which fewer than `θ n` edges have weight above `b_hi`. -/
def fewHighEvent (bHi : ℝ≥0) (θ : ℝ) (s n : ℕ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (m : ℕ), IsLPath z m ∧ IsSimpleOn z m ∧ (z 0).1 = 0 ∧
    |(z 0).2| ≤ 8 * s ∧ (z m).1 = n ∧ segCost (markConfig bHi ω) z 0 m < θ * n}

/-- **Few high edges are unlikely**, with an exponential rate. -/
theorem measure_fewHighEvent_le {P : Measure Config} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) {bHi : ℝ≥0}
    (hb : F (Iic bHi) < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1)) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ s n : ℕ, 1 ≤ n →
      P (fewHighEvent bHi θ s n) ≤ (16 * s + 1) * ENNReal.ofReal (Real.exp (-(C * n))) := by
  have hF' : (F.map (mark bHi)) {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
    rw [map_mark_zero]; exact hb
  obtain ⟨a, C, ha, hC, hK⟩ := measure_exists_isPath_walkCost_lt_le (F.map (mark bHi)) hF'
  refine ⟨a, C, ha, hC, fun s n hn => ?_⟩
  set P' := P.map (markConfig bHi)
  have hP' := isIIDWeights_map_markConfig hP bHi
  have hK0 : P' (kestenEvent a n 0) ≤ ENNReal.ofReal (Real.exp (-(C * n))) := hK P' hP' n hn
  set J : Finset ℤ := Finset.Icc (-(8 * s : ℤ)) (8 * s)
  have hsub : fewHighEvent bHi a s n ⊆
      ⋃ j ∈ J, markConfig bHi ⁻¹' kestenEvent a n (0, j) := by
    rintro ω ⟨z, m, hz, hsimp, hx0, hy0, hxm, hcost⟩
    have hz' : ∀ k < m, grid.Adj (z k) (z (k + 1)) := hz
    refine mem_iUnion₂.2 ⟨(z 0).2, ?_, ?_⟩
    · rw [Finset.mem_Icc]; rw [abs_le] at hy0; exact hy0
    · have hz0 : z 0 = (0, (z 0).2) := Prod.ext hx0 rfl
      have hlen : n ≤ m := by
        have := fst_le_length hz
        rw [hxm, hx0] at this
        omega
      refine ⟨z m, (walkOfSeq z m hz').copy hz0 rfl, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_copy]; exact isPath_walkOfSeq hz' hsimp
      · rw [SimpleGraph.Walk.length_copy, length_walkOfSeq]; exact hlen
      · have : walkCost (markConfig bHi ω) ((walkOfSeq z m hz').copy hz0 rfl) =
            walkCost (markConfig bHi ω) (walkOfSeq z m hz') := walkCost_copy _ _ _ _
        rw [this, walkCost_walkOfSeq]
        exact hcost
  calc P (fewHighEvent bHi a s n)
      ≤ P (⋃ j ∈ J, markConfig bHi ⁻¹' kestenEvent a n (0, j)) := measure_mono hsub
    _ ≤ ∑ j ∈ J, P (markConfig bHi ⁻¹' kestenEvent a n (0, j)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ J, P' (kestenEvent a n (0, j)) := Finset.sum_le_sum fun j _ =>
        Measure.le_map_apply (measurable_markConfig bHi).aemeasurable _
    _ = ∑ _j ∈ J, P' (kestenEvent a n 0) := Finset.sum_congr rfl fun j _ =>
        measure_kestenEvent_eq hP' a n (0, j)
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal (Real.exp (-(C * n))) := Finset.sum_le_sum fun _ _ => hK0
    _ = (16 * s + 1) * ENNReal.ofReal (Real.exp (-(C * n))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp only [J, Int.card_Icc]
        have : (8 * (s : ℤ) + 1 - -(8 * s)).toNat = 16 * s + 1 := by omega
        rw [this]
        push_cast
        ring

end AhlbergHoffman.R413
