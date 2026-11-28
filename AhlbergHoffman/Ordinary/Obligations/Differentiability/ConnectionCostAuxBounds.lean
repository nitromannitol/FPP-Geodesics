/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Tail and moment bounds for the cost of the connecting routes

The ten raw weights are controlled by a union bound and the tail of the common law; the bypass costs of the
sites are controlled by their first moments and Markov's inequality.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.ConnectionCostAux

/-- A probability law on `ℝ≥0` has arbitrarily small tails far out. -/
theorem exists_nat_measure_Ioi_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → F (Ioi t) ≤ ε := by
  have hanti : Antitone fun n : ℕ => Ioi (n : ℝ≥0) := fun m n hmn =>
    Ioi_subset_Ioi (by exact_mod_cast hmn)
  have h := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, Ioi (n : ℝ≥0)) = ∅ := by
    ext t
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, hn⟩
  rw [hempty, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, fun t ht => (measure_mono (Ioi_subset_Ioi ht)).trans hn.le⟩

/-- If at most ten nonnegative weights add up to more than `w`, one of them exceeds `w / 10`; the probability is
at most `10` times the tail of the common law. -/
theorem measure_raw_le {P : Measure Config} {F : Measure ℝ≥0} (hP : IsIIDWeights P F) (w : ℕ)
    (Eraw : Finset Edge) (hE : Eraw.card ≤ 10) :
    P {ω : Config | (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)} ≤ 10 * F (Ioi ((w : ℝ≥0) / 10)) := by
  have hsub : {ω : Config | (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)} ⊆
      ⋃ e ∈ Eraw, {ω : Config | (w : ℝ≥0) / 10 < ω e} := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hcon hω
    have hle : ∑ e ∈ Eraw, (ω e : ℝ) ≤ ∑ e ∈ Eraw, (w : ℝ) / 10 :=
      Finset.sum_le_sum fun e he => by
        have := hcon e he
        have h2 : (ω e : ℝ) ≤ ((w : ℝ≥0) / 10 : ℝ≥0) := by exact_mod_cast this
        simpa using h2
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : (Eraw.card : ℝ) ≤ 10 := by exact_mod_cast hE
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    nlinarith
  calc P {ω : Config | (w : ℝ) < ∑ e ∈ Eraw, (ω e : ℝ)}
      ≤ P (⋃ e ∈ Eraw, {ω : Config | (w : ℝ≥0) / 10 < ω e}) := measure_mono hsub
    _ ≤ ∑ e ∈ Eraw, P {ω : Config | (w : ℝ≥0) / 10 < ω e} := measure_biUnion_finset_le _ _
    _ = ∑ e ∈ Eraw, F (Ioi ((w : ℝ≥0) / 10)) :=
        Finset.sum_congr rfl fun e _ => Shape.measure_lt_apply hP e _
    _ = Eraw.card * F (Ioi ((w : ℝ≥0) / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 10 * F (Ioi ((w : ℝ≥0) / 10)) := by
        gcongr
        exact_mod_cast hE

/-- The first moment of a list sum is at most the length times a common bound on the first moments. -/
theorem lintegral_list_sum_le {P : Measure Config} {ι : Type*} (l : List ι) (g : ι → Config → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (M : ℝ≥0∞) (hM : ∀ i, ∫⁻ ω, g i ω ∂P ≤ M) :
    ∫⁻ ω, (l.map fun i => g i ω).sum ∂P ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [lintegral_add_left (hg a), Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add ih (hM a)

/-- Casting a list sum of nonnegative reals to `ℝ≥0∞`. -/
theorem ofReal_list_sum {ι : Type*} (l : List ι) (f : ι → ℝ≥0) :
    ENNReal.ofReal ((l.map fun i => (f i : ℝ)).sum) = (l.map fun i => (f i : ℝ≥0∞)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (NNReal.coe_nonneg _)
      (List.sum_nonneg fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact NNReal.coe_nonneg _), ih, ENNReal.ofReal_coe_nnreal]

/-- The total horizontal bypass cost of a list of sites is measurable. -/
theorem measurable_hList_sum (l : List (ℤ × ℤ)) :
    Measurable fun ω : Config => (l.map fun y => (Shape.hCost ω y : ℝ≥0∞)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Shape.measurable_hCost a).coe_nnreal_ennreal.add ih

/-- The total vertical bypass cost of a list of sites is measurable. -/
theorem measurable_vList_sum (l : List (ℤ × ℤ)) :
    Measurable fun ω : Config => (l.map fun y => (Shape.vCost ω y : ℝ≥0∞)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Shape.measurable_vCost a).coe_nnreal_ennreal.add ih

/-- The first moment of the total bypass cost of two lists of sites. -/
theorem lintegral_detour_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (M : ℝ≥0∞)
    (hMh : ∫⁻ ω, (Shape.minCost4 Shape.hBypass ω : ℝ≥0∞) ∂P ≤ M)
    (hMv : ∫⁻ ω, (Shape.minCost4 Shape.vBypass ω : ℝ≥0∞) ∂P ≤ M) (Sh Sv : List (ℤ × ℤ)) :
    ∫⁻ ω, (Sh.map fun y => (Shape.hCost ω y : ℝ≥0∞)).sum +
      (Sv.map fun y => (Shape.vCost ω y : ℝ≥0∞)).sum ∂P ≤ ((Sh.length + Sv.length : ℕ) : ℝ≥0∞) * M := by
  have hh := lintegral_list_sum_le (P := P) Sh (fun y ω => (Shape.hCost ω y : ℝ≥0∞))
    (fun y => (Shape.measurable_hCost y).coe_nnreal_ennreal) M
    (fun y => (Shape.lintegral_hCost hP y).le.trans hMh)
  have hv := lintegral_list_sum_le (P := P) Sv (fun y ω => (Shape.vCost ω y : ℝ≥0∞))
    (fun y => (Shape.measurable_vCost y).coe_nnreal_ennreal) M
    (fun y => (Shape.lintegral_vCost hP y).le.trans hMv)
  rw [lintegral_add_left (measurable_hList_sum Sh), Nat.cast_add, add_mul]
  exact add_le_add hh hv

/-- Markov's inequality for the total bypass cost of two lists of sites. -/
theorem measure_detour_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (M K : ℝ≥0∞)
    (hMh : ∫⁻ ω, (Shape.minCost4 Shape.hBypass ω : ℝ≥0∞) ∂P ≤ M)
    (hMv : ∫⁻ ω, (Shape.minCost4 Shape.vBypass ω : ℝ≥0∞) ∂P ≤ M) (Sh Sv : List (ℤ × ℤ)) (c : ℝ)
    (hc : 0 < c) (hcK : ((Sh.length + Sv.length : ℕ) : ℝ≥0∞) * M ≤ ENNReal.ofReal c * K) :
    P {ω : Config | c < (Sh.map fun y => (Shape.hCost ω y : ℝ)).sum +
      (Sv.map fun y => (Shape.vCost ω y : ℝ)).sum} ≤ K := by
  have hmeas := (measurable_hList_sum Sh).add (measurable_vList_sum Sv)
  have hsub : {ω : Config | c < (Sh.map fun y => (Shape.hCost ω y : ℝ)).sum +
      (Sv.map fun y => (Shape.vCost ω y : ℝ)).sum} ⊆
      {ω : Config | ENNReal.ofReal c ≤ (Sh.map fun y => (Shape.hCost ω y : ℝ≥0∞)).sum +
        (Sv.map fun y => (Shape.vCost ω y : ℝ≥0∞)).sum} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have hnn : ∀ (f : ℤ × ℤ → ℝ≥0) (l : List (ℤ × ℤ)), 0 ≤ (l.map fun i => (f i : ℝ)).sum :=
      fun f l => List.sum_nonneg fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact NNReal.coe_nonneg _
    rw [← ofReal_list_sum, ← ofReal_list_sum, ← ENNReal.ofReal_add (hnn _ _) (hnn _ _)]
    exact ENNReal.ofReal_le_ofReal hω.le
  have hmarkov := mul_meas_ge_le_lintegral (μ := P) hmeas (ENNReal.ofReal c)
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hle : ENNReal.ofReal c * P {ω : Config | ENNReal.ofReal c ≤
      (Sh.map fun y => (Shape.hCost ω y : ℝ≥0∞)).sum +
        (Sv.map fun y => (Shape.vCost ω y : ℝ≥0∞)).sum} ≤ ENNReal.ofReal c * K :=
    hmarkov.trans ((lintegral_detour_le hP M hMh hMv Sh Sv).trans hcK)
  exact (measure_mono hsub).trans ((ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 hle)

end AhlbergHoffman.Ordinary.ConnectionCostAux
