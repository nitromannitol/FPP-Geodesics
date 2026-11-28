/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.Infra.MassTransport

/-! # Measurable row pairs and their transported link charges -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- Consecutive retained sites in one cell. -/
def rowMoment_pair (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (ω : Config) (i j : ℤ) : Prop :=
  Ret ω i ∧ Ret ω j ∧ i < j ∧ D ω j = D ω i ∧
    ∀ l : ℤ, i < l → l < j → Ret ω l → D ω l ≠ D ω i

/-- The charge sent by a pair to an individual link. -/
noncomputable def rowMoment_charge (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (V : Config → ℤ → ℤ → ℤ → ℝ≥0∞) (ω : Config) (i j t : ℤ) : ℝ≥0∞ :=
  by
    classical
    exact if rowMoment_pair Ret D ω i j ∧ i ≤ t ∧ t < j then V ω i j t else 0

theorem rowMoment_pair_unique (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    {ω : Config} {i j i' j' t : ℤ}
    (h : rowMoment_pair Ret D ω i j) (h' : rowMoment_pair Ret D ω i' j')
    (hit : i ≤ t) (htj : t < j) (hit' : i' ≤ t) (htj' : t < j')
    (hc : D ω i = D ω i') : i = i' ∧ j = j' := by
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hh | hh | hh
    · exact False.elim (h.2.2.2.2 i' hh (lt_of_le_of_lt hit' htj) h'.1 hc.symm)
    · exact hh
    · exact False.elim (h'.2.2.2.2 i hh (lt_of_le_of_lt hit htj') h.1 hc)
  subst i'
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j j' with hh | hh | hh
  · exact False.elim (h'.2.2.2.2 j h.2.2.1 hh h.2.1 h.2.2.2.1)
  · exact hh
  · exact False.elim (h.2.2.2.2 j' h'.2.2.1 hh h'.2.1 h'.2.2.2.1)

theorem rowMoment_measurable_retained
    (d : Config → ℤ × ℤ → Plane) (hdm : ∀ z, Measurable fun ω => d ω z)
    (τ : ℤ × ℤ) (U : Set Plane) (hUm : MeasurableSet U)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ)) :
    ∀ i, MeasurableSet {ω | Ret ω i} := by
  intro i
  simp_rw [hRet]
  apply (measurableSet_isOccupied _).inter
  apply (hUm.preimage (hdm _)).inter
  rw [show (fun ω => ∀ l : ℤ, i < l → IsOccupied ω (l • τ) →
      d ω (l • τ) ≠ d ω (i • τ)) =
      ⋂ l : ℤ, {ω | i < l → IsOccupied ω (l • τ) →
        d ω (l • τ) ≠ d ω (i • τ)} by apply Set.ext; intro ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; rfl]
  apply MeasurableSet.iInter
  intro l
  by_cases hil : i < l
  · simp only [hil, true_implies]
    exact (measurableSet_isOccupied _).imp
      (measurableSet_eq_fun (hdm _) (hdm _)).compl
  · simp only [hil, false_implies]
    exact MeasurableSet.univ

theorem rowMoment_measurable_pair (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (hR : ∀ i, MeasurableSet {ω | Ret ω i}) (hD : ∀ i, Measurable fun ω => D ω i)
    (i j : ℤ) : MeasurableSet {ω | rowMoment_pair Ret D ω i j} := by
  unfold rowMoment_pair
  refine (hR i).inter ((hR j).inter ?_)
  by_cases hij : i < j
  · simp only [hij, true_and]
    apply (measurableSet_eq_fun (hD j) (hD i)).inter
    rw [show (fun ω => ∀ l : ℤ, i < l → l < j → Ret ω l → D ω l ≠ D ω i) =
        ⋂ l : ℤ, {ω | i < l → l < j → Ret ω l → D ω l ≠ D ω i} by apply Set.ext; intro ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; rfl]
    apply MeasurableSet.iInter
    intro l
    by_cases hil : i < l <;> by_cases hlj : l < j
    · simp only [hil, hlj, true_implies]
      exact (hR l).imp (measurableSet_eq_fun (hD l) (hD i)).compl
    all_goals simp [hil, hlj]
  · simp only [hij, false_and]
    exact MeasurableSet.empty

theorem rowMoment_measurable_charge (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (V : Config → ℤ → ℤ → ℤ → ℝ≥0∞)
    (hR : ∀ i, MeasurableSet {ω | Ret ω i}) (hD : ∀ i, Measurable fun ω => D ω i)
    (hV : ∀ i j t, Measurable fun ω => V ω i j t) (i j t : ℤ) :
    Measurable fun ω => rowMoment_charge Ret D V ω i j t := by
  classical
  unfold rowMoment_charge
  by_cases ht : i ≤ t ∧ t < j
  · simp only [ht, and_true]
    exact Measurable.ite (rowMoment_measurable_pair Ret D hR hD i j) (hV i j t)
      measurable_const
  · simp only [ht, and_false, ↓reduceIte]
    exact measurable_const

theorem rowMoment_retained_cov
    (d : Config → ℤ × ℤ → Plane) (τ : ℤ × ℤ) (U : Set Plane)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ))
    (ω : Config)
    (hdc : ∀ w z : ℤ × ℤ, IsOccupied ω (z + w) →
      d (latticeShift w ω) z = d ω (z + w)) (k i : ℤ) :
    Ret (latticeShift (k • τ) ω) i ↔ Ret ω (i + k) := by
  have ho : ∀ l : ℤ, IsOccupied (latticeShift (k • τ) ω) (l • τ) ↔
      IsOccupied ω ((l + k) • τ) := by
    intro l
    simpa only [add_zsmul] using (latticeShift_line_iff ω (k • τ)).2.2 (l • τ)
  have hd : ∀ l : ℤ, IsOccupied ω ((l + k) • τ) →
      d (latticeShift (k • τ) ω) (l • τ) = d ω ((l + k) • τ) := by
    intro l hl
    simpa only [add_zsmul] using hdc (k • τ) (l • τ) (by simpa only [add_zsmul] using hl)
  rw [hRet, hRet, ho]
  constructor
  · rintro ⟨hi, hu, hh⟩
    rw [hd i hi] at hu
    refine ⟨hi, hu, ?_⟩
    intro l hil hl he
    have hl' : IsOccupied ω (((l - k) + k) • τ) := by simpa using hl
    have hne := hh (l - k) (by omega) ((ho _).2 hl')
    rw [hd _ hl', hd i hi] at hne
    exact hne (by simpa using he)
  · rintro ⟨hi, hu, hh⟩
    refine ⟨hi, by rw [hd i hi]; exact hu, ?_⟩
    intro l hil hl
    have hl' := (ho l).1 hl
    rw [hd l hl', hd i hi]
    exact hh (l + k) (by omega) hl'

theorem rowMoment_pair_cov (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (ω ω' : Config) (k : ℤ)
    (hR : ∀ i, Ret ω' i ↔ Ret ω (i + k))
    (hD : ∀ i, Ret ω (i + k) → D ω' i = D ω (i + k)) (i j : ℤ) :
    rowMoment_pair Ret D ω' i j ↔ rowMoment_pair Ret D ω (i + k) (j + k) := by
  constructor
  · rintro ⟨hi, hj, hij, hc, hh⟩
    have hi' := (hR i).1 hi
    have hj' := (hR j).1 hj
    refine ⟨hi', hj', by omega, ?_, ?_⟩
    · rwa [hD i hi', hD j hj'] at hc
    · intro l hil hlj hl
      have hl' : Ret ω ((l - k) + k) := by simpa using hl
      have hne := hh (l - k) (by omega) (by omega) ((hR _).2 hl')
      rw [hD _ hl', hD i hi'] at hne
      simpa using hne
  · rintro ⟨hi, hj, hij, hc, hh⟩
    refine ⟨(hR i).2 hi, (hR j).2 hj, by omega, ?_, ?_⟩
    · rwa [hD i hi, hD j hj]
    · intro l hil hlj hl
      have hl' := (hR l).1 hl
      rw [hD l hl', hD i hi]
      exact hh (l + k) (by omega) (by omega) hl'

theorem rowMoment_charge_cov (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (V : Config → ℤ → ℤ → ℤ → ℝ≥0∞) (ω ω' : Config) (k : ℤ)
    (hR : ∀ i, Ret ω' i ↔ Ret ω (i + k))
    (hD : ∀ i, Ret ω (i + k) → D ω' i = D ω (i + k))
    (hV : ∀ i j t, rowMoment_pair Ret D ω (i + k) (j + k) →
      V ω' i j t = V ω (i + k) (j + k) (t + k)) (i j t : ℤ) :
    rowMoment_charge Ret D V ω' i j t =
      rowMoment_charge Ret D V ω (i + k) (j + k) (t + k) := by
  classical
  simp only [rowMoment_charge, rowMoment_pair_cov Ret D ω ω' k hR hD,
    add_le_add_iff_right, add_lt_add_iff_right]
  split_ifs with h
  · exact hV i j t h.1
  · rfl

theorem rowMoment_tsum_charge (Ret : Config → ℤ → Prop) (D : Config → ℤ → ℕ)
    (V : Config → ℤ → ℤ → ℤ → ℝ≥0∞) (ω : Config) (i j : ℤ) :
    ∑' t, rowMoment_charge Ret D V ω i j t =
      {j | rowMoment_pair Ret D ω i j}.indicator
        (fun j => ∑ t ∈ Finset.Ico i j, V ω i j t) j := by
  classical
  by_cases h : rowMoment_pair Ret D ω i j
  · simp only [rowMoment_charge, h, true_and, Set.indicator_of_mem, Set.mem_ofPred_eq]
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro t
    simp only [Set.indicator, Finset.mem_coe, Finset.mem_Ico]
  · simp [rowMoment_charge, h]

/-- Tonelli and stationarity need covariance only almost surely. -/
theorem rowMoment_massTransport {α : Type*} [MeasurableSpace α] (P : Measure α)
    (θ : ℤ → α → α) (hθ : ∀ z, MeasurePreserving (θ z) P P)
    (f : α → ℤ → ℤ → ℝ≥0∞) (hf : ∀ i t, Measurable fun ω => f ω i t)
    (hcov : ∀ z i t, ∀ᵐ ω ∂P, f (θ z ω) i t = f ω (i + z) (t + z)) :
    ∫⁻ ω, ∑' t, f ω 0 t ∂P = ∫⁻ ω, ∑' i, f ω i 0 ∂P := by
  rw [lintegral_tsum (fun t => (hf 0 t).aemeasurable),
    lintegral_tsum (fun i => (hf i 0).aemeasurable)]
  have h : ∀ i, ∫⁻ ω, f ω i 0 ∂P = ∫⁻ ω, f ω 0 (-i) ∂P := by
    intro i
    rw [← (hθ (-i)).lintegral_comp (hf i 0)]
    apply lintegral_congr_ae
    filter_upwards [hcov (-i) i 0] with ω hω
    simpa using hω
  simp_rw [h]
  exact ((Equiv.neg ℤ).tsum_eq (fun t => ∫⁻ ω, f ω 0 t ∂P)).symm

end AhlbergHoffman.A2.EndBoundary
