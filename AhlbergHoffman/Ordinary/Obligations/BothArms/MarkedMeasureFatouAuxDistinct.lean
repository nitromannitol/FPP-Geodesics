/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.BothArms.MarkedMeasureFatouAuxSelection
public import AhlbergHoffman.Ordinary.Obligations.BothArms.MarkedMeasureFatouAuxExcess
public import AhlbergHoffman.Ordinary.Obligations.BothArms.SameSlopeZeroExcess
public import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.NoLineOfSlope
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.Ordinary.MarkedMeasureFatouAux

theorem passExcess_shift (ω : Config) (v x b z : ℤ × ℤ) :
    passExcess (Shape.shift v ω) x b z = passExcess ω (x + v) (b + v) (z + v) := by
  simp only [passExcess, Shape.passageTime_shift]

theorem ae_no_division (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s)) :
    ∀ᵐ ω ∂P, ∀ t l : ℕ, ∀ s ∈ Icc lo hi,
      s = lo + (hi - lo) * (l : ℝ) / 2 ^ t →
      ¬ ∃ q : ℤ → ℤ × ℤ, IsBigeodesic ω q ∧ BusemannLinearTo ω (fun j : ℕ => q j) (φ s) := by
  have h : ∀ t l : ℕ, ∀ᵐ ω ∂P,
      lo + (hi - lo) * (l : ℝ) / 2 ^ t ∈ Icc lo hi →
      ¬ ∃ q : ℤ → ℤ × ℤ, IsBigeodesic ω q ∧
        BusemannLinearTo ω (fun j : ℕ => q j) (φ (lo + (hi - lo) * (l : ℝ) / 2 ^ t)) := by
    intro t l
    by_cases hs : lo + (hi - lo) * (l : ℝ) / 2 ^ t ∈ Icc lo hi
    · exact (ae_no_bigeodesic_of_busemannLinearTo P hP μ hμ _ (hφs _ hs)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [ae_all_iff.2 fun t => ae_all_iff.2 (h t)] with ω hω t l s hs he
  subst s
  exact hω t l hs

theorem ae_distinct_coefficients (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ)
    (hφs : ∀ s ∈ Icc lo hi, IsSupporting μ (φ s) ∧ 0 < φ s (!₂[0, 1]))
    (k : ℕ) (_hk : 0 < k) (δ : ℝ) (hδ : 0 < δ)
    (N : Set Config) (qs : Config → ℤ → ℤ × ℤ) (σ : Config → ℝ)
    (hθ : MeasurePreserving (Shape.shift ((k : ℤ), 0)) P P)
    (hqs : ∀ᵐ ω ∂P, ω ∈ N → Function.Injective (qs ω) ∧ IsBigeodesic ω (qs ω) ∧ qs ω 0 = 0 ∧
      σ ω ∈ Icc lo hi ∧ BusemannLinearTo ω (fun j : ℕ => qs ω j) (φ (σ ω)) ∧
      ∀ i : ℤ, (k : ℤ) ≤ i → ∀ n : ℕ, δ ≤ passExcess ω (i, 0) (qs ω (-(n : ℤ))) (qs ω n)) :
    ∀ᵐ ω ∂P, ∀ i j : ℕ, i < j → (Shape.shift ((k : ℤ), 0))^[i] ω ∈ N →
      (Shape.shift ((k : ℤ), 0))^[j] ω ∈ N →
      σ ((Shape.shift ((k : ℤ), 0))^[i] ω) ≠ σ ((Shape.shift ((k : ℤ), 0))^[j] ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, (Shape.shift ((k : ℤ), 0))^[i] ω ∈ N →
      Function.Injective (qs ((Shape.shift ((k : ℤ), 0))^[i] ω)) ∧
      IsBigeodesic ((Shape.shift ((k : ℤ), 0))^[i] ω) (qs ((Shape.shift ((k : ℤ), 0))^[i] ω)) ∧
      qs ((Shape.shift ((k : ℤ), 0))^[i] ω) 0 = 0 ∧
      σ ((Shape.shift ((k : ℤ), 0))^[i] ω) ∈ Icc lo hi ∧
      BusemannLinearTo ((Shape.shift ((k : ℤ), 0))^[i] ω)
        (fun j : ℕ => qs ((Shape.shift ((k : ℤ), 0))^[i] ω) j)
        (φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω))) ∧
      ∀ a : ℤ, (k : ℤ) ≤ a → ∀ n : ℕ, δ ≤ passExcess ((Shape.shift ((k : ℤ), 0))^[i] ω)
        (a, 0) (qs ((Shape.shift ((k : ℤ), 0))^[i] ω) (-(n : ℤ)))
        (qs ((Shape.shift ((k : ℤ), 0))^[i] ω) n) :=
    ae_all_iff.2 fun i => (hθ.iterate i).quasiMeasurePreserving.ae hqs
  filter_upwards [hall, ae_tendsto_passExcess_zero_of_forward_slope P hP μ hμ] with ω hω hz i j hij hi hj heq
  let v := fun i : ℕ => (((i : ℤ) * (k : ℤ), 0) : ℤ × ℤ)
  let Q := fun i : ℕ => qs ((Shape.shift ((k : ℤ), 0))^[i] ω)
  obtain ⟨hip, hib, hi0, his, hil, hid⟩ := hω i hi
  obtain ⟨hjp, hjb, hj0, _, hjl, _⟩ := hω j hj
  have hbi : IsBigeodesic ω (fun n => Q i n + v i) := by
    apply (Bigeo.Part1.isBigeodesic_envAct_iff ω (v i) (Q i)).1
    simpa only [Q, v, ← shift_iterate k i ω] using hib
  have hbj : IsBigeodesic ω (fun n => Q j n + v j) := by
    apply (Bigeo.Part1.isBigeodesic_envAct_iff ω (v j) (Q j)).1
    simpa only [Q, v, ← shift_iterate k j ω] using hjb
  have hli : BusemannLinearTo ω (fun n : ℕ => Q i n + v i) (φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω))) := by
    apply (Bigeo.Part1.busemannLinearTo_envAct_iff ω (v i) _ _).1
    simpa only [Q, v, ← shift_iterate k i ω] using hil
  have hlj : BusemannLinearTo ω (fun n : ℕ => Q j n + v j) (φ (σ ((Shape.shift ((k : ℤ), 0))^[i] ω))) := by
    rw [heq]
    apply (Bigeo.Part1.busemannLinearTo_envAct_iff ω (v j) _ _).1
    simpa only [Q, v, ← shift_iterate k j ω] using hjl
  have ht := hz _ _ (fun a b h => hip (add_right_cancel h)) hbi
    (fun a b h => hjp (add_right_cancel h)) hbj _ (hφs _ his).1 (hφs _ his).2 hli hlj (v j)
    (by exact ⟨0, by simp only [hj0, zero_add]⟩)
  have hk' : (k : ℤ) ≤ ((j : ℤ) - (i : ℤ)) * (k : ℤ) := by
    have hji : (1 : ℤ) ≤ (j : ℤ) - (i : ℤ) := by omega
    nlinarith
  have he : ∀ n : ℕ, δ ≤ passExcess ω (v j) (Q i (-(n : ℤ)) + v i) (Q i n + v i) := by
    intro n
    have hh : δ ≤ passExcess (Shape.shift (v i) ω) ((((j : ℤ) - (i : ℤ)) * (k : ℤ), 0))
        (Q i (-(n : ℤ))) (Q i n) := by
      simpa only [v, ← shift_iterate k i ω] using hid (((j : ℤ) - (i : ℤ)) * (k : ℤ)) hk' n
    rw [passExcess_shift] at hh
    have hv : ((((j : ℤ) - (i : ℤ)) * (k : ℤ), 0) : ℤ × ℤ) + v i = v j := by
      ext <;> simp [v, sub_mul]
    simpa only [hv] using hh
  exact (not_le_of_gt hδ) (ge_of_tendsto ht (Eventually.of_forall he))

end AhlbergHoffman.Ordinary.MarkedMeasureFatouAux
