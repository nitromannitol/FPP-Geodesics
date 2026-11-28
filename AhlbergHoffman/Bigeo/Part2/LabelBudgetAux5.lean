/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux
public import AhlbergHoffman.Bigeo.Part2.LabelBudgetAux4

/-!
# Label budget helpers: the Fatou step

If the marks `T m` have probability `q` and almost surely `b m_N ≤ (w l + ε) N + C_ε` for all `ε > 0`, then
`b q / l ≤ w`.
-/

@[expose] public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace AhlbergHoffman.Bigeo.Part2.LabelBudget

theorem cnt_eq_sum (M : ℤ → Prop) [DecidablePred M] (N : ℕ) :
    (cnt M N : ℝ) = ∑ m ∈ range (N + 1), if M (m : ℤ) then (1 : ℝ) else 0 := by
  classical
  unfold cnt
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem fatou_step {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (T : ℤ → Set Ω') (hT : ∀ m, NullMeasurableSet (T m) P') (q : ℝ)
    (hq : ∀ m, (P' (T m)).toReal = q) (b w : ℝ) (l : ℕ) (hl : 1 ≤ l) (hb : 0 < b) (hw : 0 ≤ w)
    (h : ∀ᵐ ω ∂P', ∀ ε > 0, ∃ C : ℝ, ∀ N : ℕ,
      b * (cnt (fun m => ω ∈ T m) N : ℝ) ≤ (w * l + ε) * N + C) :
    b / l * q ≤ w := by
  classical
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  choose S hS1 hS2 hS3 using fun m => (hT m).exists_measurable_superset_ae_eq
  have hae : ∀ᵐ ω ∂P', ∀ m : ℤ, (ω ∈ S m ↔ ω ∈ T m) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [hS3 m] with ω hω
    exact (show (S m ω ↔ T m ω) from hω.to_iff)
  have hPS : ∀ m, P' (S m) = P' (T m) := fun m => measure_congr (hS3 m)
  have hqn : 0 ≤ q := by rw [← hq 0]; exact ENNReal.toReal_nonneg
  set c : ℕ → Ω' → ℝ := fun N ω =>
    ∑ m ∈ range (N + 1), if ω ∈ S m then (1 : ℝ) else 0 with hc
  have hcle : ∀ N ω, c N ω ≤ N + 1 := by
    intro N ω
    calc c N ω ≤ ∑ m ∈ range (N + 1), (1 : ℝ) := sum_le_sum fun m _ => by split_ifs <;> simp
      _ = N + 1 := by simp
  have hc0 : ∀ N ω, 0 ≤ c N ω := fun N ω => sum_nonneg fun m _ => by split_ifs <;> simp
  let f : ℕ → Ω' → ℝ≥0∞ := fun N ω => ENNReal.ofReal (c (N + 1) ω / (((N : ℝ) + 1) * l))
  have hfm : ∀ N, Measurable (f N) := by
    intro N
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.div_const (Finset.measurable_sum _ fun m _ => ?_) _
    exact Measurable.ite (hS2 _) measurable_const measurable_const
  have hbd : ∀ N, f N ≤ fun _ => ENNReal.ofReal (2 / l) := by
    intro N ω
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by positivity) hlpos]
    have := hcle (N + 1) ω
    push_cast at this
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith
  -- integral of f N
  have hint : ∀ N, ENNReal.ofReal (q / l) ≤ ∫⁻ ω, f N ω ∂P' := by
    intro N
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hcint : ∀ N, ∫⁻ ω, ENNReal.ofReal (c N ω) ∂P' = ENNReal.ofReal ((N + 1) * q) := by
      intro N
      have : ∀ ω, ENNReal.ofReal (c N ω) = ∑ m ∈ range (N + 1), (S m).indicator 1 ω := by
        intro ω
        rw [hc]; simp only
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by split_ifs <;> simp]
        refine sum_congr rfl fun m _ => ?_
        by_cases hm : ω ∈ S m <;> simp [hm]
      simp_rw [this]
      rw [lintegral_finsetSum (s := range (N + 1))
        (f := fun (m : ℕ) ω => (S (m : ℤ)).indicator (1 : Ω' → ℝ≥0∞) ω)
        fun m _ => (measurable_one.indicator (hS2 (m : ℤ)))]
      have : ∀ m ∈ range (N + 1), ∫⁻ ω, (S m).indicator 1 ω ∂P' = ENNReal.ofReal q := by
        intro m _
        rw [lintegral_indicator_one (hS2 m), hPS, ← hq m, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [sum_congr rfl this]
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_add (by positivity) zero_le_one]
      simp
    have e : ∀ ω, f N ω = ENNReal.ofReal (c (N + 1) ω) * ENNReal.ofReal (1 / (((N : ℝ) + 1) * l)) := by
      intro ω
      rw [← ENNReal.ofReal_mul (hc0 _ _)]
      show ENNReal.ofReal _ = _
      congr 1; rw [div_eq_mul_one_div]
    simp_rw [e]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hcint, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have : ((N : ℝ) + 1 + 1) * q * (1 / (((N : ℝ) + 1) * l)) = q / l * (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1)) := by
      field_simp
    rw [this]
    have : 1 ≤ (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1)) := by
      rw [le_div_iff₀ hN1]; linarith
    have : 0 ≤ q / l := by positivity
    nlinarith
  have hlim : ∀ᵐ ω ∂P', limsup (fun N => f N ω) atTop ≤ ENNReal.ofReal (w / b) := by
    filter_upwards [h, hae.mono fun ω hω => hω] with ω hω1 hω2
    refine limsup_ofReal_le (fun N => c (N + 1) ω / (((N : ℝ) + 1) * l)) (w / b) ?_ |>.trans' le_rfl
    intro δ hδ
    have hceq : ∀ N, c N ω = (cnt (fun m => ω ∈ T m) N : ℝ) := by
      intro N
      rw [cnt_eq_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [hω2 m]
    have := eventually_ratio_le b l w hb hlpos (fun N => c N ω) (fun ε hε => by
      obtain ⟨C, hC⟩ := hω1 ε hε
      exact ⟨C, fun N => by rw [hceq]; exact hC N⟩) δ hδ
    exact this
  have h1 := limsup_lintegral_le (μ := P') (fun _ => ENNReal.ofReal (2 / l)) hfm
    (fun N => Eventually.of_forall (hbd N)) (by simp)
  have h2 : ∫⁻ ω, limsup (fun N => f N ω) atTop ∂P' ≤ ENNReal.ofReal (w / b) :=
    (lintegral_mono_ae hlim).trans (by simp)
  have h3 : ENNReal.ofReal (q / l) ≤ limsup (fun N => ∫⁻ ω, f N ω ∂P') atTop :=
    le_limsup_of_le (by isBoundedDefault) (fun y hy => by
      obtain ⟨N, hN⟩ := hy.exists
      exact (hint N).trans hN)
  have h4 := (h3.trans h1).trans h2
  have hwb : 0 ≤ w / b := by positivity
  rw [ENNReal.ofReal_le_ofReal_iff hwb] at h4
  calc b / l * q = b * (q / l) := by ring
    _ ≤ b * (w / b) := by gcongr
    _ = w := by field_simp
end AhlbergHoffman.Bigeo.Part2.LabelBudget
