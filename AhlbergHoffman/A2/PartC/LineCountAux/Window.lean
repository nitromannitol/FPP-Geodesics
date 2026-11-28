/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartC.LineCountAux

/-!
# Uniform midpoint input for the fixed line-window estimate
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartC

/-- The fixed-window intersection estimate assuming the uniform midpoint limit. -/
theorem tendsto_line_window_intersection_of_uniform (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (M : ℝ)
    (hC33 : Tendsto (fun R : ℕ => ⨆ (u : ℤ × ℤ) (v : ℤ × ℤ)
        (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |v.1| |v.2|)),
        P {ω | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support})
      atTop (𝓝 0)) :
    Tendsto (fun v : ℤ × ℤ => (∫⁻ ω, (({z : ℤ × ℤ | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧
        z ∈ p.support) ∧ (∃ t : ℝ, toPlane z = t • toPlane v) ∧
        |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}.encard : ℕ∞) : ℝ≥0∞) ∂P) /
        ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0) := by
  let visitSet : (ℤ × ℤ) → Config → Set (ℤ × ℤ) := fun v ω =>
    {z | (∃ p : grid.Walk 0 v, IsGeodesic ω p ∧ z ∈ p.support) ∧
      (∃ t : ℝ, toPlane z = t • toPlane v) ∧
      |(z.1 : ℝ)| ≤ M * ‖toPlane v‖ ∧ |(z.2 : ℝ)| ≤ M * ‖toPlane v‖}
  let expected : (ℤ × ℤ) → ℝ≥0∞ := fun v =>
    ∫⁻ ω, ((visitSet v ω).encard : ℕ∞) ∂P
  change Tendsto (fun v => expected v / ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with htop | htop
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have hden : Tendsto (fun v : ℤ × ℤ => ENNReal.ofReal ‖toPlane v‖) cofinite (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp Shape.tendsto_norm_toPlane_cofinite
  have hdenInv : Tendsto (fun v : ℤ × ℤ => (ENNReal.ofReal ‖toPlane v‖)⁻¹)
      cofinite (𝓝 0) := by simpa using (tendsto_inv_iff.2 hden)
  by_cases hMpos : 0 < M
  · let η : ℝ := ε.toReal / 16
    let ρ : ℝ := ε.toReal / (4 * (2 * M + 3))
    have hη : 0 < η := by dsimp [η]; positivity
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    let radius : (ℤ × ℤ) → ℕ := fun v => ⌊η * ‖toPlane v‖⌋₊
    let envelope : ℕ → ℝ≥0∞ := fun R => ⨆ u : ℤ × ℤ, ⨆ w : ℤ × ℤ,
      ⨆ (_ : (R : ℤ) ≤ min (max |u.1| |u.2|) (max |w.1| |w.2|)),
        P {ω | ∃ p : grid.Walk u w, IsGeodesic ω p ∧ (0 : ℤ × ℤ) ∈ p.support}
    have henvelope : Tendsto envelope atTop (𝓝 0) := by
      simpa [envelope] using hC33
    have hradius : Tendsto radius cofinite atTop := by
      rw [tendsto_atTop]
      intro n
      have hnorm := Shape.tendsto_norm_toPlane_cofinite.eventually
        (eventually_gt_atTop ((n : ℝ) / η))
      filter_upwards [hnorm] with v hv
      dsimp [radius]
      apply Nat.le_floor
      have hmul : (n : ℝ) < η * ‖toPlane v‖ := by
        calc
          (n : ℝ) < ‖toPlane v‖ * η := (div_lt_iff₀ hη).mp hv
          _ = η * ‖toPlane v‖ := by ring
      exact hmul.le
    have hs : Tendsto (fun v => envelope (radius v)) cofinite (𝓝 0) := henvelope.comp hradius
    have heventually := hs.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hρ))
    have hnormEventually := Shape.tendsto_norm_toPlane_cofinite.eventually
      (eventually_ge_atTop (max 1 (8 / ε.toReal)))
    filter_upwards [heventually, hnormEventually] with v hsmall hlarge
    have hvnorm : 0 < ‖toPlane v‖ := lt_of_lt_of_le (by positivity) hlarge
    have hv : v ≠ 0 := by
      intro hv
      subst v
      have : toPlane (0 : ℤ × ℤ) = 0 := Shape.toPlane_zero
      rw [this, norm_zero] at hvnorm
      exact (lt_irrefl 0) hvnorm
    have hM0 : 0 ≤ M := hMpos.le
    have hwindowSet (ω : Config) :
        visitSet v ω =
          {z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧ z ∈ lineWindowFinset M v} := by
      ext z
      simp [visitSet, geoVertexEvent, lineWindowFinset_mem hM0]
    have hI : expected v =
        ∫⁻ ω, ((({z : ℤ × ℤ | ω ∈ geoVertexEvent z 0 v ∧
          z ∈ lineWindowFinset M v}.encard : ℕ∞) : ℝ≥0∞)) ∂P := by
      dsimp [expected]
      apply lintegral_congr_ae
      exact ae_of_all _ fun ω => by simp only [hwindowSet ω]
    have hgood : ∀ z ∈ lineWindowFinset M v,
        ¬ min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) <
          (radius v : ℤ) → P (geoVertexEvent z 0 v) ≤ envelope (radius v) := by
      intro z hz hfar
      rw [measure_geoVertexEvent_eq_shifted P hP.ergodic.1 v z]
      apply le_iSup_of_le (-z)
      apply le_iSup_of_le (v - z)
      have hdist := le_of_not_gt hfar
      have hdist' : (radius v : ℤ) ≤
          min (max |(-z).1| |(-z).2|) (max |(v - z).1| |(v - z).2|) := by
        simpa [Prod.fst_sub, Prod.snd_sub, abs_neg] using hdist
      exact le_iSup_of_le hdist' (by rfl)
    have hcount := lintegral_lineWindow_geoSet_le P (M := M) (v := v)
      (radius v) (envelope (radius v)) hgood
    have hIle : expected v ≤
        (((lineWindowFinset M v).filter fun z =>
          min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) <
            (radius v : ℤ)).card : ℝ≥0∞) + (lineWindowFinset M v).card * envelope (radius v) :=
      hI.symm ▸ hcount
    have hfloor : (radius v : ℝ) ≤ η * ‖toPlane v‖ := by
      exact Nat.floor_le (mul_nonneg hη.le (norm_nonneg _))
    have hbadNat := card_lineWindow_near_endpoints_le hM0 hv (radius v)
    have hbadReal : (((lineWindowFinset M v).filter fun z =>
        min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) <
          (radius v : ℤ)).card : ℝ) ≤ 4 * η * ‖toPlane v‖ + 2 := by
      have hc : (((lineWindowFinset M v).filter fun z =>
          min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) <
            (radius v : ℤ)).card : ℝ) ≤ 4 * (radius v : ℝ) + 2 := by
        exact_mod_cast hbadNat
      linarith
    have hwindowNat := card_lineWindowFinset_le hM0 hv
    have hwindowReal : ((lineWindowFinset M v).card : ℝ) ≤
        2 * M * ‖toPlane v‖ + 3 := by
      have hc : ((lineWindowFinset M v).card : ℝ) ≤
          2 * (Nat.ceil (M * ‖toPlane v‖) : ℝ) + 1 := by exact_mod_cast hwindowNat
      have hceil : (Nat.ceil (M * ‖toPlane v‖) : ℝ) ≤ M * ‖toPlane v‖ + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hM0 (norm_nonneg (toPlane v)))).le
      nlinarith
    have hbadENN :
        (((lineWindowFinset M v).filter fun z =>
          min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) <
            (radius v : ℤ)).card : ℝ≥0∞) ≤
          ENNReal.ofReal (4 * η * ‖toPlane v‖ + 2) := by
      rw [← ENNReal.ofReal_natCast ((lineWindowFinset M v).filter fun z =>
        min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) < (radius v : ℤ)).card]
      exact ENNReal.ofReal_le_ofReal hbadReal
    have hwindowENN : ((lineWindowFinset M v).card : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * M * ‖toPlane v‖ + 3) := by
      rw [← ENNReal.ofReal_natCast (lineWindowFinset M v).card]
      exact ENNReal.ofReal_le_ofReal hwindowReal
    have htotal : expected v ≤ ENNReal.ofReal
        (4 * η * ‖toPlane v‖ + 2 + (2 * M * ‖toPlane v‖ + 3) * ρ) := by
      calc
        expected v ≤
            (((lineWindowFinset M v).filter fun z =>
              min (max |z.1| |z.2|) (max |(v - z).1| |(v - z).2|) <
                (radius v : ℤ)).card : ℝ≥0∞) +
              (lineWindowFinset M v).card * envelope (radius v) := hIle
        _ ≤ ENNReal.ofReal (4 * η * ‖toPlane v‖ + 2) +
              ENNReal.ofReal (2 * M * ‖toPlane v‖ + 3) * ENNReal.ofReal ρ := by
                gcongr
        _ = ENNReal.ofReal
              (4 * η * ‖toPlane v‖ + 2 + (2 * M * ‖toPlane v‖ + 3) * ρ) := by
                rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M * ‖toPlane v‖ + 3),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hreal :
        (4 * η * ‖toPlane v‖ + 2 + (2 * M * ‖toPlane v‖ + 3) * ρ) /
            ‖toPlane v‖ ≤ ε.toReal := by
      have hlarge1 : 1 ≤ ‖toPlane v‖ := (le_max_left _ _).trans hlarge
      have hlarge2 : 8 / ε.toReal ≤ ‖toPlane v‖ := (le_max_right _ _).trans hlarge
      have hinv : 2 / ‖toPlane v‖ ≤ ε.toReal / 4 := by
        rw [div_le_iff₀ hvnorm]
        have hmul : 8 ≤ ‖toPlane v‖ * ε.toReal := (div_le_iff₀ hεreal).mp hlarge2
        nlinarith [hmul]
      have hshape : (2 * M * ‖toPlane v‖ + 3) / ‖toPlane v‖ ≤ 2 * M + 3 := by
        rw [div_le_iff₀ hvnorm]
        nlinarith [hMpos.le, hlarge1]
      have hρbound : (2 * M + 3) * ρ = ε.toReal / 4 := by
        dsimp [ρ]
        field_simp
      have hratio :
          (4 * η * ‖toPlane v‖ + 2 + (2 * M * ‖toPlane v‖ + 3) * ρ) /
            ‖toPlane v‖ =
            4 * η + 2 / ‖toPlane v‖ +
              ((2 * M * ‖toPlane v‖ + 3) / ‖toPlane v‖) * ρ := by
        field_simp [hvnorm.ne']
      rw [hratio]
      have heta : 4 * η = ε.toReal / 4 := by dsimp [η]; ring
      rw [heta]
      calc
        ε.toReal / 4 + 2 / ‖toPlane v‖ +
            ((2 * M * ‖toPlane v‖ + 3) / ‖toPlane v‖) * ρ ≤
              ε.toReal / 4 + ε.toReal / 4 + (2 * M + 3) * ρ := by
                have hprod := mul_le_mul_of_nonneg_right hshape hρ.le
                linarith
        _ = 3 * ε.toReal / 4 := by rw [hρbound]; ring
        _ ≤ ε.toReal := by linarith
    have hfinal : expected v / ENNReal.ofReal ‖toPlane v‖ ≤ ε := by
      calc
        expected v / ENNReal.ofReal ‖toPlane v‖ ≤
            ENNReal.ofReal
              (4 * η * ‖toPlane v‖ + 2 + (2 * M * ‖toPlane v‖ + 3) * ρ) /
                ENNReal.ofReal ‖toPlane v‖ := ENNReal.div_le_div_right htotal _
        _ = ENNReal.ofReal
              ((4 * η * ‖toPlane v‖ + 2 + (2 * M * ‖toPlane v‖ + 3) * ρ) /
                ‖toPlane v‖) := (ENNReal.ofReal_div_of_pos hvnorm).symm
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal
        _ = ε := ENNReal.ofReal_toReal htop
    exact hfinal
  · have hMnonpos : M ≤ 0 := le_of_not_gt hMpos
    have hpoint (v : ℤ × ℤ) (ω : Config) :
        (((visitSet v ω).encard : ℕ∞) : ℝ≥0∞) ≤ 1 := by
      have hsubset : visitSet v ω ⊆ {(0 : ℤ × ℤ)} := by
        intro z hz
        have hz' := hz
        simp only [visitSet, Set.mem_ofPred_eq] at hz'
        rcases hz' with ⟨⟨p, hp, hmem⟩, ht, hx, hy⟩
        have hMN : M * ‖toPlane v‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hMnonpos (norm_nonneg _)
        have hz1 : z.1 = 0 := by
          have habs : |(z.1 : ℝ)| = 0 := le_antisymm (hx.trans hMN) (abs_nonneg _)
          exact_mod_cast (abs_eq_zero.mp habs)
        have hz2 : z.2 = 0 := by
          have habs : |(z.2 : ℝ)| = 0 := le_antisymm (hy.trans hMN) (abs_nonneg _)
          exact_mod_cast (abs_eq_zero.mp habs)
        exact Prod.ext hz1 hz2
      have henc : (visitSet v ω).encard ≤ ({(0 : ℤ × ℤ)} : Set (ℤ × ℤ)).encard :=
        Set.encard_mono hsubset
      have henc' : (visitSet v ω).encard ≤ 1 := by simpa using henc
      exact_mod_cast henc'
    have hIle (v : ℤ × ℤ) : expected v ≤ 1 := by
      dsimp [expected]
      calc
        ∫⁻ ω, ((visitSet v ω).encard : ℕ∞) ∂P ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P :=
          lintegral_mono fun ω => hpoint v ω
        _ = 1 := by simp
    filter_upwards [hdenInv.eventually (Iic_mem_nhds hε)] with v hsmall
    calc
      expected v / ENNReal.ofReal ‖toPlane v‖ ≤
          1 / ENNReal.ofReal ‖toPlane v‖ := ENNReal.div_le_div_right (hIle v) _
      _ = (ENNReal.ofReal ‖toPlane v‖)⁻¹ := one_div _
      _ ≤ ε := hsmall

end AhlbergHoffman.A2.PartC
