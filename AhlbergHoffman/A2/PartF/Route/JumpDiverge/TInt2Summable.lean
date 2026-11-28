/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Recurrence

/-!
# Summable stationary observables vanish

The recurrence argument, used for both the forward and backward jumps.
Recurrence is applied to the countable family of absolute-value superlevel sets.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

/-- Summability along a finite measure preserving orbit forces every term to vanish a.e. -/
theorem ae_eq_zero_of_summable_orbit {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {T : α → α}
    (hT : AEMeasurable T ν) (hmap : Measure.map T ν = ν)
    {φ : α → ℝ} (hφ : AEMeasurable φ ν) :
    ∀ᵐ x ∂ν, Summable (fun n : ℕ => φ (T^[n] x)) → ∀ n : ℕ, φ (T^[n] x) = 0 := by
  have hreturns : ∀ᵐ x ∂ν, ∀ k : ℕ, 1 / (k + 1 : ℝ) ≤ ‖φ x‖ →
      ∃ᶠ n in atTop, 1 / (k + 1 : ℝ) ≤ ‖φ (T^[n] x)‖ := by
    apply ae_all_iff.2
    intro k
    exact ae_returns_of_map_eq hT hmap (nullMeasurableSet_le aemeasurable_const hφ.norm)
  have hzero : ∀ᵐ x ∂ν, Summable (fun n : ℕ => φ (T^[n] x)) → φ x = 0 := by
    filter_upwards [hreturns] with x hx hs
    by_contra hn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hn)
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hev : ∀ᶠ n in atTop, ‖φ (T^[n] x)‖ < 1 / (k + 1 : ℝ) :=
      (tendsto_order.1 hs.tendsto_atTop_zero.norm).2 _ (by simpa using hpos)
    obtain ⟨n, hn, hlt⟩ := ((hx k hk.le).and_eventually hev).exists
    exact (not_lt_of_ge hn) hlt
  have hmk : MeasurePreserving (hT.mk T) ν ν :=
    ⟨hT.measurable_mk, (Measure.map_congr hT.ae_eq_mk).symm.trans hmap⟩
  have hall : ∀ᵐ x ∂ν, ∀ n : ℕ,
      Summable (fun k : ℕ => φ (T^[k] (T^[n] x))) → φ (T^[n] x) = 0 := by
    apply ae_all_iff.2
    intro n
    filter_upwards [ae_iterate_eq_mk hT hmap, (hmk.iterate n).quasiMeasurePreserving.ae hzero]
      with x hx hz
    rw [hx n]
    exact hz
  filter_upwards [hall] with x hx hs n
  apply hx n
  have htail := (summable_nat_add_iff n).2 hs
  simpa only [Function.iterate_add_apply] using htail

end JumpDivergeAux

/-- Summability forces the forward jumps to vanish. -/
theorem Route.F549 (hF506 : Stmt.F506) (hF544 : Stmt.F544)
    (hF547 : Stmt.F547) (hF548 : Stmt.F548) (hF875 : Stmt.F875) : Stmt.F549 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY φ hφ
  obtain ⟨hfin, _, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  let := hfin
  let ψ : Config × Slope → ℝ := fun z => O.Bp z.2 z.1 (Y z.1 z.2 (-1)) 0 - O.Bm z.2 z.1 (Y z.1 z.2 (-1)) 0
  have hobs := hF875 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ ψ hφ (fun _ => rfl)
  have hsystem := hF547 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY
  have hrec := (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.1
  have hzero := JumpDivergeAux.ae_eq_zero_of_summable_orbit hsystem.2.1 hsystem.2.2.1 hobs.1
  have hcoc : ∀ᵐ z ∂Q₀, ∀ ρ : Slope,
      (z.1, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ φ (z.1, ρ) ∧ ∀ M : ℕ,
        O.Bp ρ z.1 0 (Y z.1 ρ (M : ℤ)) - O.Bm ρ z.1 0 (Y z.1 ρ (M : ℤ)) =
          ∑ m ∈ Finset.range M, φ ((siteShift Y)^[m] (z.1, ρ)) :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hac.ae_le (hF548 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY φ hφ))
  rw [ae_restrict_iff'₀ hrec] at hzero
  filter_upwards [hzero, hcoc] with z hz hcz hzmem hsum m
  have hterms := hz hzmem hsum
  apply sub_eq_zero.mp
  rw [(hcz z.2 hzmem).2 m]
  exact Finset.sum_eq_zero fun i _ => hterms i

/-- Summability forces the backward jumps to vanish. -/
theorem Route.F873 (hF506 : Stmt.F506) (hF544 : Stmt.F544)
    (hF547 : Stmt.F547) (hF872 : Stmt.F872) (hF875 : Stmt.F875) : Stmt.F873 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀ Y hY ψ hψ
  obtain ⟨hfin, _, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  let := hfin
  let φ : Config × Slope → ℝ := fun z => O.Bp z.2 z.1 0 (Y z.1 z.2 1) - O.Bm z.2 z.1 0 (Y z.1 z.2 1)
  have hobs := hF875 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY φ ψ (fun _ => rfl) hψ
  have hsystem := hF547 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hY
  have hrec := (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.1
  have hzero := JumpDivergeAux.ae_eq_zero_of_summable_orbit hsystem.2.2.2.1 hsystem.2.2.2.2 hobs.2
  have hcoc : ∀ᵐ z ∂Q₀, ∀ ρ : Slope,
      (z.1, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R →
      0 ≤ ψ (z.1, ρ) ∧ ∀ M : ℕ,
        O.Bp ρ z.1 (Y z.1 ρ (-(M : ℤ))) 0 - O.Bm ρ z.1 (Y z.1 ρ (-(M : ℤ))) 0 =
          ∑ m ∈ Finset.range M, ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] (z.1, ρ)) :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hac.ae_le (hF872 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY ψ hψ))
  rw [ae_restrict_iff'₀ hrec] at hzero
  filter_upwards [hzero, hcoc] with z hz hcz hzmem hsum m
  have hterms := hz hzmem hsum
  apply sub_eq_zero.mp
  rw [(hcz z.2 hzmem).2 m]
  exact Finset.sum_eq_zero fun i _ => hterms i
end AhlbergHoffman.A2.PartF
