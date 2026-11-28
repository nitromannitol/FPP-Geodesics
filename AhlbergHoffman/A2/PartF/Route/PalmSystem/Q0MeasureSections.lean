/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.Bigeo.Part2.EdgeMultMeasAux

/-!
# Almost everywhere measurable cardinalities of Borel sections

Having at least `n` points is the projection of
the Borel set of injective `n`-tuples in a section. Lusin's theorem makes
these projections null measurable, including for infinite sections.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem aemeasurable_section_encard {β : Type*} [TopologicalSpace β] [PolishSpace β]
    [MeasurableSpace β] [BorelSpace β] (P : Measure Config) [SFinite P]
    {B : Set (Config × β)} (hB : MeasurableSet B) :
    AEMeasurable (fun ω => (({b | (ω, b) ∈ B}).encard : ℝ≥0∞)) P := by
  have hn (n : ℕ) : NullMeasurableSet {ω | (n : ℕ∞) ≤ {b | (ω, b) ∈ B}.encard} P := by
    let T : Set (Config × (Fin n → β)) :=
      {p | Function.Injective p.2 ∧ ∀ i, (p.1, p.2 i) ∈ B}
    have hT : MeasurableSet T := by
      have hi : MeasurableSet {p : Config × (Fin n → β) | Function.Injective p.2} := by
        simp only [Function.Injective, ofPred_forall]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
        by_cases hij : i = j
        · simp only [hij, implies_true, ofPred_true]
          exact MeasurableSet.univ
        · simp only [hij, imp_false]
          exact (measurableSet_eq_fun
            ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)).compl
      have hm : MeasurableSet {p : Config × (Fin n → β) | ∀ i, (p.1, p.2 i) ∈ B} := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i => hB.preimage
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
      exact hi.inter hm
    have heq : {ω | (n : ℕ∞) ≤ {b | (ω, b) ∈ B}.encard} = Prod.fst '' T := by
      ext ω
      simp only [mem_ofPred_eq, Bigeo.Part2.le_encard_iff_fin, mem_image,
        Prod.exists, T, exists_and_right, exists_eq_right]
    rw [heq]
    exact nullMeasurableSet_image_fst hT P
  exact (measurable_of_countable (fun k : ℕ∞ => (k : ℝ≥0∞))).comp_aemeasurable
    (Bigeo.Part2.aemeasurable_enat P hn)

end PalmSystemAux

theorem Route.F504 (hF503 : Stmt.F503) : Stmt.F504 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ F hF
  classical
  obtain ⟨Ω, hΩm, hΩae, hspace⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  let B := {z : Config × Slope | z.1 ∈ Ω ∧ z ∈ palmSpace μ C J t₀ (H₀ : ℝ)} ∩ F
  have hm := PalmSystemAux.aemeasurable_section_encard P (hspace.inter hF)
  apply hm.congr
  filter_upwards [hΩae] with ω hω
  change (({b | (ω, b) ∈ B}).encard : ℝ≥0∞) = _
  rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : Slope => (1 : ℝ≥0∞)),
    tsum_subtype _ (fun ρ : Slope => F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, ρ) *
      (heavyEventA μ C J t₀ (H₀ : ℝ) 0).indicator (fun _ => (1 : ℝ≥0∞)) ω)]
  apply tsum_congr
  intro ρ
  by_cases hρ : ρ ∈ heavyBigeoSlopes μ J t₀ ω 0
  · have hρJ := hρ.1
    by_cases hA : ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0
    · by_cases hFω : (ω, ρ) ∈ F
      · simp [B, palmSpace, hω, hρ, hρJ, hA, hFω]
      · simp [B, palmSpace, hω, hρ, hρJ, hA, hFω]
    · simp [B, palmSpace, hω, hρ, hA]
  · have hnot : ¬ (ω, ρ) ∈ B := by
      rintro ⟨⟨_, _, _, hh⟩, _⟩
      exact hρ hh
    simp [hρ, hnot]

end AhlbergHoffman.A2.PartF
