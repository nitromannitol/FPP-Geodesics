/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionEvents
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Basic
/-!
# Divergence of first returns

Transfer recurrence through the invariant measurable
restriction, and exclude bounded return sites using finite slope multiplicity.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

/-- Adjacent bins from longer initial lists are contained in earlier containing bins. -/
theorem cutBins_antitone {μ : PlaneNorm} {J : Chart} {qs α β : ℕ → Slope} {ρ : Slope}
    (hc : ∀ j : ℕ, (∃ a < j + 2, ∃ b < j + 2, qs a = α j ∧ qs b = β j ∧
      Chart.r (α j) < Chart.r (β j) ∧ ∀ i < j + 2,
        ¬ (Chart.r (α j) < Chart.r (qs i) ∧ Chart.r (qs i) < Chart.r (β j))) ∧
      ρ ∈ J.openBin μ (α j) (β j)) :
    Antitone (fun j => J.openBin μ (α j) (β j)) := by
  intro k j hkj σ hσ
  obtain ⟨a, ha, b, hb, hqa, hqb, _, _⟩ := (hc k).1
  obtain ⟨_, _, _, _, _, _, _, hgap⟩ := (hc j).1
  have hα : Chart.r (α k) ≤ Chart.r (α j) := by
    by_contra h
    apply hgap a (by omega)
    rw [hqa]
    exact ⟨lt_of_not_ge h, (hc k).2.2.1.trans (hc j).2.2.2⟩
  have hβ : Chart.r (β j) ≤ Chart.r (β k) := by
    by_contra h
    apply hgap b (by omega)
    rw [hqb]
    exact ⟨(hc j).2.2.1.trans (hc k).2.2.2, lt_of_not_ge h⟩
  exact ⟨hσ.1, hα.trans_lt hσ.2.1, hσ.2.2.trans_le hβ⟩

/-- A decreasing sequence with singleton intersection eventually avoids a finite set
which omits that singleton. -/
theorem eventually_disjoint_of_finite {A : Type*} {I : ℕ → Set A} {a : A}
    (hI : Antitone I) (hint : (⋂ j, I j) = {a}) {s : Set A} (hs : s.Finite)
    (ha : a ∉ s) : ∀ᶠ j in atTop, Disjoint s (I j) := by
  have hex : ∀ b ∈ s, ∀ᶠ j in atTop, b ∉ I j := by
    intro b hb
    have hn : ¬ ∀ j, b ∈ I j := by
      intro hall
      have he : b = a := mem_singleton_iff.mp (hint ▸ mem_iInter.mpr hall)
      exact ha (he ▸ hb)
    obtain ⟨k, hk⟩ := not_forall.mp hn
    filter_upwards [eventually_ge_atTop k] with j hj
    exact fun h => hk (hI hj h)
  filter_upwards [hs.eventually_all.mpr hex] with j hj
  exact Set.disjoint_left.mpr fun b hb hbj => hj b hb hbj

/-- Recurrence for the original, almost surely covariant family. -/
theorem ae_exists_firstReturn_heavy (hF310 : Stmt.F310) (hF233 : Stmt.F233)
    (hF330 : Stmt.F330) (hF231 : Stmt.F231)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {t₀ δ₀ γ : ℝ} (hc : IsA2Constants P t₀ δ₀ γ)
    (Bfam : ℝ → Set Slope → Vertex → Set Config)
    (hBfam : ∀ H I y, Bfam H I y =
      {ω | ω ∈ heavyEventA μ C J t₀ H y ∧ (heavyBigeoSlopes μ J t₀ ω y ∩ I).Nonempty})
    (H : ℝ) (hH : 1 ≤ H) {α β : Slope} (hI : IsRationalBin μ Q J α β) :
    ∀ᵐ ω ∂P, ω ∈ Bfam H (J.openBin μ α β) 0 →
      ∃ y, IsFirstReturn H (Bfam H (J.openBin μ α β)) 0 ω y := by
  obtain ⟨B, hB, heq⟩ := exists_binEventFamily_ae_eq hF233 hF330
    P hP hμ hQ hC hJ hc hI hH (openBin_subset_int_of_homeomorph hF231 hJ hI)
  filter_upwards [heq, hF310 P hP hH hB] with ω heq hret hω
  have hmem : ∀ y, ω ∈ B y ↔ ω ∈ Bfam H (J.openBin μ α β) y := by
    intro y
    rw [hBfam]
    exact heq y
  obtain ⟨y, hy, _⟩ := hret 0 (TelescopingAux.zero_mem_horizLattice H) ((hmem 0).mpr hω)
  exact ⟨y, (isFirstReturn_congr hmem 0 y).mp hy⟩
end TwoSidedAux

/-- First returns escape every bounded horizontal interval on the right event. -/
theorem Route.F436 (hF435 : Stmt.F435) (hF310 : Stmt.F310) (hF342 : Stmt.F342)
    (hF233 : Stmt.F233) (hF330 : Stmt.F330) (hF231 : Stmt.F231) : Stmt.F436 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Bfam hBfam
    H₀ hH₀ α₀ β₀ hI qs hqs hq0 hq1
  have hret : ∀ᵐ ω ∂P, ∀ α ∈ Q, ∀ β ∈ Q, IsRationalBin μ Q J α β →
      ω ∈ Bfam (H₀ : ℝ) (J.openBin μ α β) 0 →
      ∃ y, IsFirstReturn (H₀ : ℝ) (Bfam (H₀ : ℝ) (J.openBin μ α β)) 0 ω y := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro α hα
    apply (ae_ball_iff hQ.2.1).mpr
    intro β hβ
    apply ae_all_iff.mpr
    intro hab
    exact TwoSidedAux.ae_exists_firstReturn_heavy hF310 hF233 hF330 hF231
      P hP hμ hQ hC hJ hc Bfam hBfam H₀ (by exact_mod_cast hH₀) hab
  filter_upwards [hret, (hF342 P hP hμ hQ hC hJ hc).2,
    hF435 P hP hμ hQ hJ hI qs hqs hq0 hq1] with ω hr hf hcuts
  intro ρ hA hsing hheavy hright α' β' hbin
  have hqmem : ∀ i, qs i ∈ Q ∩ J.closedBin μ α₀ β₀ := by
    intro i
    rw [← hqs]
    exact mem_range_self i
  have hρ : ρ ∈ bigeoSlopes ω 0 ∩ J.openBin μ α₀ β₀ := by
    rw [hsing]
    exact mem_singleton ρ
  have hint := (hcuts ρ (mem_iUnion.mpr ⟨0, hρ.1⟩) hρ.2).2 α' β' hbin
  have hanti := TwoSidedAux.cutBins_antitone hbin
  have hmem0 : ∀ j, ω ∈ Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j)) 0 := by
    intro j
    rw [hBfam]
    exact ⟨hA, ρ, hheavy, (hbin j).2⟩
  constructor
  · intro j
    obtain ⟨a, _, b, _, ha, hb, hab, _⟩ := (hbin j).1
    exact hr _ (ha ▸ (hqmem a).1) _ (hb ▸ (hqmem b).1)
      ⟨ha ▸ (hqmem a).1, ha ▸ (hqmem a).2.1,
        hb ▸ (hqmem b).1, hb ▸ (hqmem b).2.1, hab⟩ (hmem0 j)
  · intro y hy
    have hescape : ∀ z : Vertex, z ∈ horizLattice (H₀ : ℝ) → 0 < z.1 →
        ∀ᶠ j in atTop, ω ∉ Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j)) z := by
      intro z hz hzpos
      by_cases hAz : ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) z
      · have hn : ρ ∉ heavyBigeoSlopes μ J t₀ ω z := by
          intro h
          exact hright z ⟨by simpa only [sub_zero] using hz, hAz, h⟩ hzpos
        have hsf : (heavyBigeoSlopes μ J t₀ ω z).Finite :=
          (hf.1 z).subset fun σ hσ =>
            ⟨TwoSidedAux.heavyBigeoSlopes_subset_bigeoSlopes μ J t₀ ω z hσ, hσ.1⟩
        filter_upwards [TwoSidedAux.eventually_disjoint_of_finite hanti hint hsf hn] with j hj hmem
        rw [hBfam] at hmem
        obtain ⟨σ, hσ, hσI⟩ := hmem.2
        exact Set.disjoint_left.mp hj hσ hσI
      · exact Eventually.of_forall fun j h => hAz (by rw [hBfam] at h; exact h.1)
    apply tendsto_atTop.2
    intro b
    let S : Set Vertex := {z | z ∈ horizLattice (H₀ : ℝ) ∧ 0 < z.1 ∧ z.1 ≤ b}
    have hS : S.Finite := ((Set.finite_Icc (1 : ℤ) b).prod (finite_singleton (0 : ℤ))).subset (by
      intro z hz
      obtain ⟨k, hk⟩ := hz.1
      exact ⟨⟨by have := hz.2.1; omega, hz.2.2⟩, congrArg Prod.snd hk⟩)
    have hno : ∀ᶠ j in atTop, ∀ z ∈ S, ω ∉ Bfam (H₀ : ℝ) (J.openBin μ (α' j) (β' j)) z := by
      apply hS.eventually_all.mpr
      intro z hz
      exact hescape z hz.1 hz.2.1
    filter_upwards [hno] with j hj
    by_contra hn
    have hfirst := hy j
    exact hj (y j) ⟨hfirst.1, hfirst.2.1, by omega⟩ hfirst.2.2.1
end AhlbergHoffman.A2.PartF
