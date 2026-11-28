/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Grid.Lemma8Det

/-!
# The covering of the deficient-path event

* `GP.lemma8_cover`: the deficient-path event is contained in the failure of the grid event, the
  failure of the hole requirement, or one of boundedly many translates of the fast-crossing event
  with coarse endpoint columns;
* `GP.measure_holeFail_le`: the hole requirement on a box fails with probability at most
  `(2X + 1)² 16 · 2^{-h}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Planar

namespace GP

variable {G : GP}

/-- The failure of the hole requirement on `{|x| ≤ XB, |r| ≤ RB}`. -/
def holeFail (G : GP) (XB RB : ℝ) : Set Config :=
  {ω | ∃ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB ∧ |rc G.b y| ≤ RB ∧ ¬ SmallAt (badSet G.M ω) G.h₀ y}

/-- The translate of the event (4.4) between coarse columns `c₁ l_J < c₂ l_J`. -/
def fastAt (G : GP) (J : ℕ) (a A' R' ε : ℝ) (c₁ c₂ : ℤ) : Set Config :=
  if c₁ < c₂ then (fun ω : Config => ω ∘ edgeShift (c₁ * G.l J, ⌊G.b * (c₁ * G.l J : ℤ)⌋)) ⁻¹'
    fastEvent G.m₀ a G.b A' R' (ε / 2) (2 ^ G.k) ((c₂ - c₁) * G.l J).toNat else ∅

/-- **The covering of the Lemma 8 event.** -/
theorem lemma8_cover {J : ℕ} {A R XB RB : ℝ} (H : G.EHyp J A R XB RB) (hm₀ : 0 < G.m₀)
    {aL aR ε A' R' : ℝ} (hε : 0 < ε)
    (hN1 : ∀ a, (a = aL ∨ a = aR) → (|G.m₀| + 2 * |a|) * (2 * G.h₀ + 1) * 2 +
      |a| * (2 * (2 * G.h₀ + 1)) + 2 * MChain.Etot G.ex J ((G.m + 2) / 4) ≤ ε * 2 ^ G.k / 2)
    (hN3 : ∀ a, (a = aL ∨ a = aR) → 2 * |a| * (R * 2 ^ G.k) ≤ G.m₀ * G.l J)
    (hΛ : 10 * (G.V J : ℝ) ≤ G.l J) (hA' : (2 * A + 4) * 2 ^ G.m ≤ A' * G.l J) (hA'0 : 0 ≤ A')
    (hR' : R * 2 ^ G.k + 23 * G.V J + 1 ≤ R' * 2 ^ G.k) {NC : ℕ}
    (hNC : (A + 1) * 2 ^ G.m ≤ NC * G.l J) :
    defEvent G.m₀ aL aR G.b A R ε (2 ^ G.m) (2 ^ G.k) ⊆
      {ω | ¬ G.gridGood J A R ω} ∪ G.holeFail XB RB ∪
        ⋃ c₁ ∈ Finset.Icc (-(NC : ℤ)) NC, ⋃ c₂ ∈ Finset.Icc (-(NC : ℤ)) NC,
          (G.fastAt J aR A' R' ε c₁ c₂ ∪ G.fastAt J aL A' R' ε c₁ c₂) := by
  intro ω hω
  by_cases hg : G.gridGood J A R ω
  swap; · exact Or.inl (Or.inl hg)
  by_cases hh : ω ∈ G.holeFail XB RB
  · exact Or.inl (Or.inr hh)
  right
  have hsm : ∀ y : ℤ × ℤ, |(y.1 : ℝ)| ≤ XB → |rc G.b y| ≤ RB → SmallAt (badSet G.M ω) G.h₀ y := by
    intro y h1 h2
    by_contra hns
    exact hh ⟨y, h1, h2, hns⟩
  obtain ⟨z, l, hz, hreg, hcost⟩ := hω
  have hreg' : ∀ k ≤ l, |((z k).1 : ℝ)| ≤ A * 2 ^ G.m ∧ |rc G.b (z k)| ≤ R * 2 ^ G.k := by
    intro k hk
    obtain ⟨a1, a2⟩ := hreg k hk
    push_cast at a1 a2
    exact ⟨a1, a2⟩
  have hlJ0 : (0 : ℝ) < G.l J := by exact_mod_cast l_pos (G := G) J
  have key : ∀ a, (a = aL ∨ a = aR) →
      segCost ω z 0 l < linZ G.m₀ a G.b (z l) - linZ G.m₀ a G.b (z 0) - ε * 2 ^ G.k →
      ∃ c₁ ∈ Finset.Icc (-(NC : ℤ)) NC, ∃ c₂ ∈ Finset.Icc (-(NC : ℤ)) NC,
        ω ∈ G.fastAt J a A' R' ε c₁ c₂ := by
    intro a ha hc
    obtain ⟨X₁, X₂, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hX₁, hX₂, hX12, hfast⟩ := lemma8_det H hg hsm hm₀
      (hN1 a ha) hε (hN3 a ha) hΛ hA' hA'0 hR' hz hreg' hc
    have hbound : ∀ c X : ℤ, X = G.l J * c → |(X : ℝ)| ≤ (A + 1) * 2 ^ G.m →
        c ∈ Finset.Icc (-(NC : ℤ)) NC := by
      intro c X hX hXb
      rw [hX] at hXb
      push_cast at hXb
      rw [abs_mul, abs_of_pos hlJ0] at hXb
      have h1 : |(c : ℝ)| * G.l J ≤ NC * G.l J := by linarith
      have h2 : |(c : ℝ)| ≤ NC := le_of_mul_le_mul_right h1 hlJ0
      rw [abs_le] at h2
      rw [Finset.mem_Icc]
      constructor
      · have : (-(NC : ℝ)) ≤ c := h2.1
        exact_mod_cast this
      · have : (c : ℝ) ≤ NC := h2.2
        exact_mod_cast this
    refine ⟨c₁, hbound c₁ X₁ hc₁ hX₁, c₂, hbound c₂ X₂ hc₂ hX₂, ?_⟩
    have hlt : c₁ < c₂ := by
      rw [hc₁, hc₂] at hX12
      have hl0 : (0 : ℤ) < G.l J := by exact_mod_cast l_pos (G := G) J
      nlinarith
    simp only [fastAt, ite_eq_left hlt]
    have e1 : (c₁ * G.l J : ℤ) = X₁ := by rw [hc₁]; ring
    have e2 : (c₂ - c₁) * (G.l J : ℤ) = X₂ - X₁ := by rw [hc₁, hc₂]; ring
    rw [mem_preimage, e1, e2]
    exact hfast
  push_cast at hcost
  rcases hcost with hc | hc
  · obtain ⟨c₁, h1, c₂, h2, hf⟩ := key aR (Or.inr rfl) hc
    exact mem_iUnion₂.2 ⟨c₁, h1, mem_iUnion₂.2 ⟨c₂, h2, Or.inl hf⟩⟩
  · obtain ⟨c₁, h1, c₂, h2, hf⟩ := key aL (Or.inl rfl) hc
    exact mem_iUnion₂.2 ⟨c₁, h1, mem_iUnion₂.2 ⟨c₂, h2, Or.inr hf⟩⟩

/-- The hole requirement on a box fails with probability at most `(2X + 1)² 16 · 2^{-h}`. -/
theorem measure_holeFail_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {θ₀ : ℝ≥0∞} (hN : NetOK F G.M θ₀) (hb : |G.b| ≤ 1) {XB RB : ℝ}
    {X : ℕ} (hX : XB + RB ≤ X) :
    P (G.holeFail XB RB) ≤ ((2 * X + 1) ^ 2 : ℕ) * (16 * (1 / 2) ^ G.h₀) := by
  set Q : Finset (ℤ × ℤ) := Finset.Icc (-(X : ℤ), -(X : ℤ)) ((X : ℤ), (X : ℤ)) with hQ
  have hsub : G.holeFail XB RB ⊆ ⋃ y ∈ Q, {ω : Config | ¬ SmallAt (badSet G.M ω) G.h₀ y} := by
    rintro ω ⟨y, h1, h2, h3⟩
    refine mem_iUnion₂.2 ⟨y, ?_, h3⟩
    have e : (y.2 : ℝ) = rc G.b y + G.b * y.1 := by simp only [rc]; ring
    have h4 : |(y.2 : ℝ)| ≤ X := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have : |G.b| * |(y.1 : ℝ)| ≤ 1 * XB := by gcongr
      linarith
    have h5 : |(y.1 : ℝ)| ≤ X := by
      have : (0 : ℝ) ≤ RB := (abs_nonneg _).trans h2
      linarith
    rw [abs_le] at h4 h5
    simp only [hQ, Finset.mem_Icc, Prod.le_def]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (-(X : ℝ)) ≤ y.1 := h5.1; exact_mod_cast this
    · have : (-(X : ℝ)) ≤ y.2 := h4.1; exact_mod_cast this
    · have : (y.1 : ℝ) ≤ X := h5.2; exact_mod_cast this
    · have : (y.2 : ℝ) ≤ X := h4.2; exact_mod_cast this
  have hcard : Q.card = (2 * X + 1) ^ 2 := by
    rw [hQ, Finset.Icc_prod_def, Finset.card_product, Int.card_Icc, sq]
    have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
    rw [this]
  calc P (G.holeFail XB RB) ≤ ∑ y ∈ Q, P {ω : Config | ¬ SmallAt (badSet G.M ω) G.h₀ y} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _y ∈ Q, 16 * (1 / 2 : ℝ≥0∞) ^ G.h₀ :=
        Finset.sum_le_sum fun y _ => hN.smallAt hP G.h₀ y
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

end GP

end AhlbergHoffman.R413
