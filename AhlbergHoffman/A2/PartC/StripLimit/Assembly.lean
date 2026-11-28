/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.AssemblyCounting

/-! # The stationary strip limit is empty or a single bigeodesic -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Classical

namespace AhlbergHoffman.A2.PartC.StripLimit

/-- The union of the vertex ranges of the active lines. -/
def lineUnion {Ω : Type*} (A : Ω → Set ℤ) (Γ : Ω → ℤ → ℤ → ℤ × ℤ)
    (w : Ω) : Set (ℤ × ℤ) := ⋃ i ∈ A w, range (Γ w i)

theorem mem_lineUnion {Ω : Type*} {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    {w : Ω} {x : ℤ × ℤ} : x ∈ lineUnion A Γ w ↔ ∃ i ∈ A w, ∃ n, Γ w i n = x := by
  simp only [lineUnion, mem_iUnion, mem_range, exists_prop]

theorem measurableSet_lineUnion {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    (hA : ∀ i, MeasurableSet {w | i ∈ A w})
    (hΓ : ∀ i n, Measurable fun w => Γ w i n) (x : ℤ × ℤ) :
    MeasurableSet {w | x ∈ lineUnion A Γ w} := by
  simp only [mem_lineUnion, ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  apply (hA i).inter
  change MeasurableSet {w | ∃ n, Γ w i n = x}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (hΓ i n) measurable_const

theorem lineUnion_shift {Ω : Type*} {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    {σ : Ω → Ω} {η : ℤ × ℤ}
    (hA : ∀ w i, i ∈ A (σ w) ↔ i + 1 ∈ A w)
    (hΓ : ∀ w i n, Γ (σ w) i n = Γ w (i + 1) n - η) (w : Ω) (x : ℤ × ℤ) :
    x ∈ lineUnion A Γ (σ w) ↔ x + η ∈ lineUnion A Γ w := by
  simp only [mem_lineUnion]
  constructor
  · rintro ⟨i, hi, n, hn⟩
    refine ⟨i + 1, (hA w i).mp hi, n, ?_⟩
    rw [hΓ w i n] at hn
    exact sub_eq_iff_eq_add.mp hn
  · rintro ⟨i, hi, n, hn⟩
    refine ⟨i - 1, (hA w (i - 1)).mpr (by simpa only [sub_add_cancel] using hi), n, ?_⟩
    rw [hΓ, sub_add_cancel, hn, add_sub_cancel_right]

theorem ae_single_lineUnion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Config} [IsProbabilityMeasure P]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {σ : Ω → Ω}
    (hσ : MeasurePreserving σ Q Q) {π : Ω → Config} (hπ : MeasurePreserving π Q P)
    {η : ℤ × ℤ} (hη : η ≠ 0) {H : Ω → SimpleGraph (ℤ × ℤ)}
    {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    (hAm : ∀ i, MeasurableSet {w | i ∈ A w})
    (hΓm : ∀ i n, Measurable fun w => Γ w i n)
    (hAcov : ∀ w i, i ∈ A (σ w) ↔ i + 1 ∈ A w)
    (hΓcov : ∀ w i n, Γ (σ w) i n = Γ w (i + 1) n - η)
    (hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w))
    (hgrid : ∀ᵐ w ∂Q, ∀ x y, (H w).Adj x y → grid.Adj x y)
    (hdegree : ∀ᵐ w ∂Q, ∀ x, ((H w).neighborSet x).ncard < 3)
    (hΓ : ∀ᵐ w ∂Q, ∀ i ∈ A w, IsBigeodesic (π w) (Γ w i) ∧ Γ w i 0 = i • η ∧
      ∀ n, (H w).Adj (Γ w i n) (Γ w i (n + 1)))
    (horder : ∀ᵐ w ∂Q, ∀ i ∈ A w, ∀ j ∈ A w, ∀ l ∈ A w, i < j → j < l →
      ∀ z ∈ range (Γ w i), z ∈ range (Γ w l) → z ∈ range (Γ w j))
    (hpack : ∀ n, Measurable fun ω => rayPacking ω n)
    (hsub : Tendsto (fun n : ℕ => (∫ ω, (rayPacking ω n : ℝ) ∂P) / n) atTop (𝓝 0)) :
    ∀ᵐ w ∂Q, lineUnion A Γ w = ∅ ∨
      ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic (π w) ℓ ∧ lineUnion A Γ w = range ℓ := by
  let M : ℕ := max η.1.natAbs η.2.natAbs
  have hM : 0 < M := by
    by_contra h
    have hzero : η.1 = 0 ∧ η.2 = 0 := by
      have h1 : η.1.natAbs ≤ M := le_max_left _ _
      have h2 : η.2.natAbs ≤ M := le_max_right _ _
      exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega)⟩
    exact hη (Prod.ext hzero.1 hzero.2)
  have hmeet : ∀ᵐ w ∂Q, ∀ i ∈ A w, ∀ j ∈ A w, ∀ z ∈ range (Γ w i),
      z ∈ range (Γ w j) → range (Γ w i) = range (Γ w j) := by
    filter_upwards [hmetric, hgrid, hdegree, hΓ] with w hω hg hd hΓw i hi j hj z hzi hzj
    exact range_eq_of_meeting hg hd
      (Glue.isLine_planar hω.1 (hΓw i hi).1).injective
      (Glue.isLine_planar hω.1 (hΓw j hj).1).injective
      (hΓw i hi).2.2 (hΓw j hj).2.2 hzi hzj
  have hcount (n : ℕ) : ∀ᵐ w ∂Q,
      ((Finset.range (n + 1)).filter fun j : ℕ => w ∈ marked A Γ (j : ℤ)).card ≤
        rayPacking (π w) (n * M) := by
    filter_upwards [hmetric, hΓ, hmeet] with w hω hΓw hmeetw
    let T := (Finset.range (n + 1)).filter fun j : ℕ => w ∈ marked A Γ (j : ℤ)
    let e : Fin T.card ≃ T := T.equivFin.symm
    let g : Fin T.card → ℕ → ℤ × ℤ := fun i k => Γ w ((e i).val : ℤ) (k : ℤ)
    have hi (i : Fin T.card) : w ∈ marked A Γ ((e i).val : ℤ) :=
      (Finset.mem_filter.mp (e i).property).2
    apply le_rayPacking g
    · intro i
      have hline := hΓw _ (hi i).1
      refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
      · simpa only [g, zero_add] using hline.1 0
      · intro a b hab
        have hab' : (a : ℤ) = (b : ℤ) := (Glue.isLine_planar hω.1 hline.1).injective hab
        exact_mod_cast hab'
      · have hj : (e i).val ≤ n := by
          have := (Finset.mem_filter.mp (e i).property).1
          simp only [Finset.mem_range] at this
          omega
        change max |(Γ w ((e i).val : ℤ) 0).1| |(Γ w ((e i).val : ℤ) 0).2| ≤ _
        rw [hline.2.1]
        apply max_le
        · change |(((e i).val : ℤ) * η.1)| ≤ (n * M : ℕ)
          rw [← Int.natCast_natAbs]
          exact_mod_cast (show (((e i).val : ℤ) * η.1).natAbs ≤ n * M by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul hj (le_max_left _ _))
        · change |(((e i).val : ℤ) * η.2)| ≤ (n * M : ℕ)
          rw [← Int.natCast_natAbs]
          exact_mod_cast (show (((e i).val : ℤ) * η.2).natAbs ≤ n * M by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul hj (le_max_right _ _))
    · intro i j hij
      apply Set.disjoint_left.2
      rintro z ⟨a, ha⟩ ⟨b, hb⟩
      have heq := hmeetw _ (hi i).1 _ (hi j).1 z ⟨(a : ℤ), ha⟩ ⟨(b : ℤ), hb⟩
      apply marked_ranges_ne (hi i) (hi j) (fun he => hij ?_) heq
      apply e.injective
      apply Subtype.ext
      exact_mod_cast he
  have hnomark := ae_no_marks_of_card_le hσ hπ (measurableSet_marked hAm hΓm)
    (marked_shift hAcov hΓcov) hM hpack hsub hcount
  filter_upwards [hΓ, horder, hmeet, hnomark] with w hΓw how hm hn
  have heq : ∀ i ∈ A w, ∀ j ∈ A w, range (Γ w i) = range (Γ w j) := by
    apply ranges_eq_of_no_marks (w := w) _ hn
    intro i hi j hj l hl hij hjl hil
    have hz : Γ w i 0 ∈ range (Γ w l) := hil ▸ (mem_range_self 0)
    exact hm i hi j hj _ (mem_range_self 0) (how i hi j hj l hl hij hjl _ (mem_range_self 0) hz)
  by_cases hA : (A w).Nonempty
  · obtain ⟨i, hi⟩ := hA
    refine Or.inr ⟨Γ w i, (hΓw i hi).1, ?_⟩
    ext x
    simp only [mem_lineUnion, mem_range]
    constructor
    · rintro ⟨j, hj, n, hn⟩
      change x ∈ range (Γ w i)
      exact (heq j hj i hi) ▸ (show x ∈ range (Γ w j) from ⟨n, hn⟩)
    · rintro ⟨n, hn⟩
      exact ⟨i, hi, n, hn⟩
  · left
    have : A w = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    simp only [lineUnion, this, mem_empty_iff_false, iUnion_of_empty, iUnion_empty]

end AhlbergHoffman.A2.PartC.StripLimit
