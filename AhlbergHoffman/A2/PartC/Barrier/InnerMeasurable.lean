/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.Measurable
public import AhlbergHoffman.R418.Exist.Projection

/-! # Measurability of rooted rays and their strict tree intervals -/

@[expose] public section

open MeasureTheory Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measurableSet_treeSBtw_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (a b c : Ω → ℕ → ℤ × ℤ)
    (ha : ∀ i, Measurable fun ω => a ω i) (hb : ∀ i, Measurable fun ω => b ω i)
    (hc : ∀ i, Measurable fun ω => c ω i) :
    MeasurableSet {ω | TreeSBtw (a ω) (b ω) (c ω)} := by
  have hturn (g : Ω → ℕ → ℤ × ℤ) (hg : ∀ i, Measurable fun ω => g ω i) (i : ℕ) :
      Measurable fun ω => turnDigit (g ω) i := by
    have hd (i j : ℕ) : Measurable fun ω => dirIndex (g ω i - g ω j) :=
      (measurable_of_countable (fun p : (ℤ × ℤ) × (ℤ × ℤ) => dirIndex (p.1 - p.2))).comp
        ((hg i).prodMk (hg j))
    by_cases hi : i = 0
    · subst i
      exact hd 1 0
    · have hs := (measurable_of_countable (fun p : Fin 4 × Fin 4 => p.1 - p.2 - 1)).comp
        ((hd (i + 1) i).prodMk (hd (i - 1) i))
      simpa only [turnDigit, ite_eq_right hi, Function.comp_def] using hs
  have hlt (g h : Ω → ℕ → ℤ × ℤ)
      (hg : ∀ i, Measurable fun ω => g ω i) (hh : ∀ i, Measurable fun ω => h ω i) :
      MeasurableSet {ω | rayCode (g ω) < rayCode (h ω)} := by
    have heq : {ω | rayCode (g ω) < rayCode (h ω)} =
        ⋃ i : ℕ, (⋂ j : ℕ, ⋂ (_ : j < i), {ω | turnDigit (g ω) j = turnDigit (h ω) j}) ∩
          {ω | turnDigit (g ω) i < turnDigit (h ω) i} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, rayCode_lt_iff]
    rw [heq]
    exact MeasurableSet.iUnion fun i => (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hturn g hg j) (hturn h hh j)).inter
        (measurableSet_lt (hturn g hg i) (hturn h hh i))
  exact ((hlt a b ha hb).inter (hlt b c hb hc)).union
    (((hlt b c hb hc).inter (hlt c a hc ha)).union ((hlt c a hc ha).inter (hlt a b ha hb)))

theorem measurableSet_rooted_rays (x : ℤ × ℤ) :
    MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ rays p.1 x} := by
  have hcoord (i : ℕ) : Measurable fun p : Config × (ℕ → ℤ × ℤ) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hT (i j : ℕ) : Measurable fun p : Config × (ℕ → ℤ × ℤ) =>
      (passageTime p.1 (p.2 i) (p.2 j) : ℝ) := by
    have hU : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
        (passageTime q.1 q.2.1 q.2.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real v.1 v.2
    exact hU.comp (measurable_fst.prodMk ((hcoord i).prodMk (hcoord j)))
  have hwt (i j : ℕ) : Measurable fun p : Config × (ℕ → ℤ × ℤ) =>
      R418.Exist.wt p.1 (p.2 i) (p.2 j) := by
    have hU : Measurable fun q : Config × ((ℤ × ℤ) × (ℤ × ℤ)) =>
        R418.Exist.wt q.1 q.2.1 q.2.2 := by
      refine measurable_from_prod_countable_left fun v => ?_
      by_cases h : grid.Adj v.1 v.2
      · simp only [R418.Exist.wt, h, dite_true]
        exact (measurable_pi_apply (⟨s(v.1, v.2), h⟩ : Edge)).coe_nnreal_real
      · simp only [R418.Exist.wt, h, dite_false]
        exact measurable_const
    exact hU.comp (measurable_fst.prodMk ((hcoord i).prodMk (hcoord j)))
  have heq : {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ rays p.1 x} =
      {p | p.2 0 = x} ∩ ((⋂ k : ℕ, {p | grid.Adj (p.2 k) (p.2 (k + 1))}) ∩
        ⋂ i : ℕ, ⋂ n : ℕ, {p | (passageTime p.1 (p.2 i) (p.2 (i + n)) : ℝ) =
          ∑ k ∈ Finset.range n, R418.Exist.wt p.1 (p.2 (i + k)) (p.2 (i + k + 1))}) := by
    ext p
    simp only [rays, mem_ofPred_eq, R418.Exist.isRay_iff, mem_inter_iff, mem_iInter]
  rw [heq]
  exact (measurableSet_eq_fun (hcoord 0) measurable_const).inter
    ((MeasurableSet.iInter fun k => ((hcoord k).prodMk (hcoord (k + 1)))
      (MeasurableSet.of_discrete (s := {p : (ℤ × ℤ) × (ℤ × ℤ) | grid.Adj p.1 p.2}))).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
          measurableSet_eq_fun (hT i (i + n))
            (Finset.measurable_sum _ fun k _ => hwt (i + k) (i + k + 1))))

theorem nullMeasurableSet_exists_rooted_between (P : Measure Config) [SFinite P]
    (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hGa : Measurable Ga) (hGb : Measurable Gb)
    (x : ℤ × ℤ) :
    NullMeasurableSet {ω | ∃ g ∈ rays ω x, TreeSBtw (Ga ω x) g (Gb ω x)} P := by
  let D : Set (Config × (ℕ → ℤ × ℤ)) :=
    {p | p.2 ∈ rays p.1 x ∧ TreeSBtw (Ga p.1 x) p.2 (Gb p.1 x)}
  have hA (i : ℕ) : Measurable fun p : Config × (ℕ → ℤ × ℤ) => Ga p.1 x i :=
    ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hGa)).comp measurable_fst
  have hB (i : ℕ) : Measurable fun p : Config × (ℕ → ℤ × ℤ) => Gb p.1 x i :=
    ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hGb)).comp measurable_fst
  have hG (i : ℕ) : Measurable fun p : Config × (ℕ → ℤ × ℤ) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hD : MeasurableSet D := (measurableSet_rooted_rays x).inter
    (measurableSet_treeSBtw_of_measurable
      (fun p : Config × (ℕ → ℤ × ℤ) => Ga p.1 x) Prod.snd
      (fun p : Config × (ℕ → ℤ × ℤ) => Gb p.1 x) hA hG hB)
  have heq : {ω | ∃ g ∈ rays ω x, TreeSBtw (Ga ω x) g (Gb ω x)} = Prod.fst '' D := by
    ext ω
    constructor
    · rintro ⟨g, hg, ht⟩
      exact ⟨(ω, g), ⟨hg, ht⟩, rfl⟩
    · rintro ⟨⟨ω', g⟩, ⟨hg, ht⟩, rfl⟩
      exact ⟨g, hg, ht⟩
  rw [heq]
  exact nullMeasurableSet_image_fst hD P

end AhlbergHoffman.A2.PartC.Barrier
