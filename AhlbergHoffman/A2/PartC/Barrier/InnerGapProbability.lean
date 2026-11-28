/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Barrier.InnerMeasurable
public import AhlbergHoffman.A2.PartC.WedgeAux.Additivity
public import AhlbergHoffman.A2.Core.Gaps
public import AhlbergHoffman.A2.Shape.RootsAux
public import AhlbergHoffman.R418.Trap.Shift

/-! # Probability-one nonemptiness of a complementary interval

The rooted existence event is universally measurable. The dichotomy for gaps identifies its
nonemptiness at different roots. Covariance and the translation invariance of
the tree order then make it almost invariant. Full-group ergodicity gives the
zero-one law; negating `GapEmpty` excludes the null alternative.
-/

@[expose] public section

open MeasureTheory Filter Set AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartC.Barrier

theorem measure_zero_or_one_of_ae_shift_invariant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {S : Set Config} (hS : NullMeasurableSet S P)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' S =ᵐ[P] S) : P S = 0 ∨ P S = 1 := by
  let B : Set Config := toMeasurable P S
  have hBm : MeasurableSet B := measurableSet_toMeasurable P S
  have hB : B =ᵐ[P] S := hS.toMeasurable_ae_eq
  let C : Set Config := ⋂ z : ℤ × ℤ, latticeShift z ⁻¹' B
  have hCm : MeasurableSet C := MeasurableSet.iInter fun z =>
    (hP.1 z).measurable hBm
  have hC : C =ᵐ[P] S := by
    have heq (z : ℤ × ℤ) : latticeShift z ⁻¹' B =ᵐ[P] S :=
      ((hP.1 z).quasiMeasurePreserving.preimage_ae_eq hB).trans (hinv z)
    exact (EventuallyEqSet.countable_iInter heq).trans (by rw [iInter_const])
  have hCinv (z : ℤ × ℤ) : latticeShift z ⁻¹' C = C := by
    ext ω
    simp only [C, mem_preimage, mem_iInter, latticeShift_latticeShift]
    constructor
    · intro h a
      have heq : z + (a - z) = a := by abel
      simpa only [heq] using h (a - z)
    · intro h a
      exact h (z + a)
  rcases hP.2 C hCm hCinv with h0 | h1
  · exact Or.inl ((measure_congr hC).symm.trans h0)
  · exact Or.inr ((measure_congr hC).symm.trans h1)

theorem endsCCW_iff_treeSBtw_of_rays {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a g b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x)
    (hg : g ∈ rays ω x) (hb : b ∈ rays ω x) :
    EndsCCW a g b ↔ TreeSBtw a g b := by
  let := LinearOrder.toCircularOrder (Lex (ℕ → Fin 4))
  constructor
  · exact treeSBtw_of_endsCCW hω ha hg hb
  · intro ht
    have hne₁ : a ≠ g := by
      intro h
      rw [h] at ht
      exact sbtw_irrefl_left ((treeSBtw_iff_sbtw _ _ _).mp ht)
    have hne₂ : g ≠ b := by
      intro h
      rw [h] at ht
      exact sbtw_irrefl_right ((treeSBtw_iff_sbtw _ _ _).mp ht)
    have hne₃ : a ≠ b := by
      intro h
      rw [h] at ht
      exact sbtw_irrefl_left_right ((treeSBtw_iff_sbtw _ _ _).mp ht)
    exact (endsCCW_iff_treeSBtw hω ha hg hb hne₁ hne₂ hne₃).mpr ht

theorem exists_tree_between_latticeShift_iff (z : ℤ × ℤ) (ω : Config)
    (Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ha : Ga (latticeShift z ω) 0 = fun k => Ga ω z k - z)
    (hb : Gb (latticeShift z ω) 0 = fun k => Gb ω z k - z) :
    (∃ g ∈ rays (latticeShift z ω) 0,
      TreeSBtw (Ga (latticeShift z ω) 0) g (Gb (latticeShift z ω) 0)) ↔
    ∃ g ∈ rays ω z, TreeSBtw (Ga ω z) g (Gb ω z) := by
  have hray (g : ℕ → ℤ × ℤ) :
      g ∈ rays (latticeShift z ω) 0 ↔ (fun n => g n + z) ∈ rays ω z := by
    simpa only [latticeShift_apply_eq_envAct, zero_add] using
      R418.Trap.mem_rays_envAct_iff z ω 0 g
  have hcode (g : ℕ → ℤ × ℤ) : rayCode (fun n => g n - z) = rayCode g := by
    simpa only [sub_eq_add_neg] using rayCode_add g (-z)
  rw [ha, hb]
  constructor
  · rintro ⟨g, hg, ht⟩
    refine ⟨fun n => g n + z, (hray g).mp hg, ?_⟩
    simpa only [TreeSBtw, hcode, rayCode_add] using ht
  · rintro ⟨g, hg, ht⟩
    refine ⟨fun n => g n - z, (hray _).mpr ?_, ?_⟩
    · simpa only [sub_add_cancel] using hg
    · simpa only [TreeSBtw, hcode] using ht

theorem ae_rooted_interval_nonempty_of_not_gapEmpty (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (hB06 : ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
        ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
      ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hnot : ¬ GapEmpty P a b) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) := by
  let S : Set Config := {ω | ∃ g ∈ rays ω 0, TreeSBtw (Ga ω 0) g (Gb ω 0)}
  have hSm : NullMeasurableSet S P :=
    nullMeasurableSet_exists_rooted_between P Ga Gb hGa.1.1 hGb.1.1 0
  have hroot : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
      (∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x)) ↔ ω ∈ S := by
    filter_upwards [ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1, hB06]
      with ω hω ha hb hcase x
    have hiff (y : ℤ × ℤ) :
        (∃ g ∈ rays ω y, EndsCCW (Ga ω y) g (Gb ω y)) ↔
        ∃ g ∈ rays ω y, TreeSBtw (Ga ω y) g (Gb ω y) := by
      exact exists_congr fun g => and_congr_right fun hg =>
        endsCCW_iff_treeSBtw_of_rays hω (ha y) hg (hb y)
    rcases hcase with hempty | hinfinite
    · have hn (y : ℤ × ℤ) : ¬ ∃ g ∈ rays ω y, EndsCCW (Ga ω y) g (Gb ω y) := by
        rintro ⟨g, hg, ht⟩
        exact hempty y g hg ht
      exact iff_of_false (hn x) (fun h => hn 0 ((hiff 0).mpr h))
    · have hn (y : ℤ × ℤ) : ∃ g ∈ rays ω y, EndsCCW (Ga ω y) g (Gb ω y) := by
        obtain ⟨g, hg, ht⟩ := (hinfinite y).nonempty
        exact ⟨g, hg, ht⟩
      exact iff_of_true (hn x) ((hiff 0).mp (hn 0))
  have hinv (z : ℤ × ℤ) : latticeShift z ⁻¹' S =ᵐ[P] S := by
    filter_upwards [hroot, ae_isMetricConfig P hP, hGa.1.2.1, hGb.1.2.1,
      hGa.1.2.2.1, hGb.1.2.2.1] with ω hroot hω ha hb hcovA hcovB
    apply propext
    change (∃ g ∈ rays (latticeShift z ω) 0,
      TreeSBtw (Ga (latticeShift z ω) 0) g (Gb (latticeShift z ω) 0)) ↔ ω ∈ S
    rw [exists_tree_between_latticeShift_iff z ω Ga Gb
      (by simpa only [zero_add] using hcovA 0 z)
      (by simpa only [zero_add] using hcovB 0 z)]
    exact (exists_congr fun g => and_congr_right fun hg =>
      (endsCCW_iff_treeSBtw_of_rays
        hω (ha z) hg (hb z)).symm).trans (hroot z)
  rcases measure_zero_or_one_of_ae_shift_invariant P hP.ergodic hSm hinv with h0 | h1
  · exfalso
    apply hnot
    refine ⟨Ga, Gb, hGa, hGb, ?_⟩
    filter_upwards [hroot, measure_eq_zero_iff_ae_notMem.mp h0] with ω hroot hnot x g hg ht
    exact hnot ((hroot x).mp ⟨g, hg, ht⟩)
  · have hmem : ∀ᵐ ω ∂P, ω ∈ S :=
      (ae_mem_iff_measure_eq hSm).mpr (by simpa only [measure_univ] using h1)
    filter_upwards [hroot, hmem] with ω hroot hmem x
    exact (hroot x).mpr hmem

end AhlbergHoffman.A2.PartC.Barrier
