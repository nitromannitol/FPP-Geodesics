/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Logic.Encodable.Basic

/-! # A measurable parametrization of a single unoriented bigeodesic -/

@[expose] public section

open MeasureTheory Set SimpleGraph

namespace AhlbergHoffman.A2.PartC.RowVelocity

abbrev LineData := Config × (ℤ → ℤ × ℤ)
abbrev LineState := Config × ((ℤ × ℤ) → Bool)

theorem isBigeodesic_iff_finite_segments (ω : Config) (ℓ : ℤ → ℤ × ℤ) :
    IsBigeodesic ω ℓ ↔ ∀ (i : ℤ) (n : ℕ), ∃ (u v : ℤ × ℤ) (p : grid.Walk u v),
      IsGeodesic ω p ∧ p.length = n ∧ ∀ j ≤ n, p.getVert j = ℓ (i + j) := by
  constructor
  · intro h i n
    refine ⟨ℓ i, ℓ (i + n), segment h i (i + n) (by omega),
      segment_isGeodesic h _ _ (by omega), ?_, ?_⟩
    · rw [segment_length]
      omega
    · intro j hj
      exact segment_getVert h _ _ (by omega) (by omega)
  · intro h i
    apply (show (fun n : ℕ => ℓ (i + n)) ∈ rays ω (ℓ i) from ?_).2
    apply R418.Trap.mem_rays_of_approx
    intro n
    obtain ⟨u, v, p, hp, hlen, hmatch⟩ := h i n
    have hu : u = ℓ i := by simpa only [Walk.getVert_zero, Nat.cast_zero, add_zero] using hmatch 0 (Nat.zero_le n)
    refine ⟨v, p.copy hu rfl, geodesic_copy _ _ hp, ?_, ?_⟩
    · simp only [Walk.length_copy, hlen, le_refl]
    · intro j hj
      simpa only [Walk.getVert_copy] using hmatch j hj

theorem measurableSet_isBigeodesic :
    MeasurableSet {p : LineData | IsBigeodesic p.1 p.2} := by
  simp only [isBigeodesic_iff_finite_segments, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun p => ?_
  have hg : MeasurableSet {q : LineData | IsGeodesic q.1 p} :=
    (measurableSet_eq_fun (Shape.measurable_walkCost p) (Shape.measurable_passageTime u v)).preimage
      measurable_fst
  refine hg.inter ((MeasurableSet.const (p.length = n)).inter ?_)
  change MeasurableSet {q : LineData | ∀ j ≤ n, p.getVert j = q.2 (i + j)}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun j : ℕ => MeasurableSet.iInter fun _hj : j ≤ n => ?_
  exact measurableSet_eq_fun measurable_const ((measurable_pi_apply (i + j)).comp measurable_snd)

/-- The root has the least vertex code, and the first neighbor has the smaller of the two
neighbor codes. These conditions remove the time shift and reversal ambiguities. -/
def IsCanonicalLine (p : LineData) : Prop :=
  (∀ e : Edge, 0 < p.1 e) ∧
    (∀ u v : ℤ × ℤ, ∃! q : grid.Walk u v, IsGeodesic p.1 q) ∧
    IsBigeodesic p.1 p.2 ∧
    (∀ i : ℤ, Encodable.encode (p.2 0) ≤ Encodable.encode (p.2 i)) ∧
    Encodable.encode (p.2 1) < Encodable.encode (p.2 (-1))

theorem measurableSet_isCanonicalLine : MeasurableSet {p : LineData | IsCanonicalLine p} := by
  have hpos : MeasurableSet {p : LineData | ∀ e, 0 < p.1 e} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const
      ((measurable_pi_apply e).comp measurable_fst)
  have huniq : MeasurableSet {p : LineData | ∀ u v, ∃! q : grid.Walk u v, IsGeodesic p.1 q} := by
    simp only [ExistsUnique, ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iUnion fun q => ?_
    have hq : MeasurableSet {p : LineData | IsGeodesic p.1 q} :=
      (measurableSet_eq_fun (Shape.measurable_walkCost q)
        (Shape.measurable_passageTime u v)).preimage measurable_fst
    refine hq.inter ?_
    change MeasurableSet {p : LineData | ∀ r : grid.Walk u v, IsGeodesic p.1 r → r = q}
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun r : grid.Walk u v => ?_
    have hr : MeasurableSet {p : LineData | IsGeodesic p.1 r} :=
      (measurableSet_eq_fun (Shape.measurable_walkCost r)
        (Shape.measurable_passageTime u v)).preimage measurable_fst
    exact hr.imp (MeasurableSet.const _)
  have he (i : ℤ) : Measurable fun p : LineData => Encodable.encode (p.2 i) :=
    (measurable_of_countable Encodable.encode).comp
      ((measurable_pi_apply i).comp measurable_snd)
  have hmin : MeasurableSet {p : LineData | ∀ i : ℤ,
      Encodable.encode (p.2 0) ≤ Encodable.encode (p.2 i)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (he 0) (he i)
  exact hpos.inter (huniq.inter (measurableSet_isBigeodesic.inter
    (hmin.inter (measurableSet_lt (he 1) (he (-1))))))

/-- Forget the choice of root and orientation. -/
noncomputable def forgetLine (p : LineData) : LineState := by
  classical
  exact (p.1, fun x => if x ∈ range p.2 then true else false)

theorem measurable_forgetLine : Measurable forgetLine := by
  classical
  refine measurable_fst.prodMk (Measurable.of_eval fun x => ?_)
  have hm : MeasurableSet {p : LineData | x ∈ range p.2} := by
    simp only [mem_range, ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_snd) measurable_const
  exact Measurable.ite hm measurable_const measurable_const

theorem canonicalLine_injective :
    Function.Injective (fun p : {p : LineData // IsCanonicalLine p} => forgetLine p.1) := by
  classical
  intro p q hpq
  have henv : p.1.1 = q.1.1 := congrArg (fun s : LineState => s.1) hpq
  have hr : range q.1.2 = range p.1.2 := by
    ext x
    have hh := congrArg (fun s : LineState => s.2 x) hpq
    change (if x ∈ range p.1.2 then true else false) =
      (if x ∈ range q.1.2 then true else false) at hh
    by_cases hp : x ∈ range p.1.2 <;> by_cases hq : x ∈ range q.1.2 <;> simp_all
  have hqline : IsBigeodesic p.1.1 q.1.2 := henv ▸ q.2.2.2.1
  obtain ⟨j, hj | hj⟩ := line_reparametrize p.2.2.1 p.2.2.2.1 hqline hr.subset
  · have hroot : q.1.2 0 = p.1.2 0 := by
      apply Encodable.encode_injective
      exact le_antisymm (by simpa only [hj, add_zero, add_neg_cancel] using q.2.2.2.2.1 (-j))
        (by simpa only [hj, add_zero] using p.2.2.2.2.1 j)
    have hinj := (Glue.isLine_planar p.2.1 p.2.2.2.1).injective
    have hj0 : j = 0 := hinj (by simpa only [hj, add_zero] using hroot)
    apply Subtype.ext
    refine Prod.ext henv ?_
    funext i
    rw [hj, hj0, zero_add]
  · have hroot : q.1.2 0 = p.1.2 0 := by
      apply Encodable.encode_injective
      exact le_antisymm (by simpa only [hj, sub_self] using q.2.2.2.2.1 j)
        (by simpa only [hj, sub_zero] using p.2.2.2.2.1 j)
    have hinj := (Glue.isLine_planar p.2.1 p.2.2.2.1).injective
    have hj0 : j = 0 := hinj (by simpa only [hj, sub_zero] using hroot)
    have hpo := p.2.2.2.2.2
    have hqo := q.2.2.2.2.2
    simp only [hj, hj0, zero_sub, neg_neg] at hqo
    exact (not_lt_of_gt hpo hqo).elim

theorem measurableSet_singleLineStates :
    MeasurableSet (range (fun p : {p : LineData // IsCanonicalLine p} => forgetLine p.1)) := by
  have : StandardBorelSpace {p : LineData // IsCanonicalLine p} :=
    measurableSet_isCanonicalLine.standardBorel
  exact ((measurable_forgetLine.comp measurable_subtype_coe).measurableEmbedding
    canonicalLine_injective).measurableSet_range

theorem exists_canonicalLine {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (huniq : ∀ u v : ℤ × ℤ, ∃! q : grid.Walk u v, IsGeodesic ω q)
    {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) :
    ∃ k : ℤ → ℤ × ℤ, IsCanonicalLine (ω, k) ∧ range k = range ℓ := by
  classical
  have hex : ∃ n : ℕ, ∃ i : ℤ, Encodable.encode (ℓ i) = n :=
    ⟨Encodable.encode (ℓ 0), 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hex
  have hmin (i : ℤ) : Encodable.encode (ℓ j) ≤ Encodable.encode (ℓ i) := by
    rw [hj]
    exact Nat.find_min' hex ⟨i, rfl⟩
  have hinj := (Glue.isLine_planar hpos hℓ).injective
  have hne : Encodable.encode (ℓ (j + 1)) ≠ Encodable.encode (ℓ (j - 1)) := by
    intro he
    have hi := hinj (Encodable.encode_injective he)
    omega
  by_cases ho : Encodable.encode (ℓ (j + 1)) < Encodable.encode (ℓ (j - 1))
  · refine ⟨fun i => ℓ (j + i), ⟨hpos, huniq, line_shift hℓ j, ?_, ?_⟩, ?_⟩
    · intro i
      simpa only [add_zero] using hmin (j + i)
    · simpa only [sub_eq_add_neg] using ho
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact mem_range_self _
      · rintro ⟨i, rfl⟩
        exact ⟨i - j, congrArg ℓ (show j + (i - j) = i by omega)⟩
  · refine ⟨fun i => ℓ (j - i), ⟨hpos, huniq, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [sub_eq_add_neg] using line_reverse (line_shift hℓ j)
    · intro i
      simpa only [sub_zero] using hmin (j - i)
    · change Encodable.encode (ℓ (j - 1)) < Encodable.encode (ℓ (j - -1))
      rw [sub_neg_eq_add]
      exact lt_of_le_of_ne (not_lt.1 ho) hne.symm
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact mem_range_self _
      · rintro ⟨i, rfl⟩
        exact ⟨j - i, by simp only [sub_sub_cancel]⟩

theorem measurableEmbedding_forgetCanonicalLine :
    MeasurableEmbedding (fun p : {p : LineData // IsCanonicalLine p} => forgetLine p.1) := by
  have : StandardBorelSpace {p : LineData // IsCanonicalLine p} :=
    measurableSet_isCanonicalLine.standardBorel
  exact (measurable_forgetLine.comp measurable_subtype_coe).measurableEmbedding canonicalLine_injective

/-- Extend the canonical parametrization to every coded state by the constant path off
the measurable set of single-line states. -/
noncomputable def selectedLine : LineState → ℤ → ℤ × ℤ :=
  Function.extend (fun p : {p : LineData // IsCanonicalLine p} => forgetLine p.1)
    (fun p => p.1.2) (fun _ _ => 0)

theorem measurable_selectedLine : Measurable selectedLine := by
  exact measurableEmbedding_forgetCanonicalLine.measurable_extend
    (measurable_snd.comp measurable_subtype_coe) measurable_const

theorem selectedLine_forget {p : LineData} (hp : IsCanonicalLine p) :
    selectedLine (forgetLine p) = p.2 :=
  measurableEmbedding_forgetCanonicalLine.injective.extend_apply _ _ ⟨p, hp⟩

end AhlbergHoffman.A2.PartC.RowVelocity
