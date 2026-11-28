/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.MarkExtensionAuxAction
public import AhlbergHoffman.A2.Statements.TranslationErgodic
public import AhlbergHoffman.R418.Basic.Extension

/-!
# Helper lemmas for `exists_markExtension_of_endCollection`: measurability and the mark measure

Part III, Section 4.1. The mark permutation `markExtSigma` is measurable, the measure `Q`
on `Config × Fin m` has fibre the uniform law on the `markExtN H ω` real marks over `ω`, and the mark
action is a measure preserving stationary extension of the environment.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.Prescribed

variable {H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ} {m : ℕ} {E : Set Config}

theorem markExt_measurableSet_prod {p : Config → Fin m → Prop}
    (hp : ∀ j, MeasurableSet {ω | p ω j}) : MeasurableSet {w : Config × Fin m | p w.1 w.2} := by
  have : {w : Config × Fin m | p w.1 w.2} = ⋃ j : Fin m, {ω | p ω j} ×ˢ {j} := by
    ext ⟨ω, j⟩
    simp
  rw [this]
  exact MeasurableSet.iUnion fun j => (hp j).prod (measurableSet_singleton j)

theorem markExt_measurable_selW (hH : ∀ i, Measurable (H i)) :
    Measurable fun w : Config × Fin m => markExtSel H w.1 w.2 :=
  measurable_from_prod_countable_left fun j => markExt_measurable_sel hH j

theorem markExt_measurable_select {Ω : Type*} [MeasurableSpace Ω] (hH : ∀ i, Measurable (H i))
    {g : Ω → Config} (hg : Measurable g) {e : Ω → ℕ} (he : Measurable e) (x : ℤ × ℤ) (k : ℕ) :
    Measurable fun w => H (e w) (g w) x k := by
  have hprod : Measurable fun p : Config × ℕ => H p.2 p.1 x k :=
    measurable_from_prod_countable_left fun n =>
      (measurable_pi_apply k).comp ((measurable_pi_apply x).comp (hH n))
  exact hprod.comp (hg.prodMk he)

theorem markExt_measurableSet_match (hH : ∀ i, Measurable (H i)) (z : ℤ × ℤ) (j' : Fin m) :
    MeasurableSet {w : Config × Fin m | markExtMatch H z w.1 (latticeShift z w.1) w.2 j'} := by
  have hshift : Measurable fun w : Config × Fin m => latticeShift z w.1 :=
    (measurable_latticeShift z).comp measurable_fst
  have hset : {w : Config × Fin m | markExtMatch H z w.1 (latticeShift z w.1) w.2 j'} =
      {w : Config × Fin m | markExtReal H w.1 w.2} ∩
        ({w | markExtReal H (latticeShift z w.1) j'} ∩
          ⋂ x : ℤ × ℤ, ⋂ k : ℕ, {w | H (markExtSel H (latticeShift z w.1) j') (latticeShift z w.1) x k =
            H (markExtSel H w.1 w.2) w.1 (x + z) k - z}) := by
    ext w
    simp [markExtMatch]
  rw [hset]
  refine (markExt_measurableSet_prod fun j => markExt_measurableSet_real hH j).inter
    ((((markExt_measurableSet_real hH j').preimage hshift)).inter ?_)
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun k => ?_
  refine measurableSet_eq_fun ?_ ?_
  · exact markExt_measurable_select hH hshift
      ((markExt_measurable_sel hH j').comp hshift) x k
  · exact (measurable_of_countable fun a : ℤ × ℤ => a - z).comp
      (markExt_measurable_select hH measurable_fst (markExt_measurable_selW hH) (x + z) k)

theorem markExtSigma_eq_iff (z : ℤ × ℤ) (w : Config × Fin m) (j' : Fin m) :
    markExtSigma H E z w = j' ↔
      (w.1 ∈ E ∧ markExtMatch H z w.1 (latticeShift z w.1) w.2 j') ∨
      (¬ (w.1 ∈ E ∧ ∃ j'' : Fin m, markExtMatch H z w.1 (latticeShift z w.1) w.2 j'') ∧
        w.2 = j') := by
  by_cases hc : w.1 ∈ E ∧ ∃ j'' : Fin m, markExtMatch H z w.1 (latticeShift z w.1) w.2 j''
  · obtain ⟨hw, j'', hj''⟩ := hc
    have hσ := markExtSigma_eq_of_match hw hj''
    constructor
    · intro h
      have hjj : j'' = j' := hσ.symm.trans h
      subst hjj
      exact Or.inl ⟨hw, hj''⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact markExtSigma_eq_of_match hw h
      · exact absurd ⟨hw, j'', hj''⟩ h
  · rw [markExtSigma_of_not hc]
    constructor
    · intro h
      exact Or.inr ⟨hc, h⟩
    · rintro (⟨hw, h⟩ | ⟨-, h⟩)
      · exact absurd ⟨hw, j', h⟩ hc
      · exact h

theorem markExt_measurable_sigma (hH : ∀ i, Measurable (H i)) (hE : MeasurableSet E) (z : ℤ × ℤ) :
    Measurable fun w : Config × Fin m => markExtSigma H E z w := by
  refine measurable_to_countable' fun j' => ?_
  have hset : (fun w : Config × Fin m => markExtSigma H E z w) ⁻¹' {j'} =
      ({w : Config × Fin m | w.1 ∈ E} ∩
        {w | markExtMatch H z w.1 (latticeShift z w.1) w.2 j'}) ∪
      (({w : Config × Fin m | w.1 ∈ E} ∩
        ⋃ j'' : Fin m, {w | markExtMatch H z w.1 (latticeShift z w.1) w.2 j''})ᶜ ∩
        {w | w.2 = j'}) := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, markExtSigma_eq_iff, mem_union, mem_inter_iff,
      mem_ofPred_eq, mem_compl_iff, mem_iUnion]
  rw [hset]
  have hE' : MeasurableSet {w : Config × Fin m | w.1 ∈ E} := measurable_fst hE
  refine (hE'.inter (markExt_measurableSet_match hH z j')).union ?_
  refine (hE'.inter (MeasurableSet.iUnion fun j'' => markExt_measurableSet_match hH z j'')).compl.inter ?_
  exact measurableSet_eq_fun measurable_snd measurable_const

/-- The weight of the mark `j` over `ω`: the uniform law on the real marks. -/
noncomputable def markExtWeight (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) {m : ℕ} (j : Fin m)
    (ω : Config) : ℝ≥0∞ :=
  if (j : ℕ) < markExtN H ω then ((markExtN H ω : ℕ) : ℝ≥0∞)⁻¹ else 0

/-- The mark measure over the environment law `P`. -/
noncomputable def markExtQ (P : Measure Config) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (m : ℕ) :
    Measure (Config × Fin m) :=
  ∑ j : Fin m, (P.withDensity (markExtWeight H j)).map (fun ω => (ω, j))

open Classical in
/-- The fibre mass of `T` over `ω`. -/
noncomputable def markExtPhi (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) {m : ℕ}
    (T : Set (Config × Fin m)) (ω : Config) : ℝ≥0∞ :=
  ∑ j : Fin m, if (ω, j) ∈ T then markExtWeight H j ω else 0

theorem markExtWeight_eq_zero_iff (ω : Config) (j : Fin m) :
    markExtWeight H j ω = 0 ↔ ¬ (j : ℕ) < markExtN H ω := by
  unfold markExtWeight
  by_cases h : (j : ℕ) < markExtN H ω
  · simp only [h, not_true_eq_false, iff_false, ite_true]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  · simp [h]

theorem markExt_measurable_weight (hH : ∀ i, Measurable (H i)) (j : Fin m) :
    Measurable (markExtWeight H j) := by
  unfold markExtWeight
  refine Measurable.ite (measurableSet_lt measurable_const (markExt_measurable_N hH)) ?_
    measurable_const
  exact ((measurable_of_countable fun n : ℕ => ((n : ℕ) : ℝ≥0∞)).comp
    (markExt_measurable_N hH)).inv

theorem markExt_measurable_phi (hH : ∀ i, Measurable (H i)) {T : Set (Config × Fin m)}
    (hT : MeasurableSet T) : Measurable (markExtPhi H T) := by
  classical
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (hT.preimage (measurable_id.prodMk measurable_const))
    (markExt_measurable_weight hH j) measurable_const

theorem markExtQ_apply (P : Measure Config) (hH : ∀ i, Measurable (H i))
    {T : Set (Config × Fin m)} (hT : MeasurableSet T) :
    markExtQ P H m T = ∫⁻ ω, markExtPhi H T ω ∂P := by
  classical
  have hmeas : ∀ j : Fin m, Measurable fun ω : Config => (ω, j) :=
    fun j => measurable_id.prodMk measurable_const
  have hterm : ∀ j : Fin m, ((P.withDensity (markExtWeight H j)).map (fun ω => (ω, j))) T =
      ∫⁻ ω, (if (ω, j) ∈ T then markExtWeight H j ω else 0) ∂P := by
    intro j
    rw [Measure.map_apply (hmeas j) hT, withDensity_apply _ ((hmeas j) hT),
      ← lintegral_indicator ((hmeas j) hT)]
    refine lintegral_congr fun ω => ?_
    simp [Set.indicator_apply]
  unfold markExtQ markExtPhi
  rw [Measure.coe_finsetSum, Finset.sum_apply, lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => hterm j
  · intro j _
    exact Measurable.ite (hT.preimage (hmeas j)) (markExt_measurable_weight hH j) measurable_const

theorem markExtQ_eq_zero_iff (P : Measure Config) (hH : ∀ i, Measurable (H i))
    {T : Set (Config × Fin m)} (hT : MeasurableSet T) :
    markExtQ P H m T = 0 ↔ ∀ᵐ ω ∂P, ∀ j : Fin m, (j : ℕ) < markExtN H ω → (ω, j) ∉ T := by
  classical
  rw [markExtQ_apply P hH hT, lintegral_eq_zero_iff (markExt_measurable_phi hH hT)]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.zero_apply, markExtPhi, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff]
  refine forall_congr' fun j => ?_
  by_cases hj : (ω, j) ∈ T
  · simp [hj, markExtWeight_eq_zero_iff]
  · simp [hj]

theorem markExtWeight_sum {ω : Config} (h0 : 0 < markExtN H ω) (hm : markExtN H ω ≤ m) :
    ∑ j : Fin m, markExtWeight H j ω = 1 := by
  unfold markExtWeight
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < markExtN H ω then ((markExtN H ω : ℕ) : ℝ≥0∞)⁻¹ else 0) m,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have : (Finset.range m).filter (fun j => j < markExtN H ω) = Finset.range (markExtN H ω) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le h hm, h⟩
  rw [this, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top _)

end AhlbergHoffman.A2.Prescribed
