/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CollectionMean
public import AhlbergHoffman.Strict.R415.Recipes.Access.CutTailsActual
public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelCollectionActual
import Mathlib.Tactic

/-! # The realized access fields satisfy the recipe's template estimates

* **Cut errors.** A realized cut objective reads only its envelope neighbourhood
  (`dependsOn_objective`). The cut-error field at `z` therefore reads the cells within
  `localRadius + markRadius + RS` of `z` and the wall phases at the keys `cutKey`. It is dominated
  by its templates; same-colour templates have disjoint supports. The mark-error tail at fixed
  phases is converted to a fourth power (`markError_fourth_tail`), and a union bound over
  the local box gives the template tail (`errTemplate_tail`, `cutTails_realized`).
* **Rewards.** The reward at `z` reads only its test cells and the template keys. It is dominated
  by its templates, which are independent along a sparse class (disjoint test cells). With the
  laws of the template rewards and the collection bound this is `TunnelCollection`
  (`tunnelCollection_realized`).
* **The tail.** With the access constants of the run, the recipe's bound gives
  `E H_N ≤ e N` (`lintegral_selectedTail_realized`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The keys of a wider window contain those of a narrower one. -/
theorem keys_range_subset (I : Run P p S) (o : Fin 2) {R R' : ℕ} (h : R ≤ R') (c : ℤ × ℤ) :
    Set.range (RealizedAccess.keys I o R c) ⊆ Set.range (RealizedAccess.keys I o R' c) := by
  rintro k ⟨i, rfl⟩
  refine ⟨⟨(i : ℕ) + (R' - R), by omega⟩, ?_⟩
  have hc : c.1 + ((((i : ℕ) + (R' - R) : ℕ)) : ℤ) - (R' : ℤ) = c.1 + ((i : ℕ) : ℤ) - (R : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub h]
    ring
  simp only [RealizedAccess.keys]
  rw [hc]

/-- The realized spatial support of the cut field at `z`. -/
def rCutSupport (I : Run P p S) (o : Fin 2) (D : AccessDesign) (RS : ℕ) (z : Site) : Set I.Coord :=
  RealizedAccess.cell I o ⁻¹' ↑(cellBox (siteVec z) (cutRadius D RS)) ∩ spatialSet I

theorem rCutSupport_disjoint (I : Run P p S) (o : Fin 2) (D : AccessDesign) (RS : ℕ) {z z' : Site}
    (hne : z ≠ z') (hcol : residueColor (cutRadius D RS) z = residueColor (cutRadius D RS) z') :
    Disjoint (rCutSupport I o D RS z) (rCutSupport I o D RS z') := by
  have hbox := disjoint_cellBox (two_mul_lt_of_residueColor hne hcol)
  unfold rCutSupport
  exact ((Finset.disjoint_coe.2 hbox).preimage (RealizedAccess.cell I o)).mono
    inter_subset_left inter_subset_left

section Templates

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A realized cut objective reads only its envelope neighbourhood. -/
theorem dependsOn_objective (D : AccessDesign) (I : Run P p S) (o : Fin 2) (c : ℤ × ℤ) :
    DependsOn I (RealizedAccess.objective hPF hp hMoment hμ D I o c)
      (RealizedAccess.neighborhood I o (RealizedAccess.envelopeRadius D I.plan.H) c) := by
  intro x y h
  set N := RealizedAccess.neighborhood I o (RealizedAccess.envelopeRadius D I.plan.H) c
  have hU : ∀ x y : I.Ω, (∀ i ∈ N, x i = y i) →
      RealizedAccess.localU hPF hp hMoment hμ D I o c x =
        RealizedAccess.localU hPF hp hMoment hμ D I o c y :=
    fun x y h => spatialKernel_eq_of_agree _ _ _ h
  have hV : RealizedAccess.localV hPF hp hMoment hμ D I o c x =
      RealizedAccess.localV hPF hp hMoment hμ D I o c y := spatialKernel_eq_of_agree _ _ _ h
  have hW : cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I) (cellBox c D.supportRadius)
      (RealizedAccess.localU hPF hp hMoment hμ D I o c) x =
      cellEnvelope (I.Q F) (RealizedAccess.cell I o) (phaseSet I) (cellBox c D.supportRadius)
      (RealizedAccess.localU hPF hp hMoment hμ D I o c) y := by
    unfold cellEnvelope
    refine Finset.sum_congr rfl fun B _ => ?_
    congr 1
    have hAB : (RealizedAccess.cell I o ⁻¹' ↑B ∪ phaseSet I) ∩ N =
        ((RealizedAccess.cell I o ⁻¹' ↑B ∪ phaseSet I) ∩ N) ∩ N := by
      rw [Set.inter_assoc, Set.inter_self]
    rw [spatialKernel_congr (I.Q F) hAB hU x, spatialKernel_congr (I.Q F) hAB hU y]
    exact spatialKernel_eq_of_agree _ _ _ fun i hi => h i hi.2
  simp only [RealizedAccess.objective, jointObjective]
  rw [hW, hV]

/-- The neighbourhood of a cut objective lies in the window of radius `RS ≥ envelopeRadius`. -/
theorem dependsOn_objective_window (D : AccessDesign) (I : Run P p S) (o : Fin 2) {RS : ℕ}
    (hRS : RealizedAccess.envelopeRadius D I.plan.H ≤ RS) (c : ℤ × ℤ) :
    DependsOn I (RealizedAccess.objective hPF hp hMoment hμ D I o c)
      (RealizedAccess.cell I o ⁻¹' ↑(cellBox c RS) ∩ spatialSet I ∪
        phaseCoord I '' Set.range (RealizedAccess.keys I o RS c)) := by
  intro x y h
  apply dependsOn_objective hPF hp hMoment hμ D I o c x y
  rintro i (⟨hi, hs⟩ | ⟨k, hk, rfl⟩)
  · have hsub : cellBox c (RealizedAccess.envelopeRadius D I.plan.H) ⊆ cellBox c RS :=
      cellBox_mono (by
        simp only [sub_self, abs_zero, zero_add]
        exact ⟨by exact_mod_cast hRS, by exact_mod_cast hRS⟩)
    exact h i (Or.inl ⟨hsub hi, hs⟩)
  · exact h _ (Or.inr ⟨k, keys_range_subset I o hRS c hk, rfl⟩)

theorem dependsOn_error (D : AccessDesign) (I : Run P p S) (o : Fin 2) {RS : ℕ}
    (hRS : RealizedAccess.envelopeRadius D I.plan.H ≤ RS) (z : Site) :
    DependsOn I (RealizedAccess.error hPF hp hMoment hμ D I o z)
      (rCutSupport I o D RS z ∪
        phaseCoord I '' Set.range (cutKey D (RealizedAccess.keys I o RS) z)) := by
  intro x y hxy
  unfold RealizedAccess.error RealizedAccess.markError
  refine Finset.sum_congr rfl fun z' hz' => cutEnvelope_congr _ _ fun j => ?_
  apply dependsOn_objective_window hPF hp hMoment hμ D I o hRS _ x y
  rintro w (⟨hw, hsp⟩ | ⟨k, hk, rfl⟩)
  · refine hxy w (Or.inl ⟨?_, hsp⟩)
    exact cellBox_add_subset hz' (markOffset_mem D.markRadius j) hw
  · refine hxy _ (Or.inr ⟨k, ?_, rfl⟩)
    obtain ⟨i₀, rfl⟩ := hk
    have hd : z' - siteVec z ∈ cellBox (0, 0) D.localRadius := by
      rw [mem_cellBox] at hz' ⊢
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.fst_zero, Prod.snd_zero] using hz'
    refine ⟨(⟨z' - siteVec z, hd⟩, j, i₀), ?_⟩
    simp only [cutKey, add_sub_cancel]

/-- The template cut-error fields at `z`. -/
def errTemplate (D : AccessDesign) (I : Run P p S) (o : Fin 2) (RS : ℕ)
    (a : CutKeyIndex D (Fin (2 * RS + 1)) → Fin (I.plan.phaseSize : ℕ)) (z : Site) (ω : I.Ω) : ℝ≥0 :=
  RealizedAccess.error hPF hp hMoment hμ D I o z
    (withPhases I (indexedTemplate I (cutKey D (RealizedAccess.keys I o RS) z) a) ω)

theorem error_le_templates (D : AccessDesign) (I : Run P p S) (o : Fin 2) {RS : ℕ}
    (hRS : RealizedAccess.envelopeRadius D I.plan.H ≤ RS) (z : Site) (ω : I.Ω) :
    RealizedAccess.error hPF hp hMoment hμ D I o z ω ≤
      ∑ a, errTemplate hPF hp hMoment hμ D I o RS a z ω :=
  le_sum_of_cover I (M := RealizedAccess.cell I o ⁻¹' ↑(cellBox (siteVec z) (cutRadius D RS)))
    (K := Set.range (cutKey D (RealizedAccess.keys I o RS) z))
    (dependsOn_error hPF hp hMoment hμ D I o hRS z) _
    (indexedTemplate_cover I (cutKey D (RealizedAccess.keys I o RS) z)) ω

theorem measurable_error (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (hmeas : ∀ c, Measurable (RealizedAccess.objective hPF hp hMoment hμ D I o c)) (z : Site) :
    Measurable (RealizedAccess.error hPF hp hMoment hμ D I o z) :=
  Finset.measurable_sum _ fun _ _ =>
    P4.measurable_candidateMaximum D.candidates _ (fun _ => hmeas _) _

theorem measurable_errTemplate (D : AccessDesign) (I : Run P p S) (o : Fin 2) {RS : ℕ}
    (hRS : RealizedAccess.envelopeRadius D I.plan.H ≤ RS)
    (hmeas : ∀ c, Measurable (RealizedAccess.objective hPF hp hMoment hμ D I o c))
    (a : CutKeyIndex D (Fin (2 * RS + 1)) → Fin (I.plan.phaseSize : ℕ)) (z : Site) :
    Measurable[World.observation (rCutSupport I o D RS z)]
      (errTemplate hPF hp hMoment hμ D I o RS a z) := by
  have y₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
  exact measurable_observation_of_dependsOn I
    ((measurable_error hPF hp hMoment hμ D I o hmeas z).comp (measurable_withPhases I _))
    (dependsOn_withPhases I (dependsOn_error hPF hp hMoment hμ D I o hRS z) _) y₀

/-- **The mark-error tail at fixed phases, as a fourth power.** From the `m`-th power tail of
the mark error at fixed phases, `m ≥ 4`, and the count `|separated tuples| ≤ J^m`. Without separated
tuples the mark error vanishes. -/
theorem markError_fourth_tail (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (hm : 4 ≤ (D.candidates : ℕ)) {A : ℝ} (hA : 0 ≤ A)
    (h019 : (separatedTuples D).Nonempty → ∀ (c : ℤ × ℤ)
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (t : ℝ), 0 < t →
      I.Q F {ω | t < (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)} ≤
        ENNReal.ofReal (((separatedTuples D).card : ℝ) * (A / t) ^ (D.candidates : ℕ)))
    (c : ℤ × ℤ) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (s : ℝ) (hs : 1 ≤ s) :
    I.Q F {ω | s < (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)} ≤
      ENNReal.ofReal ((((markOffsets D.markRadius).card : ℝ) * A) ^ (D.candidates : ℕ) / s ^ 4) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  by_cases hne : (separatedTuples D).Nonempty
  · refine (h019 hne c π s hs0).trans (ENNReal.ofReal_le_ofReal ?_)
    set J : ℕ := (markOffsets D.markRadius).card with hJ
    set m : ℕ := (D.candidates : ℕ) with hm_def
    have hcardle : ((separatedTuples D).card : ℝ) ≤ (J : ℝ) ^ m := by
      have h : (separatedTuples D).card ≤ J ^ m := by
        calc (separatedTuples D).card ≤ (Finset.univ : Finset (Fin m → Fin J)).card :=
              Finset.card_filter_le _ _
          _ = J ^ m := by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast h
    have hsm : s ^ 4 ≤ s ^ m := pow_le_pow_right₀ hs hm
    have hA' : 0 ≤ (A / s) ^ m := by positivity
    calc ((separatedTuples D).card : ℝ) * (A / s) ^ m ≤ (J : ℝ) ^ m * (A / s) ^ m :=
          mul_le_mul_of_nonneg_right hcardle hA'
      _ = ((J : ℝ) * A) ^ m / s ^ m := by rw [div_pow, mul_pow]; ring
      _ ≤ ((J : ℝ) * A) ^ m / s ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsm
  · have hempty : separatedTuples D = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have h0 : ∀ ω, RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) = 0 := by
      intro ω
      unfold RealizedAccess.markError cutEnvelope P4.candidateMaximum
      rw [hempty, Finset.sup_empty]
      rfl
    have hset : {ω | s < (RealizedAccess.markError hPF hp hMoment hμ D I o c
        (withPhases I π ω) : ℝ)} = ∅ := by
      ext ω
      constructor
      · intro h
        have h' : s < (RealizedAccess.markError hPF hp hMoment hμ D I o c
            (withPhases I π ω) : ℝ) := h
        rw [h0 ω, NNReal.coe_zero] at h'
        exact absurd h' (not_lt.2 hs0.le)
      · intro h
        exact absurd h (Set.notMem_empty ω)
    rw [hset, measure_empty]
    exact bot_le

/-- **Fourth-power tail of a template cut-error field.** -/
theorem errTemplate_tail (D : AccessDesign) (I : Run P p S) (o : Fin 2) (RS : ℕ)
    (hm : 4 ≤ (D.candidates : ℕ)) {A : ℝ} (hA : 0 ≤ A)
    (h019 : (separatedTuples D).Nonempty → ∀ (c : ℤ × ℤ)
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (t : ℝ), 0 < t →
      I.Q F {ω | t < (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)} ≤
        ENNReal.ofReal (((separatedTuples D).card : ℝ) * (A / t) ^ (D.candidates : ℕ)))
    (a : CutKeyIndex D (Fin (2 * RS + 1)) → Fin (I.plan.phaseSize : ℕ)) (z : Site) (t : ℝ)
    (ht : 1 ≤ t) :
    I.Q F {ω | t < (errTemplate hPF hp hMoment hμ D I o RS a z ω : ℝ)} ≤
      ENNReal.ofReal (cutTailConstant D A / t ^ 4) := by
  set π := indexedTemplate I (cutKey D (RealizedAccess.keys I o RS) z) a with hπ
  set s := cellBox (siteVec z) D.localRadius with hs_def
  set k : ℝ := (((2 * D.localRadius + 1) * (2 * D.localRadius + 1) : ℕ) : ℝ) with hk_def
  have hk1 : (1 : ℝ) ≤ k := by
    rw [hk_def]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcard : (s.card : ℝ) = k := by rw [hs_def, card_cellBox]
  have hs : s.Nonempty := ⟨siteVec z, by rw [hs_def, mem_cellBox]; simp⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set J : ℕ := (markOffsets D.markRadius).card with hJ
  set B : ℝ := ((J : ℝ) * A) ^ (D.candidates : ℕ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hunion := measure_sum_gt_le (I.Q F) s hs
    (fun z' ω => RealizedAccess.markError hPF hp hMoment hμ D I o z' (withPhases I π ω)) t
  change I.Q F {ω | t < ((∑ z' ∈ s, RealizedAccess.markError hPF hp hMoment hμ D I o z'
    (withPhases I π ω) : ℝ≥0) : ℝ)} ≤ _
  have hA' : 0 ≤ cutTailConstant D A := by unfold cutTailConstant; positivity
  by_cases htk : k ≤ t
  · have hterm (z' : ℤ × ℤ) : I.Q F {ω | t / s.card <
        (RealizedAccess.markError hPF hp hMoment hμ D I o z' (withPhases I π ω) : ℝ)} ≤
        ENNReal.ofReal (B / (t / k) ^ 4) := by
      have h1 : 1 ≤ t / k := by
        rw [le_div_iff₀ (zero_lt_one.trans_le hk1)]
        linarith
      rw [hcard]
      exact markError_fourth_tail hPF hp hMoment hμ D I o hm hA h019 z' π (t / k) h1
    refine hunion.trans ((Finset.sum_le_sum fun z' _ => hterm z').trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [hcard]
    have hk0 : 0 < k := zero_lt_one.trans_le hk1
    have heq : k * (B / (t / k) ^ 4) = k ^ 5 * B / t ^ 4 := by
      field_simp
    rw [heq]
    unfold cutTailConstant
    rw [← hk_def, ← hJ, ← hB]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [pow_pos hk0 5]
  · push Not at htk
    refine le_trans prob_le_one ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by positivity), one_mul]
    unfold cutTailConstant
    rw [← hk_def, ← hJ, ← hB]
    have h4 : t ^ 4 ≤ k ^ 4 := pow_le_pow_left₀ ht0.le htk.le 4
    have h5 : k ^ 4 ≤ k ^ 5 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith [pow_pos (zero_lt_one.trans_le hk1) 5]

/-- **`CutTails` for the realized cut-error field.** -/
theorem cutTails_realized (D : AccessDesign) (I : Run P p S) (o : Fin 2) {RS : ℕ}
    (hRS : RealizedAccess.envelopeRadius D I.plan.H ≤ RS)
    (hmeas : ∀ c, Measurable (RealizedAccess.objective hPF hp hMoment hμ D I o c))
    (hm : 4 ≤ (D.candidates : ℕ)) {A : ℝ} (hA : 0 ≤ A)
    (h019 : (separatedTuples D).Nonempty → ∀ (c : ℤ × ℤ)
      (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (t : ℝ), 0 < t →
      I.Q F {ω | t < (RealizedAccess.markError hPF hp hMoment hμ D I o c (withPhases I π ω) : ℝ)} ≤
        ENNReal.ofReal (((separatedTuples D).card : ℝ) * (A / t) ^ (D.candidates : ℕ))) :
    CutTails (I.Q F) (RealizedAccess.error hPF hp hMoment hμ D I o)
      (Fintype.card (CutKeyIndex D (Fin (2 * RS + 1)) → Fin (I.plan.phaseSize : ℕ)))
      (cutColorCount D RS) (cutTailConstant D A) := by
  let e := Fintype.equivFin (CutKeyIndex D (Fin (2 * RS + 1)) → Fin (I.plan.phaseSize : ℕ))
  refine cutTails_of_local F I (RealizedAccess.error hPF hp hMoment hμ D I o)
    (fun ν z => errTemplate hPF hp hMoment hμ D I o RS (e.symm ν) z)
    (fun _ z => rCutSupport I o D RS z)
    (fun ν z => measurable_errTemplate hPF hp hMoment hμ D I o hRS hmeas (e.symm ν) z)
    (residueColor (cutRadius D RS)) (fun _ z z' hne hc => rCutSupport_disjoint I o D RS hne hc) ?_
    (fun ν z t ht => errTemplate_tail hPF hp hMoment hμ D I o RS hm hA h019 (e.symm ν) z t ht)
  intro z ω
  refine (error_le_templates hPF hp hMoment hμ D I o hRS z ω).trans (le_of_eq ?_)
  exact Fintype.sum_equiv e _ _ fun a => by simp only [Equiv.symm_apply_apply]

/-! ### The reward templates -/

/-- The halo boxes of two sparse tests are disjoint. -/
theorem halo_spacing (D : AccessDesign) (H : ℕ) (t : Fin D.τ) :
    2 * (((D.type t).box + D.margin : ℕ) : ℤ) < ((corridorSpacing D H : ℕ) : ℤ) := by
  have h := envelope_spacing D H t (o := (D.type t).inCell) (Or.inl rfl)
  set M := Finset.univ.sup (fun t : Fin D.τ =>
    (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) with hM
  have hle : (D.type t).box + (D.type t).window +
      ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
      ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
      (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs ≤ M :=
    Finset.le_sup (f := fun t : Fin D.τ =>
      (D.type t).box + (D.type t).window +
        ((D.type t).inCell.1.natAbs + (D.type t).inCell.2.natAbs) +
        ((D.type t).outCell.1.natAbs + (D.type t).outCell.2.natAbs) +
        (D.type t).incoming.index.natAbs + (D.type t).outgoing.index.natAbs) (Finset.mem_univ t)
  have hTd : RealizedAccess.testRadius D H = RealizedAccess.envelopeRadius D H + D.margin +
      D.supportRadius + M + 10 := rfl
  have hT : ((D.type t).box + D.margin : ℕ) ≤ RealizedAccess.testRadius D H := by
    rw [hTd]
    omega
  have hS : ((corridorSpacing D H : ℕ) : ℤ) = 200 * ((RealizedAccess.testRadius D H : ℤ) + 1) := by
    have h' : ((corridorSpacing D H : ℕ) : ℤ) =
        ((200 * (RealizedAccess.testRadius D H + 1) : ℕ) : ℤ) := rfl
    rw [h']
    push_cast
    ring
  have hT' : (((D.type t).box + D.margin : ℕ) : ℤ) ≤ RealizedAccess.testRadius D H := by
    exact_mod_cast hT
  rw [hS]
  linarith

/-- **`TunnelCollection` for the realized reward field.** -/
theorem tunnelCollection_realized (D : AccessDesign) (I : Run P p S) (o : Fin 2)
    (hmeas : ∀ z t, Measurable (RealizedAccess.reward hPF hp hMoment hμ D I o z t))
    (hsame : ∀ (ν : Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) → Fin (I.plan.phaseSize : ℕ))
      (t : Fin D.τ) (v : Fin 2 → Fin (corridorSpacing D I.plan.H : ℕ)) (w w' : Site),
      IdentDistrib (rewardTemplate hPF hp hMoment hμ D I o ν
          (sparseSite (corridorSpacing D I.plan.H) v w) t)
        (rewardTemplate hPF hp hMoment hμ D I o ν (sparseSite (corridorSpacing D I.plan.H) v w') t)
        (I.Q F) (I.Q F))
    {C₀ C₁ : ℝ}
    (hcoll : ∀ (ν : Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) → Fin (I.plan.phaseSize : ℕ))
      (t : Fin D.τ) (v : Fin 2 → Fin (corridorSpacing D I.plan.H : ℕ)) (L : ℝ), 1 ≤ L →
      ∀ x : P4.Plane, (∫⁻ ω, (P4.collectionMaximum siteLattice
        (fun w => rewardTemplate hPF hp hMoment hμ D I o ν
          (sparseSite (corridorSpacing D I.plan.H) v w) t) quadrant 1 L x ω : ℝ≥0∞) ∂I.Q F) ≤
        ENNReal.ofReal (C₀ * L + C₁)) :
    TunnelCollection (I.Q F) (RealizedAccess.reward hPF hp hMoment hμ D I o)
      (Fintype.card (Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) → Fin (I.plan.phaseSize : ℕ)))
      (corridorSpacing D I.plan.H) 1 C₀ C₁ := by
  let e := Fintype.equivFin (Fin (2 * RealizedAccess.testRadius D I.plan.H + 1) →
    Fin (I.plan.phaseSize : ℕ))
  refine ⟨fun ν z t => rewardTemplate hPF hp hMoment hμ D I o (e.symm ν) z t,
    fun ν z t => (hmeas z t).comp (measurable_withPhases I _), fun z t ω => ?_,
    fun ν t v => ⟨?_, fun w w' => hsame _ t v w w', hcoll _ t v⟩⟩
  · refine (le_sum_of_cover I (dependsOn_reward hPF hp hMoment hμ D I o z t)
      (fun a => indexedTemplate I (RealizedAccess.keys I o (RealizedAccess.testRadius D I.plan.H)
        (siteVec z)) a)
      (indexedTemplate_cover I _) ω).trans (le_of_eq ?_)
    exact Fintype.sum_equiv e _ _ fun a => by
      simp only [rewardTemplate, Equiv.symm_apply_apply]
  · have y₀ : I.Ω := Classical.choice (nonempty_of_isProbabilityMeasure (I.Q F))
    let sigma : I.Coord → MeasurableSpace I.Ω :=
      fun i => MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance
    have hσ : ∀ i, sigma i ≤ (inferInstance : MeasurableSpace I.Ω) :=
      fun i => (measurable_pi_apply i).comap_le
    refine P4.iIndepFun_of_disjoint_supports sigma hσ (world_iIndep F I)
      (fun w => RealizedAccess.cell I o ⁻¹' RealizedAccess.testCells D I o (D.type t)
        (sparseSite (corridorSpacing D I.plan.H) v w) ∩ spatialSet I) ?_ _
      (fun w => measurable_observation_of_dependsOn I
        ((hmeas _ t).comp (measurable_withPhases I _))
        (dependsOn_withPhases I (dependsOn_reward hPF hp hMoment hμ D I o _ t) _) y₀)
    intro w w' hne
    have hbox : Disjoint
        (cellBox (siteVec (sparseSite (corridorSpacing D I.plan.H) v w)) ((D.type t).box + D.margin))
        (cellBox (siteVec (sparseSite (corridorSpacing D I.plan.H) v w'))
          ((D.type t).box + D.margin)) := by
      apply disjoint_cellBox
      have h := sparse_far (corridorSpacing D I.plan.H) v hne
      have h' := halo_spacing D I.plan.H t
      linarith
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    exact Finset.disjoint_left.1 hbox hi.1.1 hi'.1.1

/-- **The access tail bound for one template orientation** (the recipe's `lintegral_tailOf_le`). -/
theorem lintegral_selectedTail_realized (D : AccessDesign) (θ : ThinShape) (I : Run P p S)
    (o : Fin 2) (κ : AccessConstants) (hτ : κ.τ = D.τ) (hside : AccessSide κ θ I)
    (hY : TunnelCollection (I.Q F) (RealizedAccess.reward hPF hp hMoment hμ D I o) κ.r κ.S κ.r₀
      κ.C₀ κ.C₁)
    (hE : CutTails (I.Q F) (RealizedAccess.error hPF hp hMoment hμ D I o) κ.r' κ.q κ.A)
    (a : Fin (I.plan.links : ℕ)) :
    ∫⁻ ω, selectedTail θ I.N I.plan.T (RealizedAccess.reward hPF hp hMoment hμ D I o)
        (RealizedAccess.error hPF hp hMoment hμ D I o) ω ∂I.Q F ≤
      ENNReal.ofReal (I.plan.e * I.N) := by
  rcases κ with ⟨g, τ, r, r', S', q, H, c, r₀, C₀, C₁, A, m₀, hr, hr', hH, hc, hr₀, hA⟩
  simp only at hτ
  subst hτ
  exact lintegral_tailOf_le _ θ I _ _ hY hE hside a

end Templates

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
