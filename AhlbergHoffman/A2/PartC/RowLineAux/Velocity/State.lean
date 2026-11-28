/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.MeasurableLine
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Ergodic
public import AhlbergHoffman.A2.PartC.PackingAux.Sublinear.Selection

/-! # A countable-coordinate space for the environment and the single line -/

@[expose] public section

open MeasureTheory Set Filter Classical
open scoped Topology

namespace AhlbergHoffman.A2.PartC.RowVelocity

def occupied (s : LineState) : Set (ℤ × ℤ) := {x | s.2 x = true}

def singleLineStates : Set LineState :=
  range (fun p : {p : LineData // IsCanonicalLine p} => forgetLine p.1)

theorem singleLineStates_measurable : MeasurableSet singleLineStates :=
  measurableSet_singleLineStates

theorem selectedLine_on_single {s : LineState} (hs : s ∈ singleLineStates) :
    (∀ e : Edge, 0 < s.1 e) ∧
      (∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic s.1 p) ∧
      IsBigeodesic s.1 (selectedLine s) ∧ range (selectedLine s) = occupied s := by
  obtain ⟨p, rfl⟩ := hs
  rw [selectedLine_forget p.2]
  refine ⟨p.2.1, p.2.2.1, p.2.2.2.1, ?_⟩
  ext x
  simp only [occupied, forgetLine, mem_ofPred_eq, ite_eq_left_iff, Bool.false_eq_true,
    imp_false, not_not]

noncomputable def stateCode {X : Type*} (π : X → Config) (L : X → Set (ℤ × ℤ))
    (w : X) : LineState := (π w, fun x => if x ∈ L w then true else false)

theorem measurable_stateCode {X : Type*} [MeasurableSpace X] {π : X → Config}
    (hπ : Measurable π) {L : X → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w}) :
    Measurable (stateCode π L) :=
  hπ.prodMk (Measurable.of_eval fun x => Measurable.ite (hLm x) measurable_const measurable_const)

theorem occupied_stateCode {X : Type*} (π : X → Config) (L : X → Set (ℤ × ℤ)) (w : X) :
    occupied (stateCode π L w) = L w := by
  ext x
  simp only [occupied, stateCode, mem_ofPred_eq, ite_eq_left_iff, Bool.false_eq_true,
    imp_false, not_not]

noncomputable def stateShift (z : ℤ × ℤ) (s : LineState) : LineState :=
  (R418.envAct z s.1, fun x => s.2 (x + z))

theorem measurable_stateShift (z : ℤ × ℤ) : Measurable (stateShift z) :=
  ((Shape.shift z).measurable.comp measurable_fst).prodMk
    (Measurable.of_eval fun x => (measurable_pi_apply (x + z)).comp measurable_snd)

theorem measurable_stateShift_eval :
    Measurable (fun p : LineState × (ℤ × ℤ) => stateShift p.2 p.1) :=
  measurable_from_prod_countable_left fun z : ℤ × ℤ => measurable_stateShift z

theorem measurable_envAct_eval :
    Measurable (fun p : Config × (ℤ × ℤ) => R418.envAct p.2 p.1) :=
  measurable_from_prod_countable_left fun z : ℤ × ℤ => (Shape.shift z).measurable

theorem measurable_stateShift_comp {X : Type*} [MeasurableSpace X]
    {s : X → LineState} {z : X → ℤ × ℤ} (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun x => stateShift (z x) (s x)) := by
  simpa only [Function.comp_def] using measurable_stateShift_eval.comp (hs.prodMk hz)

theorem measurable_envAct_comp {X : Type*} [MeasurableSpace X]
    {ω : X → Config} {z : X → ℤ × ℤ} (hω : Measurable ω) (hz : Measurable z) :
    Measurable (fun x => R418.envAct (z x) (ω x)) := by
  simpa only [Function.comp_def] using measurable_envAct_eval.comp (hω.prodMk hz)

theorem stateShift_zero (s : LineState) : stateShift 0 s = s := by
  apply Prod.ext
  · exact Shape.shift_zero s.1
  · funext x
    simp only [stateShift, add_zero]

theorem stateShift_add (z v : ℤ × ℤ) (s : LineState) :
    stateShift z (stateShift v s) = stateShift (z + v) s := by
  apply Prod.ext
  · change Shape.shift z (Shape.shift v s.1) = Shape.shift (z + v) s.1
    rw [Shape.shift_shift, add_comm]
  · funext x
    change s.2 ((x + z) + v) = s.2 (x + (z + v))
    rw [add_assoc]

noncomputable def stateShiftEquiv (z : ℤ × ℤ) : LineState ≃ᵐ LineState where
  toFun := stateShift z
  invFun := stateShift (-z)
  left_inv s := by rw [stateShift_add, neg_add_cancel, stateShift_zero]
  right_inv s := by rw [stateShift_add, add_neg_cancel, stateShift_zero]
  measurable_toFun := measurable_stateShift z
  measurable_invFun := measurable_stateShift (-z)

theorem occupied_stateShift (z : ℤ × ℤ) (s : LineState) (x : ℤ × ℤ) :
    x ∈ occupied (stateShift z s) ↔ x + z ∈ occupied s := Iff.rfl

theorem stateCode_shift {X : Type*} {π : X → Config} {L : X → Set (ℤ × ℤ)}
    {σ : X → X} {η : ℤ × ℤ}
    (hπσ : ∀ w, π (σ w) = latticeShift η (π w))
    (hL : ∀ w x, x ∈ L (σ w) ↔ x + η ∈ L w) (w : X) :
    stateCode π L (σ w) = stateShift η (stateCode π L w) := by
  apply Prod.ext
  · change π (σ w) = R418.envAct η (π w)
    simpa only [latticeShift_eq_shift] using hπσ w
  · funext x
    change (if x ∈ L (σ w) then true else false) = (if x + η ∈ L w then true else false)
    rw [hL]

theorem measurePreserving_stateCode_shift {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {σ : X → X} (hσ : MeasurePreserving σ Q Q) {π : X → Config} (hπ : Measurable π)
    {L : X → Set (ℤ × ℤ)} (hLm : ∀ x, MeasurableSet {w | x ∈ L w}) {η : ℤ × ℤ}
    (hπσ : ∀ w, π (σ w) = latticeShift η (π w))
    (hL : ∀ w x, x ∈ L (σ w) ↔ x + η ∈ L w) :
    MeasurePreserving (stateShift η) (Q.map (stateCode π L)) (Q.map (stateCode π L)) := by
  have hm := measurable_stateCode hπ hLm
  refine ⟨measurable_stateShift η, ?_⟩
  rw [Measure.map_map (measurable_stateShift η) hm]
  have he : stateShift η ∘ stateCode π L = stateCode π L ∘ σ :=
    funext fun w => (stateCode_shift hπσ hL w).symm
  rw [he, ← Measure.map_map hm hσ.measurable, hσ.map_eq]

theorem measurePreserving_stateShift_zsmul {ν : Measure LineState} {η : ℤ × ℤ}
    (hη : MeasurePreserving (stateShift η) ν ν) (j : ℤ) :
    MeasurePreserving (stateShift (j • η)) ν ν := by
  have hnat (n : ℕ) : MeasurePreserving (stateShift ((n : ℤ) • η)) ν ν := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_smul, show stateShift 0 = id from funext stateShift_zero]
      exact MeasurePreserving.id ν
    | succ n ih =>
      convert hη.comp ih using 1
      funext s
      rw [Function.comp_apply, stateShift_add, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        add_comm]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact hnat n
  · rw [neg_smul]
    have hh := (hnat n).symm (stateShiftEquiv ((n : ℤ) • η))
    change MeasurePreserving (stateShift (-((n : ℤ) • η))) ν ν at hh
    exact hh

def goodState : Set LineState := {s | occupied s = ∅} ∪ singleLineStates

theorem measurableSet_goodState : MeasurableSet goodState := by
  have hm : MeasurableSet {s : LineState | occupied s = ∅} := by
    have he : {s : LineState | occupied s = ∅} = ⋂ x, {s | s.2 x ≠ true} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, occupied, eq_empty_iff_forall_notMem]
    rw [he]
    exact MeasurableSet.iInter fun x =>
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const).compl
  exact hm.union singleLineStates_measurable

theorem ae_stateCode_good {X : Type*} [MeasurableSpace X] {Q : Measure X}
    {π : X → Config} (hπ : Measurable π) {L : X → Set (ℤ × ℤ)}
    (hLm : ∀ x, MeasurableSet {w | x ∈ L w})
    (hmetric : ∀ᵐ w ∂Q, IsMetricConfig (π w))
    (hsingle : ∀ᵐ w ∂Q, L w = ∅ ∨ ∃ ℓ : ℤ → ℤ × ℤ,
      IsBigeodesic (π w) ℓ ∧ L w = range ℓ) :
    ∀ᵐ s ∂Q.map (stateCode π L), s ∈ goodState := by
  apply (ae_map_iff (measurable_stateCode hπ hLm).aemeasurable measurableSet_goodState).2
  filter_upwards [hmetric, hsingle] with w hw hsingle
  rcases hsingle with he | ⟨ℓ, hℓ, hr⟩
  · apply Or.inl
    change occupied (stateCode π L w) = ∅
    rw [occupied_stateCode, he]
  · obtain ⟨k, hk, hkr⟩ := exists_canonicalLine hw.1 hw.2.2 hℓ
    apply Or.inr
    refine ⟨⟨(π w, k), hk⟩, ?_⟩
    change (π w, fun x => if x ∈ range k then true else false) =
      (π w, fun x => if x ∈ L w then true else false)
    rw [hkr, hr]

/-- Make the good-state event invariant under every integer power of the one available shift. -/
theorem exists_invariant_good {ν : Measure LineState} {η : ℤ × ℤ}
    (hη : MeasurePreserving (stateShift η) ν ν) (hg : ∀ᵐ s ∂ν, s ∈ goodState) :
    ∃ H : Set LineState, MeasurableSet H ∧ (∀ᵐ s ∂ν, s ∈ H) ∧ H ⊆ goodState ∧
      ∀ (j : ℤ) (s : LineState), stateShift (j • η) s ∈ H ↔ s ∈ H := by
  let H : Set LineState := ⋂ j : ℤ, stateShift (j • η) ⁻¹' goodState
  have hHm : MeasurableSet H := MeasurableSet.iInter fun j =>
    measurableSet_goodState.preimage (measurable_stateShift _)
  have hfull : ∀ᵐ s ∂ν, s ∈ H := by
    have hh := ae_all_iff.2 fun j : ℤ =>
      (measurePreserving_stateShift_zsmul hη j).quasiMeasurePreserving.ae hg
    simpa only [H, mem_iInter, mem_preimage] using hh
  refine ⟨H, hHm, hfull, ?_, ?_⟩
  · intro s hs
    have hh := mem_iInter.1 hs 0
    simpa only [mem_preimage, zero_smul, stateShift_zero] using hh
  · intro j s
    simp only [H, mem_iInter, mem_preimage, stateShift_add, ← add_smul]
    constructor
    · intro hs k
      simpa only [sub_add_cancel] using hs (k - j)
    · intro hs k
      exact hs (k + j)

end AhlbergHoffman.A2.PartC.RowVelocity
