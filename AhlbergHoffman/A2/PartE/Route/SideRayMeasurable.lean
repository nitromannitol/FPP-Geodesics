/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events

/-!
# Measurability of the rays of the crossing system

The parameter `u_σ(ω)` (`sideTime`), every vertex of the rays `g_n^σ(χ)` and the coalescence classes of the rays
are Borel functions of the state `χ`.

The nearest parameters `t^∓` are Borel in `(ω, t)` for every configuration (not only almost surely): `K(ω)` is the
closure of the sequence `0, 𝔏(ω), τ ω 0, τ ω 1, …` of Borel functions, and for `t ∈ [0, 𝔏(ω)]` the point
`max (K ∩ [0, t])` (resp. `min (K ∩ [t, 𝔏])`) is `t` if `t ∈ K` and the supremum (infimum) of the terms of the
sequence in `[0, t]` (in `[t, 𝔏]`) otherwise (`sideMeas_sSup_closure_inter_Icc`, `sideMeas_sInf_closure_inter_Icc`).
The vertices of a trajectory of the Borel arrow field are an induction on the iteration, and coalescence is a
countable combination of Borel events (`PartB.Transfer.measurableSet_coalesce`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

open Classical in
/-- The nearest lower point of the closure of a sequence, as an explicit formula. -/
theorem sideMeas_sSup_closure_inter_Icc (s : ℕ → ℝ) {a t : ℝ} (ha : a ∈ range s) (hat : a ≤ t) :
    sSup (closure (range s) ∩ Icc a t) =
      if t ∈ closure (range s) then t else ⨆ i, (if s i ∈ Icc a t then s i else a) := by
  have hbdd : BddAbove (closure (range s) ∩ Icc a t) := ⟨t, fun x hx => hx.2.2⟩
  have hmem : ∀ x, x ∈ range s → x ∈ Icc a t → x ∈ closure (range s) ∩ Icc a t :=
    fun x hx hx' => ⟨subset_closure hx, hx'⟩
  have ha' : a ∈ closure (range s) ∩ Icc a t := hmem a ha ⟨le_rfl, hat⟩
  split_ifs with ht
  · exact IsGreatest.csSup_eq ⟨⟨ht, hat, le_rfl⟩, fun x hx => hx.2.2⟩
  · set f : ℕ → ℝ := fun i => if s i ∈ Icc a t then s i else a with hf
    have hfmem : ∀ i, f i ∈ closure (range s) ∩ Icc a t := fun i => by
      simp only [hf]
      split_ifs with h
      · exact hmem _ (mem_range_self i) h
      · exact ha'
    have hfbdd : BddAbove (range f) := ⟨t, by rintro _ ⟨i, rfl⟩; exact (hfmem i).2.2⟩
    apply le_antisymm
    · refine csSup_le ⟨a, ha'⟩ fun x hx => ?_
      have hxt : x < t := lt_of_le_of_ne hx.2.2 (fun h => ht (h ▸ hx.1))
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η := min ε ((t - x) / 2) with hη
      have hηpos : 0 < η := lt_min hε (by linarith)
      obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.1 hx.1 η hηpos
      rw [Real.dist_eq, abs_lt] at hi
      have hηε : η ≤ ε := min_le_left _ _
      have hηt : η ≤ (t - x) / 2 := min_le_right _ _
      have : x - ε ≤ f i := by
        simp only [hf]
        split_ifs with h
        · linarith [hi.1]
        · have : s i < a := by
            by_contra hlt
            exact h ⟨not_lt.1 hlt, by linarith [hi.2]⟩
          linarith [hx.2.1, hi.1]
      have h2 := le_ciSup hfbdd i
      linarith
    · exact ciSup_le fun i => le_csSup hbdd (hfmem i)

open Classical in
/-- The nearest upper point of the closure of a sequence, as an explicit formula. -/
theorem sideMeas_sInf_closure_inter_Icc (s : ℕ → ℝ) {ℓ t : ℝ} (hℓ : ℓ ∈ range s) (htℓ : t ≤ ℓ) :
    sInf (closure (range s) ∩ Icc t ℓ) =
      if t ∈ closure (range s) then t else ⨅ i, (if s i ∈ Icc t ℓ then s i else ℓ) := by
  have hbdd : BddBelow (closure (range s) ∩ Icc t ℓ) := ⟨t, fun x hx => hx.2.1⟩
  have hmem : ∀ x, x ∈ range s → x ∈ Icc t ℓ → x ∈ closure (range s) ∩ Icc t ℓ :=
    fun x hx hx' => ⟨subset_closure hx, hx'⟩
  have hℓ' : ℓ ∈ closure (range s) ∩ Icc t ℓ := hmem ℓ hℓ ⟨htℓ, le_rfl⟩
  split_ifs with ht
  · exact IsLeast.csInf_eq ⟨⟨ht, le_rfl, htℓ⟩, fun x hx => hx.2.1⟩
  · set g : ℕ → ℝ := fun i => if s i ∈ Icc t ℓ then s i else ℓ with hg
    have hgmem : ∀ i, g i ∈ closure (range s) ∩ Icc t ℓ := fun i => by
      simp only [hg]
      split_ifs with h
      · exact hmem _ (mem_range_self i) h
      · exact hℓ'
    have hgbdd : BddBelow (range g) := ⟨t, by rintro _ ⟨i, rfl⟩; exact (hgmem i).2.1⟩
    apply le_antisymm
    · exact le_ciInf fun i => csInf_le hbdd (hgmem i)
    · refine le_csInf ⟨ℓ, hℓ'⟩ fun x hx => ?_
      have hxt : t < x := lt_of_le_of_ne hx.2.1 (fun h => ht (h ▸ hx.1))
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η := min ε ((x - t) / 2) with hη
      have hηpos : 0 < η := lt_min hε (by linarith)
      obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.1 hx.1 η hηpos
      rw [Real.dist_eq, abs_lt] at hi
      have hηε : η ≤ ε := min_le_left _ _
      have hηt : η ≤ (x - t) / 2 := min_le_right _ _
      have : g i ≤ x + ε := by
        simp only [hg]
        split_ifs with h
        · linarith [hi.2]
        · have : ℓ < s i := by
            by_contra hlt
            exact h ⟨by linarith [hi.1], not_lt.1 hlt⟩
          linarith [hx.2.2, hi.2]
      have h2 := ciInf_le hgbdd i
      linarith

/-- The enumeration `0, 𝔏(ω), τ ω 0, τ ω 1, …` of the generating set of `K(ω)`. -/
def sideNodeSeq (D : VarData) (ω : Config) : ℕ → ℝ
  | 0 => 0
  | 1 => D.L ω
  | n + 2 => D.τ ω n

theorem sideMeas_nodes_eq (D : VarData) (ω : Config) :
    D.nodes ω = closure (range (sideNodeSeq D ω)) := by
  unfold VarData.nodes
  congr 1
  ext x
  constructor
  · rintro (rfl | rfl | ⟨n, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨n + 2, rfl⟩
  · rintro ⟨n, rfl⟩
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | n + 2 => exact Or.inr (Or.inr ⟨n, rfl⟩)

theorem sideMeas_measurable_nodeSeq {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (i : ℕ) :
    Measurable (fun p : Config × ℝ => sideNodeSeq D p.1 i) := by
  match i with
  | 0 => exact measurable_const
  | 1 => exact hD.family.length_measurable.comp measurable_fst
  | n + 2 => exact (hD.family.param_measurable n).comp measurable_fst

theorem sideMeas_measurableSet_mem_closure {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    MeasurableSet {p : Config × ℝ | p.2 ∈ closure (range (sideNodeSeq D p.1))} := by
  have : {p : Config × ℝ | p.2 ∈ closure (range (sideNodeSeq D p.1))} =
      ⋂ n : ℕ, ⋃ i : ℕ, {p : Config × ℝ | dist p.2 (sideNodeSeq D p.1 i) < 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_ofPred_eq, Metric.mem_closure_range_iff_nat, mem_iInter, mem_iUnion]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (measurable_snd.dist (sideMeas_measurable_nodeSeq hD i)) measurable_const

open Classical in
theorem sideMeas_measurable_lowerFormula {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    Measurable (fun p : Config × ℝ =>
      if p.2 ∈ closure (range (sideNodeSeq D p.1)) then p.2 else
        ⨆ i, (if sideNodeSeq D p.1 i ∈ Icc 0 p.2 then sideNodeSeq D p.1 i else 0)) := by
  refine Measurable.ite (sideMeas_measurableSet_mem_closure hD) measurable_snd ?_
  refine Measurable.iSup fun i => ?_
  refine Measurable.ite ?_ (sideMeas_measurable_nodeSeq hD i) measurable_const
  exact (measurableSet_le measurable_const (sideMeas_measurable_nodeSeq hD i)).inter
    (measurableSet_le (sideMeas_measurable_nodeSeq hD i) measurable_snd)

open Classical in
theorem sideMeas_measurable_upperFormula {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) :
    Measurable (fun p : Config × ℝ =>
      if p.2 ∈ closure (range (sideNodeSeq D p.1)) then p.2 else
        ⨅ i, (if sideNodeSeq D p.1 i ∈ Icc p.2 (D.L p.1) then sideNodeSeq D p.1 i else D.L p.1)) := by
  refine Measurable.ite (sideMeas_measurableSet_mem_closure hD) measurable_snd ?_
  refine Measurable.iInf fun i => ?_
  refine Measurable.ite ?_ (sideMeas_measurable_nodeSeq hD i)
    (hD.family.length_measurable.comp measurable_fst)
  exact (measurableSet_le measurable_snd (sideMeas_measurable_nodeSeq hD i)).inter
    (measurableSet_le (sideMeas_measurable_nodeSeq hD i)
      (hD.family.length_measurable.comp measurable_fst))

open Classical in
theorem sideMeas_measurable_sideTime {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) (σ : Bool) :
    Measurable (fun ξ : CrossState D => sideTime D ξ σ) := by
  have hc : Measurable (fun ξ : CrossState D => (ξ.ω, ξ.t)) :=
    (crossMeas_measurable_ω D).prodMk (crossMeas_measurable_t D)
  cases σ
  · have : (fun ξ : CrossState D => sideTime D ξ false) = fun ξ =>
        (fun p : Config × ℝ =>
          if p.2 ∈ closure (range (sideNodeSeq D p.1)) then p.2 else
            ⨅ i, (if sideNodeSeq D p.1 i ∈ Icc p.2 (D.L p.1) then sideNodeSeq D p.1 i
              else D.L p.1)) (ξ.ω, ξ.t) := by
      funext ξ
      have h0 := ξ.time_window
      show D.tUpper ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) = _
      unfold VarData.tUpper
      rw [sideMeas_nodes_eq,
        sideMeas_sInf_closure_inter_Icc (sideNodeSeq D ξ.ω)
          (show D.L ξ.ω ∈ range (sideNodeSeq D ξ.ω) from ⟨1, rfl⟩) h0.2.le]
    rw [this]
    exact (sideMeas_measurable_upperFormula hD).comp hc
  · have : (fun ξ : CrossState D => sideTime D ξ true) = fun ξ =>
        (fun p : Config × ℝ =>
          if p.2 ∈ closure (range (sideNodeSeq D p.1)) then p.2 else
            ⨆ i, (if sideNodeSeq D p.1 i ∈ Icc 0 p.2 then sideNodeSeq D p.1 i else 0)) (ξ.ω, ξ.t) := by
      funext ξ
      have h0 := ξ.time_window
      show D.tLower ξ.ω ξ.t (Ioo_subset_Icc_self ξ.time_window) = _
      unfold VarData.tLower
      rw [sideMeas_nodes_eq,
        sideMeas_sSup_closure_inter_Icc (sideNodeSeq D ξ.ω)
          (show (0 : ℝ) ∈ range (sideNodeSeq D ξ.ω) from ⟨0, rfl⟩) h0.1.le]
    rw [this]
    exact (sideMeas_measurable_lowerFormula hD).comp hc

theorem sideMeas_measurable_fieldRay {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} (hG : IsContourGraph P Ga Gb D G)
    {u : CrossState D → ℝ} (hu : Measurable u) {x : CrossState D → Vertex} (hx : Measurable x)
    (k : ℕ) : Measurable (fun ξ : CrossState D => fieldRay G ξ.ω (u ξ) (x ξ) k) := by
  have hGm : Measurable (fun q : CrossState D × Vertex => G q.1.ω (u q.1) q.2) :=
    measurable_from_prod_countable_left fun y =>
      (hG.measurable y).comp ((crossMeas_measurable_ω D).prodMk hu)
  induction k with
  | zero => exact hx
  | succ k ih =>
    have : (fun ξ : CrossState D => fieldRay G ξ.ω (u ξ) (x ξ) (k + 1)) = fun ξ =>
        fieldRay G ξ.ω (u ξ) (x ξ) k + unitStep (G ξ.ω (u ξ) (fieldRay G ξ.ω (u ξ) (x ξ) k)) := by
      funext ξ
      simp only [fieldRay, arrowPath_succ]
    rw [this]
    exact (measurable_of_countable (fun p : Vertex × Fin 4 => p.1 + unitStep p.2)).comp
      (ih.prodMk (hGm.comp (measurable_id.prodMk ih)))

theorem sideMeas_measurable_sideRay {P : Measure Config} {Ga Gb : Config → Vertex → Ray}
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (n : ℤ) (k : ℕ) :
    Measurable (fun ξ : CrossState D => sideRay D G ξ σ n k) := by
  cases σ
  · exact sideMeas_measurable_fieldRay hG (u := fun ξ => sideTime D ξ false)
      (sideMeas_measurable_sideTime hD false) (crossMeas_measurable_xMinus hD n) k
  · exact sideMeas_measurable_fieldRay hG (u := fun ξ => sideTime D ξ true)
      (sideMeas_measurable_sideTime hD true) (crossMeas_measurable_xPlus hD n) k

/-- Measurability of the rays (`measurable_sideRay`). -/
theorem measurable_sideRay_route {P : Measure Config} [IsProbabilityMeasure P]
    {Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) :
    Measurable (fun ξ : CrossState D => sideTime D ξ σ) ∧
      (∀ (n : ℤ) (k : ℕ), Measurable (fun ξ : CrossState D => sideRay D G ξ σ n k)) ∧
      ∀ m n : ℤ, MeasurableSet {ξ : CrossState D |
        Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)} := by
  have hray : ∀ n : ℤ, ∀ k : ℕ, Measurable (fun ξ : CrossState D => sideRay D G ξ σ n k) :=
    sideMeas_measurable_sideRay hD hG σ
  refine ⟨sideMeas_measurable_sideTime hD σ, hray, fun m n => ?_⟩
  exact PartB.Transfer.measurableSet_coalesce (measurable_pi_iff.2 (hray m))
    (measurable_pi_iff.2 (hray n))

end AhlbergHoffman.A2.PartE
