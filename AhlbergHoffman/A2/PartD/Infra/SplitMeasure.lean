/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.CategoryTheory.Countable
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import AhlbergHoffman.A2.PartD.Infra.SplitMeasureUniq

/-!
# Equal-splitting measures on pruned trees

Existence of the law of the history-dependent Markov chain that moves from each extendible history
to a uniformly chosen child (Ionescu-Tulcea construction), with its cylinder masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Preorder
open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

section Exist

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- History (vertices after the root) read off a trajectory up to time `n`. -/
def splitHist (a₀ : α) (n : ℕ) (h : Π _ : Finset.Iic n, α) : List α :=
  (List.range n).map fun i => if hi : i + 1 ≤ n then h ⟨i + 1, Finset.mem_Iic.2 hi⟩ else a₀

/-- One step of the chain from a history `l`. -/
noncomputable def splitStep (ext : List α → Prop) (a₀ : α) (l : List α) : Measure α := by
  classical
  exact if ext l then (({a | ext (l ++ [a])}.ncard : ℝ≥0∞))⁻¹ •
    Measure.count.restrict {a | ext (l ++ [a])} else Measure.dirac a₀

theorem splitStep_prob (ext : List α → Prop) (a₀ : α) (l : List α)
    (hfin : ext l → {a | ext (l ++ [a])}.Finite) (hne : ext l → {a | ext (l ++ [a])}.Nonempty) :
    IsProbabilityMeasure (splitStep ext a₀ l) := by
  classical
  unfold splitStep
  by_cases hl : ext l
  · rw [ite_eq_left hl]
    constructor
    have hS := hfin hl
    have hne' := hne hl
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.count_apply_finite' hS (Set.to_countable _ |>.measurableSet)]
    rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 ((Set.ncard_pos hS).2 hne').ne')
      (ENNReal.natCast_ne_top _)
  · rw [ite_eq_right hl]; infer_instance

omit [Countable α] in
theorem splitStep_singleton (ext : List α → Prop) (a₀ : α) (l : List α) (b : α) (hl : ext l)
    (hb : ext (l ++ [b])) :
    splitStep ext a₀ l {b} = (({a | ext (l ++ [a])}.ncard : ℝ≥0∞))⁻¹ := by
  classical
  unfold splitStep
  rw [ite_eq_left hl, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton b),
    Set.inter_eq_left.2 (by simpa using hb), Measure.count_singleton, smul_eq_mul, mul_one]

theorem splitStep_null (ext : List α → Prop) (a₀ : α) (l : List α) (hl : ext l) :
    splitStep ext a₀ l {b | ¬ ext (l ++ [b])} = 0 := by
  classical
  unfold splitStep
  rw [ite_eq_left hl, Measure.smul_apply, Measure.restrict_apply (Set.to_countable _ |>.measurableSet)]
  have : {b | ¬ ext (l ++ [b])} ∩ {a | ext (l ++ [a])} = ∅ := by
    ext x; simp +contextual
  rw [this]; simp

/-- The kernel of the chain: from a history, the uniform step on its children. -/
noncomputable def splitKernel (ext : List α → Prop) (a₀ : α) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, α) α :=
  Kernel.ofFunOfCountable fun h => splitStep ext a₀ (splitHist a₀ n h)

/-- Cylinder set in the form of the statement. -/
def splitCylSet (a₀ : α) (l : List α) : Set (ℕ → α) :=
  {g | g 0 = a₀ ∧ ∀ i (hi : i < l.length), g (i + 1) = l[i]}

/-- The trajectory-prefix of a list. -/
def splitPt (a₀ : α) (l : List α) : Π _ : Finset.Iic l.length, α :=
  fun i => if (i : ℕ) = 0 then a₀ else l.getD ((i : ℕ) - 1) a₀

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem splitHist_splitPt (a₀ : α) (l : List α) : splitHist a₀ l.length (splitPt a₀ l) = l := by
  apply List.ext_getElem (by simp [splitHist])
  intro i h1 h2
  simp [splitHist, splitPt, List.getElem?_eq_getElem h2, not_le.2 h2]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem splitCylSet_eq (a₀ : α) (l : List α) :
    splitCylSet a₀ l = frestrictLe (π := fun _ => α) l.length ⁻¹' {splitPt a₀ l} := by
  ext g
  simp only [splitCylSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    funext ⟨i, hi⟩
    rcases i with _ | i
    · simpa [splitPt, frestrictLe] using h0
    · have := h1 i (by have := Finset.mem_Iic.1 hi; omega)
      simp [splitPt, frestrictLe, this, List.getElem?_eq_getElem
        (show i < l.length by have := Finset.mem_Iic.1 hi; omega)]
  · intro H
    have H' := fun i (hi : i ≤ l.length) => congrFun H ⟨i, Finset.mem_Iic.2 hi⟩
    refine ⟨by simpa [splitPt, frestrictLe] using H' 0 (Nat.zero_le _), fun i hi => ?_⟩
    have := H' (i + 1) (by omega)
    simpa [splitPt, frestrictLe, List.getElem?_eq_getElem hi] using this

section Chain

variable (ext : List α → Prop) (a₀ : α) [hM : ∀ n, IsMarkovKernel (splitKernel ext a₀ n)]

/-- The law of the chain. -/
noncomputable def splitMeasure : Measure (ℕ → α) :=
  trajMeasure (X := fun _ => α) (Measure.dirac a₀) (splitKernel ext a₀)

instance : IsProbabilityMeasure (splitMeasure ext a₀) := by
  unfold splitMeasure; infer_instance

theorem splitMeasure_map_zero :
    (splitMeasure ext a₀).map (frestrictLe (π := fun _ => α) 0) =
      (Measure.dirac a₀).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => α)).symm := by
  unfold splitMeasure trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop), traj_map_frestrictLe, partialTraj_self]
  simp

theorem splitMeasure_step (n : ℕ) (A : Set (Π _ : Finset.Iic n, α)) (B : Set α) :
    splitMeasure ext a₀ (frestrictLe (π := fun _ => α) n ⁻¹' A ∩ (fun g : ℕ → α => g (n + 1)) ⁻¹' B) =
      ∫⁻ h in A, splitKernel ext a₀ n h B ∂((splitMeasure ext a₀).map (frestrictLe (π := fun _ => α) n)) := by
  have h := map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => α) (μ₀ := Measure.dirac a₀) (κ := splitKernel ext a₀) (a := n)
  have hA : MeasurableSet A := Set.to_countable _ |>.measurableSet
  have hB : MeasurableSet B := Set.to_countable _ |>.measurableSet
  have := congrArg (fun μ => μ (A ×ˢ B)) h
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (by fun_prop) (hA.prod hB)] at this
  exact this.symm

theorem splitCylSet_measurable (l : List α) : MeasurableSet (splitCylSet a₀ l) := by
  rw [splitCylSet_eq]
  exact MeasurableSet.preimage (Set.to_countable _ |>.measurableSet) (by fun_prop)

theorem splitMeasure_cyl_nil : splitMeasure ext a₀ (splitCylSet a₀ []) = 1 := by
  have h0 := splitMeasure_map_zero ext a₀
  rw [splitCylSet_eq]
  have he : (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => α)).symm a₀ = splitPt a₀ [] := by
    funext ⟨i, hi⟩
    have : i = 0 := by simpa using hi
    subst this
    simp [splitPt]
  rw [← Measure.map_apply (by fun_prop) (Set.to_countable _ |>.measurableSet)]
  show (splitMeasure ext a₀).map (frestrictLe (π := fun _ => α) 0) {splitPt a₀ []} = 1
  rw [h0, MeasurableEquiv.map_apply]
  exact Measure.dirac_apply_of_mem he

theorem splitMeasure_cyl_snoc (l : List α) (b : α) :
    splitMeasure ext a₀ (splitCylSet a₀ (l ++ [b])) =
      splitStep ext a₀ l {b} * splitMeasure ext a₀ (splitCylSet a₀ l) := by
  have hset : splitCylSet a₀ (l ++ [b]) =
      frestrictLe (π := fun _ => α) l.length ⁻¹' {splitPt a₀ l} ∩
        (fun g : ℕ → α => g (l.length + 1)) ⁻¹' {b} := by
    rw [← splitCylSet_eq]
    ext g
    simp only [splitCylSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, List.length_append, List.length_singleton]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0, fun i hi => ?_⟩, ?_⟩
      · rw [h1 i (by omega), List.getElem_append_left hi]
      · rw [h1 l.length (by omega)]; simp
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun i hi => ?_⟩
      by_cases hil : i < l.length
      · rw [h1 i hil, List.getElem_append_left hil]
      · have : i = l.length := by omega
        subst this
        rw [h2]; simp
  rw [hset, splitMeasure_step, lintegral_singleton, splitCylSet_eq,
    Measure.map_apply (by fun_prop) (Set.to_countable _ |>.measurableSet)]
  show splitStep ext a₀ (splitHist a₀ l.length (splitPt a₀ l)) {b} * _ = _
  rw [splitHist_splitPt]

theorem splitMeasure_cyl (hpre : ∀ l a, ext (l ++ [a]) → ext l) (l : List α) (hl : ext l) :
    splitMeasure ext a₀ (splitCylSet a₀ l) =
      ∏ j ∈ Finset.range l.length, (({a | ext (l.take j ++ [a])}.ncard : ℝ≥0∞))⁻¹ := by
  induction l using List.reverseRecOn with
  | nil => simpa using splitMeasure_cyl_nil ext a₀
  | append_singleton l b ih =>
    rw [splitMeasure_cyl_snoc, ih (hpre l b hl), splitStep_singleton ext a₀ l b (hpre l b hl) hl,
      List.length_append, List.length_singleton, Finset.prod_range_succ, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [List.take_append_of_le_length (Finset.mem_range.1 hj).le]
    · rw [List.take_append_of_le_length le_rfl, List.take_length]

theorem splitMeasure_pair (n : ℕ) (T : Set ((Π _ : Finset.Iic n, α) × α)) :
    splitMeasure ext a₀ ((fun g : ℕ → α => (frestrictLe (π := fun _ => α) n g, g (n + 1))) ⁻¹' T) =
      ∫⁻ h, splitKernel ext a₀ n h (Prod.mk h ⁻¹' T)
        ∂((splitMeasure ext a₀).map (frestrictLe (π := fun _ => α) n)) := by
  have h := map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => α) (μ₀ := Measure.dirac a₀) (κ := splitKernel ext a₀) (a := n)
  have hT : MeasurableSet T := Set.to_countable _ |>.measurableSet
  have := congrArg (fun μ => μ T) h
  rw [Measure.compProd_apply hT, Measure.map_apply (by fun_prop) hT] at this
  exact this.symm

/-- The trajectory prefix as a list. -/
def splitPref (g : ℕ → α) (n : ℕ) : List α := (List.range n).map fun i => g (i + 1)

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem splitHist_frestrictLe (a₀ : α) (n : ℕ) (g : ℕ → α) :
    splitHist a₀ n (frestrictLe (π := fun _ => α) n g) = splitPref g n := by
  unfold splitHist splitPref
  refine List.map_congr_left fun i hi => ?_
  have : i + 1 ≤ n := by have := List.mem_range.1 hi; omega
  simp [this, frestrictLe]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem splitPref_succ (g : ℕ → α) (n : ℕ) :
    splitPref g (n + 1) = splitPref g n ++ [g (n + 1)] := by
  simp [splitPref, List.range_succ]

theorem splitMeasure_support (hnil : ext []) :
    splitMeasure ext a₀ {g : ℕ → α | g 0 = a₀ ∧ ∀ n : ℕ, ext (splitPref g n)}ᶜ = 0 := by
  have hE : ∀ k : ℕ, splitMeasure ext a₀ {g : ℕ → α | ext (splitPref g k) ∧ ¬ ext (splitPref g (k + 1))} = 0 := by
    intro k
    let T : Set ((Π _ : Finset.Iic k, α) × α) :=
      {p | ext (splitHist a₀ k p.1) ∧ ¬ ext (splitHist a₀ k p.1 ++ [p.2])}
    have : {g : ℕ → α | ext (splitPref g k) ∧ ¬ ext (splitPref g (k + 1))} =
        (fun g : ℕ → α => (frestrictLe (π := fun _ => α) k g, g (k + 1))) ⁻¹' T := by
      ext g
      simp [T, splitHist_frestrictLe, splitPref_succ]
    rw [this, splitMeasure_pair]
    have h0 : ∀ h : Π _ : Finset.Iic k, α, splitKernel ext a₀ k h (Prod.mk h ⁻¹' T) = 0 := by
      intro h
      show splitStep ext a₀ (splitHist a₀ k h) _ = 0
      by_cases hh : ext (splitHist a₀ k h)
      · have := splitStep_null ext a₀ _ hh
        convert this using 2
        ext b; simp [T, hh]
      · have : Prod.mk h ⁻¹' T = ∅ := by ext b; simp [T, hh]
        rw [this]; simp
    simp [h0]
  have h1 : splitMeasure ext a₀ (splitCylSet a₀ [])ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (splitCylSet_measurable a₀ [])]
    exact splitMeasure_cyl_nil ext a₀
  refine measure_mono_null (t := (splitCylSet a₀ [])ᶜ ∪ ⋃ k : ℕ,
    {g : ℕ → α | ext (splitPref g k) ∧ ¬ ext (splitPref g (k + 1))}) ?_
    (measure_union_null h1 (measure_iUnion_null hE))
  intro g hg
  by_cases h0 : g 0 = a₀
  · right
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall] at hg
    obtain ⟨n, hn⟩ := hg h0
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hcon
    have : ∀ k, ext (splitPref g k) := by
      intro k
      induction k with
      | zero => simpa [splitPref] using hnil
      | succ k ih => exact hcon k ih
    exact hn (this n)
  · left
    simp [splitCylSet, h0]
end Chain

end Exist

theorem exists_equalSplit_measure {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a₀ : α) (ext : List α → Prop) (hnil : ext [])
    (hpre : ∀ l a, ext (l ++ [a]) → ext l)
    (hfin : ∀ l, ext l → {a | ext (l ++ [a])}.Finite)
    (hne : ∀ l, ext l → {a | ext (l ++ [a])}.Nonempty) :
    ∃ m : Measure (ℕ → α), IsProbabilityMeasure m ∧
      m {g | g 0 = a₀ ∧ ∀ n : ℕ, ext ((List.range n).map fun i => g (i + 1))}ᶜ = 0 ∧
      ∀ l, ext l → m {g | g 0 = a₀ ∧ ∀ i (hi : i < l.length), g (i + 1) = l[i]} =
        ∏ j ∈ Finset.range l.length, (({a | ext (l.take j ++ [a])}.ncard : ℝ≥0∞))⁻¹ := by
  have : ∀ n, IsMarkovKernel (splitKernel ext a₀ n) := fun n =>
    ⟨fun h => splitStep_prob ext a₀ _ (hfin _) (hne _)⟩
  exact ⟨splitMeasure ext a₀, inferInstance, splitMeasure_support ext a₀ hnil,
    fun l hl => splitMeasure_cyl ext a₀ hpre l hl⟩

end AhlbergHoffman.A2.PartD
