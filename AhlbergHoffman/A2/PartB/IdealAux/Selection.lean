/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Measurability
public import AhlbergHoffman.A2.PartB.TransferAux.Select.Stage

/-!
# Selecting the infimum inside a fixed ideal cylinder

The ideal need not be closed. Successive least extendible turn digits give a ray in its prefix
closure, and every selected finite prefix is realized by an ideal ray. Analytic projections
give completed-measure measurability; the construction takes Borel versions at each countable
stage. The theorem concerns the lexicographic order inside one fixed cylinder. Identification
with the infimum in the exterior-cut chart requires the separate cylinder-order argument.
-/

@[expose] public section

open MeasureTheory Filter Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

variable {𝒰 : Config → Set (ℕ → ℤ × ℤ)}

/-- An ideal ray can extend a measurable prefix on a null-measurable event. -/
theorem nullMeasurableSet_ideal_ray_prefix (P : Measure Config) [SFinite P]
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (x : ℤ × ℤ) (m : ℕ) {s : Config → ℕ → ℤ × ℤ} (hs : Measurable s) :
    NullMeasurableSet {ω | ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (s ω) m} P := by
  let S : Set (Config × (ℕ → ℤ × ℤ)) :=
    {a | a.2 ∈ 𝒰 a.1 ∧ a.2 ∈ rays a.1 x ∧ AgreeUpTo a.2 (s a.1) m}
  have hS : MeasurableSet S := hm.inter
    ((Transfer.measurableSet_mem_rays measurable_fst measurable_snd x).inter
      (Transfer.measurableSet_agreeUpTo measurable_snd (hs.comp measurable_fst) m))
  have heq : Prod.fst '' S =
      {ω | ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (s ω) m} := by
    ext ω
    simp only [S, mem_image, Prod.exists, mem_ofPred_eq, exists_and_right, exists_eq_right]
  rw [← heq]
  exact nullMeasurableSet_image_fst hS P

/-- Finite prioritized choice from null-measurable tests is a.e. measurable. -/
theorem aemeasurable_chooseCode (P : Measure Config)
    (C : Fin 4 → Config → Prop) (hC : ∀ d, NullMeasurableSet {ω | C d ω} P) :
    AEMeasurable (fun ω => Transfer.chooseCode false (fun d => C d ω)) P := by
  classical
  have hn : NullMeasurable (fun ω => Transfer.chooseCode false (fun d => C d ω)) P := by
    change @Measurable (NullMeasurableSpace Config P) (Fin 4) _ _ _
    simp only [Transfer.chooseCode, Bool.false_eq_true, ↓reduceIte]
    exact Measurable.ite (hC 0) measurable_const <|
      Measurable.ite (hC 1) measurable_const <|
        Measurable.ite (hC 2) measurable_const measurable_const
  exact hn.aemeasurable

/-- A Borel version of one least extendible ideal-prefix step. -/
theorem exists_measurable_ideal_child (P : Measure Config) [SFinite P]
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (x : ℤ × ℤ) (n : ℕ) {s : Config → ℕ → ℤ × ℤ} (hs : Measurable s) :
    ∃ t : Config → ℕ → ℤ × ℤ, Measurable t ∧
      ∀ᵐ ω ∂P, t ω = Transfer.codeChild (s ω) n
        (Transfer.chooseCode false fun d => ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
          AgreeUpTo g (Transfer.codeChild (s ω) n d) (n + 1)) := by
  let C : Fin 4 → Config → Prop := fun d ω =>
    ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g (Transfer.codeChild (s ω) n d) (n + 1)
  have hC (d : Fin 4) : NullMeasurableSet {ω | C d ω} P :=
    nullMeasurableSet_ideal_ray_prefix P hm x (n + 1)
      (Transfer.measurable_codeChild hs measurable_const n)
  have hd := aemeasurable_chooseCode P C hC
  let d := hd.mk (fun ω => Transfer.chooseCode false (fun d => C d ω))
  refine ⟨fun ω => Transfer.codeChild (s ω) n (d ω),
    Transfer.measurable_codeChild hs hd.measurable_mk n, ?_⟩
  filter_upwards [hd.ae_eq_mk] with ω hω
  exact congrArg (Transfer.codeChild (s ω) n) hω.symm

/-- Successive first extendible cylinders select the least ray in the prefix closure of an ideal
inside a fixed cylinder. No closedness of the ideal is assumed. -/
theorem exists_measurable_ideal_cylinder_infimum (P : Measure Config) [SFinite P]
    (hm : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | p.2 ∈ 𝒰 p.1})
    (x : ℤ × ℤ) (p : ℕ → ℤ × ℤ) (m : ℕ) :
    ∃ a : Config → ℕ → ℤ × ℤ, Measurable a ∧
      ∀ᵐ ω ∂P, IsMetricConfig ω →
        (∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g p m) →
        a ω ∈ rays ω x ∧ AgreeUpTo (a ω) p m ∧
          (∀ n, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧ AgreeUpTo g p m ∧ AgreeUpTo g (a ω) n) ∧
          ∀ b ∈ 𝒰 ω, b ∈ rays ω x → AgreeUpTo b p m → rayCode (a ω) ≤ rayCode b := by
  classical
  let M := {s : Config → ℕ → ℤ × ℤ // Measurable s}
  have hn (n : ℕ) (s : M) : ∃ t : M,
      ∀ᵐ ω ∂P, t.1 ω = Transfer.codeChild (s.1 ω) n
        (Transfer.chooseCode false fun d => ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
          AgreeUpTo g (Transfer.codeChild (s.1 ω) n d) (n + 1)) := by
    obtain ⟨t, htm, hte⟩ := exists_measurable_ideal_child P hm x n s.2
    exact ⟨⟨t, htm⟩, hte⟩
  choose next hnext using hn
  let stages : ℕ → M := Nat.rec ⟨fun _ => Transfer.cylinderBase p m, measurable_const⟩
    (fun r s => next (m + r) s)
  let a : Config → ℕ → ℤ × ℤ := fun ω i =>
    if i ≤ m then p i else (stages (i - m)).1 ω i
  have ham : Measurable a := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ≤ m
    · simpa only [a, ite_eq_left hi] using (measurable_const : Measurable (fun _ : Config => p i))
    · simpa only [a, ite_eq_right hi, Function.comp_def] using
        (measurable_pi_apply i).comp (stages (i - m)).2
  refine ⟨a, ham, ?_⟩
  have hsteps : ∀ᵐ ω ∂P, ∀ r, (stages (r + 1)).1 ω =
      Transfer.codeChild ((stages r).1 ω) (m + r)
        (Transfer.chooseCode false fun d => ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
          AgreeUpTo g (Transfer.codeChild ((stages r).1 ω) (m + r) d) (m + r + 1)) := by
    apply ae_all_iff.mpr
    intro r
    exact hnext (m + r) (stages r)
  filter_upwards [hsteps] with ω hstep
  intro hω hseed
  have hstable (r q : ℕ) {i : ℕ} (hi : i ≤ m + r) :
      (stages (r + q)).1 ω i = (stages r).1 ω i := by
    induction q with
    | zero => rfl
    | succ q ih =>
        rw [show r + (q + 1) = (r + q) + 1 by omega, hstep]
        rw [Transfer.codeChild_eq_of_le (by omega)]
        exact ih
  have hsel (r : ℕ) {i : ℕ} (hi : i ≤ m + r) :
      a ω i = (stages r).1 ω i := by
    by_cases him : i ≤ m
    · simp only [a, ite_eq_left him]
      have he := hstable 0 r (i := i) (by omega)
      simpa only [zero_add, stages, Nat.rec_zero, Transfer.cylinderBase, ite_eq_left him] using he.symm
    · simp only [a, ite_eq_right him]
      have hir : i - m ≤ r := by omega
      have he := hstable (i - m) (r - (i - m)) (i := i) (by omega)
      rw [Nat.add_sub_of_le hir] at he
      exact he.symm
  have hagree : AgreeUpTo (a ω) p m := by
    intro i hi
    exact ite_eq_left hi
  have hgood : ∀ r, ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
      AgreeUpTo g ((stages r).1 ω) (m + r) := by
    intro r
    induction r with
    | zero =>
        obtain ⟨g, hgU, hg, hgp⟩ := hseed
        refine ⟨g, hgU, hg, ?_⟩
        intro i hi
        have him : i ≤ m := by omega
        change g i = Transfer.cylinderBase p m i
        rw [Transfer.cylinderBase, ite_eq_left him]
        exact hgp i him
    | succ r ihr =>
        obtain ⟨g, hgU, hg, hgs⟩ := ihr
        let C : Fin 4 → Prop := fun d => ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
          AgreeUpTo g (Transfer.codeChild ((stages r).1 ω) (m + r) d) (m + r + 1)
        have hchild : C (turnDigit g (m + r)) := by
          refine ⟨g, hgU, hg, fun i hi => ?_⟩
          exact (Transfer.codeChild_eq_of_turnDigit (fun i hi => (hgs i hi).symm)
            rfl (Glue.isRay_planar hω.1 hg.2).adj i hi).symm
        have hchosen := Transfer.chooseCode_mem false C ⟨_, hchild⟩
        rw [hstep]
        simpa only [C, Nat.add_assoc] using hchosen
  have hprefix (n : ℕ) : ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
      AgreeUpTo g p m ∧ AgreeUpTo g (a ω) n := by
    obtain ⟨g, hgU, hg, hgs⟩ := hgood n
    have hga : AgreeUpTo g (a ω) (m + n) := by
      intro i hi
      rw [hsel n hi]
      exact hgs i hi
    exact ⟨g, hgU, hg,
      fun i hi => (hga i (by omega)).trans (hagree i hi),
      fun i hi => hga i (by omega)⟩
  have ha : a ω ∈ rays ω x := by
    apply R418.Trap.mem_rays_of_approx
    intro n
    obtain ⟨g, -, hg, -, hga⟩ := hprefix n
    obtain ⟨q, hq, hlen, hqg⟩ := R418.Trap.exists_walk_of_ray hg n
    exact ⟨g n, q, hq, hlen.symm.le, fun i hi => (hqg i hi).trans (hga i hi)⟩
  refine ⟨ha, hagree, hprefix, ?_⟩
  intro b hbU hb hbp
  by_cases hab : a ω = b
  · rw [hab]
  · have hroot : a ω 0 = b 0 := ha.1.trans hb.1.symm
    obtain ⟨hkagree, hksplit⟩ := splitIndex_spec hroot hab
    have hmk : m ≤ splitIndex (a ω) b := by
      by_contra h
      have hlt : splitIndex (a ω) b + 1 ≤ m := by omega
      exact hksplit ((hagree _ hlt).trans (hbp _ hlt).symm)
    let k := splitIndex (a ω) b
    let r := k - m
    have hmr : m + r = k := Nat.add_sub_of_le hmk
    have hsB : ∀ i ≤ k, (stages r).1 ω i = b i := by
      intro i hi
      exact (hsel r (by omega)).symm.trans (hkagree i hi)
    let C : Fin 4 → Prop := fun d => ∃ g ∈ 𝒰 ω, g ∈ rays ω x ∧
      AgreeUpTo g (Transfer.codeChild ((stages r).1 ω) k d) (k + 1)
    have hCb : C (turnDigit b k) := by
      refine ⟨b, hbU, hb, fun i hi => ?_⟩
      exact (Transfer.codeChild_eq_of_turnDigit hsB rfl
        (Glue.isRay_planar hω.1 hb.2).adj i hi).symm
    let d := Transfer.chooseCode false C
    have hchild : ∀ i ≤ k + 1,
        a ω i = Transfer.codeChild ((stages r).1 ω) k d i := by
      intro i hi
      rw [hsel (r + 1) (by omega), hstep, hmr]
    have haDigit : turnDigit (a ω) k = d := by
      calc
        turnDigit (a ω) k = turnDigit (Transfer.codeChild ((stages r).1 ω) k d) k :=
          turnDigit_congr (hchild k (by omega)) (hchild (k + 1) le_rfl)
            (hchild (k - 1) (by omega))
        _ = d := Transfer.turnDigit_codeChild _ _ _
    have hne : turnDigit (a ω) k ≠ turnDigit b k :=
      turnDigit_ne_of (Glue.isRay_planar hω.1 ha.2).adj (Glue.isRay_planar hω.1 hb.2).adj
        hkagree hksplit
    have hle : turnDigit (a ω) k ≤ turnDigit b k := by
      rw [haDigit]
      exact Transfer.chooseCode_min C ⟨_, hCb⟩ hCb
    exact (rayCode_lt_iff_of_split (fun j hj => turnDigit_eq_of_agree hkagree hj) hne).mpr
      (lt_of_le_of_ne hle hne) |>.le

end AhlbergHoffman.A2.PartB.Ideal
