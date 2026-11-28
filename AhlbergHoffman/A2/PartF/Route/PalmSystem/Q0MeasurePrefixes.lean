/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.BasicMeasurable
public import AhlbergHoffman.A2.Extension.Surface.RealizedSlopesEqSlopeSet
public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.A2.PartD.Route.CodedRays

/-!
# Borel finite-prefix tests for the internal Palm sets

The measurability of the bin family supplies forward-prefix and finite-window
nonemptiness events; a backward prefix is a finite window of negative indices.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem backward_prefix_eq_window (q : ℤ → Vertex) (p : List Vertex) :
    PartD.pathPrefix (fun n : ℕ => q (-(n : ℤ))) p.length = p ↔
      ∀ j ∈ (Finset.univ : Finset (Fin p.length)).image (fun i => -((i.val + 1 : ℕ) : ℤ)),
        q j = p[j.natAbs - 1]?.getD 0 := by
  have hp : PartD.pathPrefix (fun n : ℕ => q (-(n : ℤ))) p.length = p ↔
      ∀ i (hi : i < p.length), q (-((i + 1 : ℕ) : ℤ)) = p[i] := by
    constructor
    · intro h i hi
      have hh := congrArg (fun l : List Vertex => l[i]?) h
      simpa [PartD.pathPrefix, List.getElem?_range hi, List.getElem?_eq_getElem hi] using hh
    · intro h
      apply List.ext_getElem
      · simp [PartD.pathPrefix]
      · intro i hi hj
        simpa only [PartD.getElem_pathPrefix] using h i hj
  rw [hp]
  constructor
  · intro h j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel,
      List.getElem?_eq_getElem i.isLt, Option.getD_some] using h i.val i.isLt
  · intro h i hi
    have hh := h (-((i + 1 : ℕ) : ℤ)) (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hi, Option.getD_some] using hh

theorem measurableSet_backward_prefix_nonempty {μ : PlaneNorm}
    {J : Chart} {Ω : Set Config} {a b : Slope}
    (hwin : ∀ (S : Finset ℤ) (w : ℤ → Vertex), MeasurableSet
      {ω | ω ∈ Ω ∧ ∃ q ∈ Qbi₀ ω 0 (J.openBin μ a b), ∀ j ∈ S, q j = w j})
    (p : List Vertex) : MeasurableSet {ω | ω ∈ Ω ∧
      ∃ q ∈ Qbi₀ ω 0 (J.openBin μ a b),
        PartD.pathPrefix (fun n : ℕ => q (-(n : ℤ))) p.length = p} := by
  simp_rw [backward_prefix_eq_window]
  exact hwin _ _

theorem measurableSet_all_bin_tests {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hQ : Q.Countable) (A : Slope → Slope → Set Config)
    (hA : ∀ a b, IsRationalBin μ Q J a b → MeasurableSet (A a b)) :
    MeasurableSet {z : Config × Slope | ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r z.2 → Chart.r z.2 < Chart.r b → z.1 ∈ A a b} := by
  let B := {ab : Slope × Slope | IsRationalBin μ Q J ab.1 ab.2}
  have hBc : B.Countable := by
    apply (hQ.prod hQ).mono
    intro ab hab
    exact ⟨hab.1, hab.2.2.1⟩
  have hr : Measurable (fun p : Config × Slope => Chart.r p.2) :=
    OneSidedLimitsAux.continuous_r.measurable.comp measurable_snd
  have hm : MeasurableSet (⋂ ab ∈ B, {p : Config × Slope |
      ¬ (Chart.r ab.1 < Chart.r p.2 ∧ Chart.r p.2 < Chart.r ab.2) ∨ p.1 ∈ A ab.1 ab.2}) := by
    apply MeasurableSet.biInter hBc
    intro ab hab
    exact ((measurableSet_lt measurable_const hr).inter
      (measurableSet_lt hr measurable_const)).compl.union ((hA _ _ hab).preimage measurable_fst)
  convert hm using 1
  ext z
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro h ab hab
    by_cases hh : Chart.r ab.1 < Chart.r z.2 ∧ Chart.r z.2 < Chart.r ab.2
    · exact Or.inr (h _ ⟨hab.1, hab.2.1⟩ _ ⟨hab.2.2.1, hab.2.2.2.1⟩ hh.1 hh.2)
    · exact Or.inl hh
  · intro h a ha b hb h₁ h₂
    exact (h (a, b) ⟨ha.1, ha.2, hb.1, hb.2, h₁.trans h₂⟩).resolve_left
      (not_not.mpr ⟨h₁, h₂⟩)

theorem measurableSet_prefix_tests {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hQ : Q.Countable) (A : Slope → Slope → List Vertex → Set Config)
    (hA : ∀ a b, IsRationalBin μ Q J a b → ∀ p, IsSimplePathFrom 0 p →
      MeasurableSet (A a b p))
    {G H : Config × Slope → Ray} (hG : Measurable G) (hH : Measurable H) :
    MeasurableSet {z : Config × Slope | ∃ (m : ℕ) (p : List Vertex),
      1 ≤ m ∧ p.length = m ∧ IsSimplePathFrom 0 p ∧
      p ≠ PartD.pathPrefix (G z) m ∧ p ≠ PartD.pathPrefix (H z) m ∧
      ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
        Chart.r a < Chart.r z.2 → Chart.r z.2 < Chart.r b → z.1 ∈ A a b p} := by
  classical
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun p => ?_
  by_cases hp : 1 ≤ m ∧ p.length = m ∧ IsSimplePathFrom 0 p
  · have hne {g : Config × Slope → Ray} (hg : Measurable g) :
        MeasurableSet {z | p ≠ PartD.pathPrefix (g z) m} := by
      have hm := (PartD.codedRays_measurableSet_pathPrefix_eq
        (fun n => (measurable_pi_apply n).comp hg) p).compl
      rw [hp.2.1] at hm
      convert hm using 1
      ext z
      exact ne_comm
    have hg := hne hG
    have hh := hne hH
    have ht := measurableSet_all_bin_tests hQ (fun a b => A a b p)
      (fun a b hab => hA a b hab p hp.2.2)
    convert hg.inter (hh.inter ht) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff]
    tauto
  · have heq : {z : Config × Slope | 1 ≤ m ∧ p.length = m ∧ IsSimplePathFrom 0 p ∧
        p ≠ PartD.pathPrefix (G z) m ∧ p ≠ PartD.pathPrefix (H z) m ∧
        ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
          Chart.r a < Chart.r z.2 → Chart.r z.2 < Chart.r b → z.1 ∈ A a b p} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      tauto
    rw [heq]
    exact MeasurableSet.empty

end PalmSystemAux
end AhlbergHoffman.A2.PartF
