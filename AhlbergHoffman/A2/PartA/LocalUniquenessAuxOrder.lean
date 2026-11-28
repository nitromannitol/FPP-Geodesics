/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.LabelAuxUnique
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Approaching one side of a point in a compact circularly ordered set

There is either a strictly ordered skeleton sequence tending to the point, or
an empty open arc ending there. The assertion also applies to the reverse order.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- A one-sided skeleton accumulation yields a deterministic strictly monotone
sequence. Otherwise compactness supplies the adjacent complementary interval. -/
theorem exists_sequence_or_empty_arc {α : Type*} [MetricSpace α]
    (C : α → α → α → Prop)
    (hrot : ∀ {a b c}, C a b c → C b c a)
    (htrans : ∀ {a b c d}, C a b c → C a c d → C a b d)
    (hirr : ∀ a b, ¬ C a b a)
    (hopen : ∀ a b, IsOpen {x | C a x b})
    {D Q : Set α} (hD : IsCompact D) (hQD : Q ⊆ D) (hdense : D ⊆ closure Q)
    (htotal : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → a ≠ c →
      C a b c ∨ C a c b)
    {q r : α} (hq : q ∈ Q) (hr : r ∈ D) (hqr : q ≠ r) :
    (∃ s : ℕ → α, (∀ n, s n ∈ Q ∧ C q (s n) r) ∧
      (∀ n, C (s n) (s (n + 1)) r) ∧ Tendsto s atTop (𝓝 r)) ∨
    ∃ a ∈ D, a ≠ r ∧ (a = q ∨ C q a r) ∧ ∀ b ∈ D, ¬ C a b r := by
  classical
  let A : Set α := {a | a ∈ Q ∧ C q a r}
  by_cases hacc : r ∈ closure A
  · left
    have hnext (n : ℕ) (a : A) :
        ∃ b : A, C a b r ∧ dist (b : α) r < 1 / ((n : ℝ) + 1) := by
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hU : IsOpen ({x | C a x q} ∩ Metric.ball r (1 / ((n : ℝ) + 1))) :=
        (hopen a q).inter Metric.isOpen_ball
      have hrU : r ∈ {x | C a x q} ∩ Metric.ball r (1 / ((n : ℝ) + 1)) :=
        ⟨hrot a.2.2, Metric.mem_ball_self hε⟩
      obtain ⟨b, hbU, hbA⟩ := mem_closure_iff.mp hacc _ hU hrU
      refine ⟨⟨b, hbA⟩, ?_, hbU.2⟩
      exact hrot (hrot (htrans (hrot hbA.2) (hrot hbU.1)))
    obtain ⟨a, ha⟩ := closure_nonempty_iff.mp (show (closure A).Nonempty from ⟨r, hacc⟩)
    let s : ℕ → A := fun n => Nat.rec ⟨a, ha⟩
      (fun n a => Classical.choose (hnext n a)) n
    have hs (n : ℕ) : s (n + 1) = Classical.choose (hnext n (s n)) := rfl
    have hstep (n : ℕ) : C (s n).1 (s (n + 1)).1 r ∧
        dist (s (n + 1)).1 r < 1 / ((n : ℝ) + 1) := by
      rw [hs]
      exact Classical.choose_spec (hnext n (s n))
    refine ⟨fun n => (s (n + 1)).1, fun n => (s (n + 1)).2,
      fun n => (hstep (n + 1)).1, ?_⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hstep n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · right
    let B : Set α := insert q A
    let K : Set α := closure B
    have hBD : B ⊆ D := by
      rintro a (rfl | ha)
      · exact hQD hq
      · exact hQD ha.1
    have hKD : K ⊆ D := closure_minimal hBD hD.isClosed
    have hK : IsCompact K := hD.of_isClosed_subset isClosed_closure hKD
    have hrK : r ∉ K := by
      simpa only [K, B, show insert q A = {q} ∪ A from rfl, closure_union, isClosed_singleton.closure_eq,
        mem_union, mem_singleton_iff, not_or] using
        And.intro hqr.symm hacc
    let T : B → Set α := fun a => {x | ¬ C r x a}
    have hT (a : B) : IsClosed (T a) := (hopen r a).isClosed_compl
    have hfin (F : Finset B) : (K ∩ ⋂ a ∈ F, T a).Nonempty := by
      let F' := insert (⟨q, mem_insert q A⟩ : B) F
      obtain ⟨a, ha, hmax⟩ := exists_finset_min_of_trans
        (fun a b : B => C b a r)
        (fun a ho => hirr a r (hrot ho))
        (fun a b c hba hcb => hrot
          (htrans (hrot (hrot hcb)) (hrot (hrot hba))))
        F' ⟨_, Finset.mem_insert_self _ _⟩
      refine ⟨a, subset_closure a.2, mem_iInter₂.mpr ?_⟩
      intro b hb ho
      exact hmax b (Finset.mem_insert_of_mem hb) (hrot ho)
    obtain ⟨a, haK, haT⟩ := hK.inter_iInter_nonempty T hT hfin
    have haD := hKD haK
    have har : a ≠ r := fun he => hrK (he ▸ haK)
    have hqa : a = q ∨ C q a r := by
      by_cases haq : a = q
      · exact Or.inl haq
      · right
        rcases htotal q (hQD hq) a haD r hr (Ne.symm haq) har hqr with ho | ho
        · exact ho
        · exact False.elim (mem_iInter.mp haT ⟨q, mem_insert q A⟩ (hrot ho))
    refine ⟨a, haD, har, hqa, ?_⟩
    intro b hb hab
    obtain ⟨z, hz, hzQ⟩ := mem_closure_iff.mp (hdense hb) _ (hopen a r) hab
    have hzA : z ∈ B := by
      by_cases hzq : z = q
      · exact Or.inl hzq
      · right
        have hzr : z ≠ r := by
          intro he
          rw [he] at hz
          exact hirr r a (hrot (hrot hz))
        rcases htotal q (hQD hq) z (hQD hzQ) r hr (Ne.symm hzq) hzr hqr with ho | ho
        · exact ⟨hzQ, ho⟩
        · exact False.elim (mem_iInter.mp haT ⟨q, mem_insert q A⟩
            (htrans (hrot (hrot hz)) (hrot ho)))
    exact mem_iInter.mp haT ⟨z, hzA⟩ (hrot (hrot hz))

end AhlbergHoffman.A2.PartA
