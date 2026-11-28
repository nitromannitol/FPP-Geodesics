/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxMeasurable

/-!
# Measurability of coalescence, the cut order and codes (sub-lemma S6)

Coalescence and the cut order `EndsLE` of measurable families of paths are Borel events, and the code
event of a prefix is Borel.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

private theorem psiMeas_coord {α : Type*} [MeasurableSpace α] {f : α → ℕ → ℤ × ℤ}
    (hf : Measurable f) (k : ℕ) : Measurable fun a => f a k :=
  (measurable_pi_apply k).comp hf

theorem measurableSet_coalesce_comp {α : Type*} [MeasurableSpace α] {f g : α → ℕ → ℤ × ℤ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {a | Coalesce (f a) (g a)} := by
  unfold Coalesce
  have : {a | ∃ i j : ℕ, ∀ k : ℕ, f a (i + k) = g a (j + k)} =
      ⋃ i : ℕ, ⋃ j : ℕ, ⋂ k : ℕ, {a | f a (i + k) = g a (j + k)} := by
    ext a; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k =>
    measurableSet_eq_fun (psiMeas_coord hf _) (psiMeas_coord hg _)

theorem measurableSet_endsLE_comp {α : Type*} [MeasurableSpace α] {e f g : α → ℕ → ℤ × ℤ}
    (he : Measurable e) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | EndsLE (e a) (f a) (g a)} := by
  unfold EndsLE
  exact (measurableSet_coalesce_comp hf hg).union
    ((measurableSet_coalesce_comp hf he).union (PartA.measurableSet_endsCCW he hf hg))

theorem measurableSet_code (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) :
    MeasurableSet {ω : Config | 1 ≤ Q.length ∧ (cyl ω v Q).Nonempty ∧
      Q ≠ pathPrefix (Gm ω v) Q.length} := by
  by_cases h1 : 1 ≤ Q.length
  · have hne : MeasurableSet {ω : Config | (cyl ω v Q).Nonempty} := by
      convert measurableSet_setOf_exists_ray_prefix v Q using 1
      ext ω
      exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.1, hg.2⟩, fun ⟨g, hg, h⟩ => ⟨g, hg, h⟩⟩
    have hpre : MeasurableSet {ω : Config | Q ≠ pathPrefix (Gm ω v) Q.length} := by
      have : {ω : Config | Q ≠ pathPrefix (Gm ω v) Q.length} =
          (⋂ i : Fin Q.length, {ω : Config | Gm ω v (i + 1) = Q[i]})ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter, not_forall]
        constructor
        · intro h
          by_contra hc
          push Not at hc
          exact h (List.ext_getElem (by simp) fun i hi _ => by
            simpa [getElem_pathPrefix] using (hc ⟨i, hi⟩).symm)
        · rintro ⟨i, hi⟩ h
          apply hi
          have := congrArg (fun l => l[(i : ℕ)]?) h
          simp [pathPrefix] at this
          simpa using this.symm
      rw [this]
      refine (MeasurableSet.iInter fun i => ?_).compl
      exact measurableSet_eq_fun (hGm v _) measurable_const
    convert hne.inter hpre using 1
    ext ω
    simp [h1]
  · convert MeasurableSet.empty using 1
    ext ω
    simp [h1]

end AhlbergHoffman.A2.PartD
