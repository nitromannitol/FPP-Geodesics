/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.AssemblyGeometry
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Greatest indices of line classes -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.StripLimit

/-- An active index is marked exactly when its line has no larger active index. -/
def marked {Ω : Type*} (A : Ω → Set ℤ) (Γ : Ω → ℤ → ℤ → ℤ × ℤ)
    (i : ℤ) : Set Ω :=
  {w | i ∈ A w ∧ ∀ j ∈ A w, i < j → range (Γ w i) ≠ range (Γ w j)}

theorem measurableSet_range_eq {Ω : Type*} [MeasurableSpace Ω]
    {Γ : Ω → ℤ → ℤ → ℤ × ℤ} (hΓ : ∀ i n, Measurable fun w => Γ w i n) (i j : ℤ) :
    MeasurableSet {w | range (Γ w i) = range (Γ w j)} := by
  simp only [Set.ext_iff, mem_range, ofPred_forall]
  apply MeasurableSet.iInter
  intro x
  apply MeasurableSet.iff
  · simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (hΓ i n) measurable_const
  · simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (hΓ j n) measurable_const

theorem measurableSet_marked {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    (hA : ∀ i, MeasurableSet {w | i ∈ A w})
    (hΓ : ∀ i n, Measurable fun w => Γ w i n) (i : ℤ) : MeasurableSet (marked A Γ i) := by
  unfold marked
  apply (hA i).inter
  change MeasurableSet {w | ∀ j ∈ A w, i < j → range (Γ w i) ≠ range (Γ w j)}
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact (hA j).imp ((MeasurableSet.const (i < j)).imp (measurableSet_range_eq hΓ i j).compl)

theorem range_sub_eq_iff (f g : ℤ → ℤ × ℤ) (η : ℤ × ℤ) :
    range (fun n => f n - η) = range (fun n => g n - η) ↔ range f = range g := by
  constructor
  · intro h
    apply Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := h ▸ (show f n - η ∈ range (fun n => f n - η) from ⟨n, rfl⟩)
      exact ⟨m, (sub_left_inj).mp hm⟩
    · rintro _ ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := h.symm ▸ (show g n - η ∈ range (fun n => g n - η) from ⟨n, rfl⟩)
      exact ⟨m, (sub_left_inj).mp hm⟩
  · intro h
    simpa only [← range_comp, Function.comp_def] using
      congrArg (fun s => (fun x => x - η) '' s) h

theorem marked_shift {Ω : Type*} {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    {σ : Ω → Ω} {η : ℤ × ℤ}
    (hA : ∀ w i, i ∈ A (σ w) ↔ i + 1 ∈ A w)
    (hΓ : ∀ w i n, Γ (σ w) i n = Γ w (i + 1) n - η) (w : Ω) (i : ℤ) :
    σ w ∈ marked A Γ i ↔ w ∈ marked A Γ (i + 1) := by
  have he (i j : ℤ) : range (Γ (σ w) i) = range (Γ (σ w) j) ↔
      range (Γ w (i + 1)) = range (Γ w (j + 1)) := by
    simp only [show Γ (σ w) i = (fun n => Γ w (i + 1) n - η) from funext (hΓ w i),
      show Γ (σ w) j = (fun n => Γ w (j + 1) n - η) from funext (hΓ w j), range_sub_eq_iff]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨(hA w i).mp hi, fun j hj hij heq => ?_⟩
    have hj' : j - 1 ∈ A (σ w) := (hA w (j - 1)).mpr (by simpa using hj)
    apply hm (j - 1) hj' (by omega)
    apply (he i (j - 1)).mpr
    simpa only [sub_add_cancel] using heq
  · rintro ⟨hi, hm⟩
    exact ⟨(hA w i).mpr hi, fun j hj hij heq =>
      hm (j + 1) ((hA w j).mp hj) (by omega) ((he i j).mp heq)⟩

theorem marked_ranges_ne {Ω : Type*} {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    {w : Ω} {i j : ℤ} (hi : w ∈ marked A Γ i) (hj : w ∈ marked A Γ j) (hij : i ≠ j) :
    range (Γ w i) ≠ range (Γ w j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hi.2 j hj.1 h
  · exact Ne.symm (hj.2 i hi.1 h)

/-- For order-convex line classes, two different classes force a greatest index of a class. -/
theorem ranges_eq_of_no_marks {Ω : Type*} {A : Ω → Set ℤ} {Γ : Ω → ℤ → ℤ → ℤ × ℤ}
    {w : Ω}
    (hconvex : ∀ i ∈ A w, ∀ j ∈ A w, ∀ l ∈ A w, i < j → j < l →
      range (Γ w i) = range (Γ w l) → range (Γ w i) = range (Γ w j))
    (hmark : ∀ i, w ∉ marked A Γ i) :
    ∀ i ∈ A w, ∀ j ∈ A w, range (Γ w i) = range (Γ w j) := by
  classical
  suffices h : ∀ i ∈ A w, ∀ j ∈ A w, i < j → range (Γ w i) = range (Γ w j) by
    intro i hi j hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i hi j hj hij
    · rfl
    · exact (h j hj i hi hji).symm
  intro i hi j hj hij
  by_contra hne
  let T := (Finset.Icc i j).filter fun k => k ∈ A w ∧ range (Γ w i) = range (Γ w k)
  have hTi : i ∈ T := by simp [T, hi, hij.le]
  obtain ⟨k, hk, hmax⟩ := T.exists_max_image id ⟨i, hTi⟩
  have hk' := Finset.mem_filter.mp hk
  have hkI := Finset.mem_Icc.mp hk'.1
  apply hmark k
  refine ⟨hk'.2.1, fun l hl hkl heq => ?_⟩
  have hil : range (Γ w i) = range (Γ w l) := hk'.2.2.trans heq
  have hlj : l ≤ j := by
    by_contra h
    exact hne (hconvex i hi j hj l hl hij (by omega) hil)
  have hlT : l ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hlj⟩, hl, hil⟩
  have := hmax l hlT
  change l ≤ k at this
  omega

end AhlbergHoffman.A2.PartC.StripLimit
