/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassVariationAuxPairs
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ClassVariationAuxRange

/-!
# Summing finite tests over distinct slope classes
-/

public section

open Set

namespace AhlbergHoffman.A2.EndBoundary

/-- Finite lists chosen in distinct extreme slope classes obey the `8T` bound. -/
lemma classVariation_sum_lists_le {κ : Type*} [Fintype κ] {α : κ → Type*}
    [∀ c, Nonempty (α c)] {μ : PlaneNorm} {ω : Config} (hω : IsMetricConfig ω)
    (H : (c : κ) → α c → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : (c : κ) → α c → ℤ × ℤ → ℤ × ℤ → ℝ) (r : κ → Plane →L[ℝ] ℝ)
    (hH : ∀ c i, IsRepresentedEnd ω (H c i))
    (hB : ∀ c i, IsBusemann ω (H c i 0) (B c i))
    (hr : ∀ c, r c ∈ extremeSlopes μ) (hl : ∀ c i, BusemannLinearTo ω (H c i 0) (r c))
    (hinj : Function.Injective r) (l : (c : κ) → List (α c))
    (hccw : ∀ c, IsCCWEndList ((l c).map fun i => H c i 0)) (x y : ℤ × ℤ) :
    ∑ c, ENNReal.ofReal ((((l c).zip ((l c).rotate 1)).map
      fun p => |B c p.2 x y - B c p.1 x y|).sum) ≤
      8 * ENNReal.ofReal (passageTime ω x y : ℝ) := by
  classical
  have hp (c : κ) : ∃ a b : α c,
      ((((l c).zip ((l c).rotate 1)).map fun p => |B c p.2 x y - B c p.1 x y|).sum) ≤
        2 * |B c b x y - B c a x y| := by
    by_cases he : l c = []
    · exact ⟨Classical.choice inferInstance, Classical.choice inferInstance, by simp [he]⟩
    · obtain ⟨a, _, b, _, hab⟩ :=
        classVariation_list_le_pair hω (H c) (B c) (hH c) (hB c) (l c) he (hccw c) x y
      exact ⟨a, b, hab⟩
  choose a b hab using hp
  let pick (p : κ × Bool) : α p.1 := if p.2 then b p.1 else a p.1
  have hg (p : κ × Bool) : H p.1 (pick p) 0 ∈ rays ω (H p.1 (pick p) 0 0) := by
    rw [(hH p.1 (pick p)).apply_zero 0]
    exact (hH p.1 (pick p)).mem_rays 0
  have hs := classVariation_sum_pairs_le' hω (fun p => H p.1 (pick p) 0)
    (fun p => B p.1 (pick p)) r hg (fun p => hB p.1 (pick p)) hr
    (fun p => hl p.1 (pick p)) hinj x y
  simp only [pick, Bool.false_eq_true, ↓reduceIte] at hs
  calc
    ∑ c, ENNReal.ofReal _ ≤ ∑ c, ENNReal.ofReal (2 * |B c (b c) x y - B c (a c) x y|) :=
      Finset.sum_le_sum fun c _ => ENNReal.ofReal_le_ofReal (hab c)
    _ = ENNReal.ofReal (∑ c, 2 * |B c (b c) x y - B c (a c) x y|) :=
      (ENNReal.ofReal_sum_of_nonneg (fun c _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (8 * (passageTime ω x y : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      linarith only [hs]
    _ = 8 * ENNReal.ofReal (passageTime ω x y : ℝ) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num

/-- Finite sums commute with independent nonempty suprema of nonnegative extended reals. -/
lemma classVariation_sum_iSup {κ : Type*} [Fintype κ] {β : κ → Type*}
    [∀ c, Nonempty (β c)] (f : (c : κ) → β c → ENNReal) :
    (∑ c, ⨆ b, f c b) = ⨆ t : (c : κ) → β c, ∑ c, f c (t c) := by
  classical
  let d : (c : κ) → β c := fun _ => Classical.choice inferInstance
  have he (c : κ) : (⨆ b, f c b) = ⨆ t : (c : κ) → β c, f c (t c) := by
    apply le_antisymm
    · refine iSup_le fun b => ?_
      exact le_iSup_of_le (Function.update d c b) (by simp)
    · exact iSup_le fun t => le_iSup (f c) (t c)
  simp_rw [he]
  apply ENNReal.finsetSum_iSup
  intro i j
  refine ⟨fun c => if f c (i c) ≤ f c (j c) then j c else i c, fun c => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, (le_of_not_ge h)⟩

/-- The sum of variations over any finite family of distinct extreme slope classes is at most `8T`. -/
lemma classVariation_sum_variations_le {κ : Type*} [Fintype κ] {α : κ → Type*}
    [∀ c, Nonempty (α c)] {μ : PlaneNorm} {ω : Config} (hω : IsMetricConfig ω)
    (H : (c : κ) → α c → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : (c : κ) → α c → ℤ × ℤ → ℤ × ℤ → ℝ) (r : κ → Plane →L[ℝ] ℝ)
    (hH : ∀ c i, IsRepresentedEnd ω (H c i))
    (hB : ∀ c i, IsBusemann ω (H c i 0) (B c i))
    (hr : ∀ c, r c ∈ extremeSlopes μ) (hl : ∀ c i, BusemannLinearTo ω (H c i 0) (r c))
    (hinj : Function.Injective r) (x y : ℤ × ℤ) :
    ∑ c, cyclicVariation (H c) (B c) x y ≤ 8 * ENNReal.ofReal (passageTime ω x y : ℝ) := by
  classical
  let β (c : κ) := {l : List (α c) // IsCCWEndList (l.map fun i => H c i 0)}
  have hβ (c : κ) : Nonempty (β c) := ⟨⟨[], IsCCWEndList.nil⟩⟩
  let f (c : κ) (l : β c) := ENNReal.ofReal
    (((l.val.zip (l.val.rotate 1)).map fun p => |B c p.2 x y - B c p.1 x y|).sum)
  have he (c : κ) : cyclicVariation (H c) (B c) x y = ⨆ l : β c, f c l := by
    exact (iSup_subtype (f := f c)).symm
  simp_rw [he]
  rw [classVariation_sum_iSup f]
  exact iSup_le fun l => classVariation_sum_lists_le hω H B r hH hB hr hl hinj
    (fun c => (l c).val) (fun c => (l c).property) x y

end AhlbergHoffman.A2.EndBoundary
