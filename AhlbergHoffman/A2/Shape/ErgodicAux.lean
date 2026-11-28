/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Ergodic.TwoSided
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Helpers for the square-average ergodic theorem

* `zpow_preimage_ae_eq`: a set almost invariant under a measure-preserving equivalence is almost
  invariant under its integer powers;
* `exists_ae_eq_const_of_jointlyInvariant'`: joint ergodicity of two commuting measure-preserving
  equivalences makes every function almost invariant under both maps almost everywhere constant. The
  almost invariant set `S = g⁻¹ U` is replaced by the exactly invariant set
  `⋂_{i, j} (T₁^i T₂^j)⁻¹ S`, which agrees with `S` up to a null set.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A set almost invariant under a measure-preserving equivalence `T` is almost invariant under
every integer power of `T`. -/
theorem zpow_preimage_ae_eq {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) {s : Set α}
    (hs : T ⁻¹' s =ᵐ[μ] s) (i : ℤ) : ⇑(T.toEquiv ^ i) ⁻¹' s =ᵐ[μ] s := by
  have hsymm : T.symm ⁻¹' s =ᵐ[μ] s := by
    have h := (hT.symm T).quasiMeasurePreserving.preimage_ae_eq hs
    rw [← preimage_comp, MeasurableEquiv.self_comp_symm, preimage_id] at h
    exact h.symm
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.coe_mul, preimage_comp]
    exact (hT.quasiMeasurePreserving.preimage_ae_eq ih).trans hs
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.coe_mul, preimage_comp, Equiv.Perm.coe_inv,
      MeasurableEquiv.coe_toEquiv_symm]
    exact ((hT.symm T).quasiMeasurePreserving.preimage_ae_eq ih).trans hsymm

/-- Integer powers of a measure-preserving equivalence are measure preserving. -/
theorem measurePreserving_zpow {T : α ≃ᵐ α} (hT : MeasurePreserving T μ μ) (i : ℤ) :
    MeasurePreserving ⇑(T.toEquiv ^ i) μ μ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · have h : ⇑(T.toEquiv ^ (n : ℤ)) = (⇑T)^[n] := funext (zpow_natCast_apply T n)
    rw [h]
    exact hT.iterate n
  · have h : ⇑(T.toEquiv ^ (-(n : ℤ))) = (⇑T.symm)^[n] := funext (zpow_neg_natCast_apply T n)
    rw [h]
    exact (hT.symm T).iterate n

/-- **Joint ergodicity (helper).** Joint ergodicity of two commuting measure-preserving equivalences: a
measurable function almost invariant under both maps is almost everywhere constant. -/
theorem exists_ae_eq_const_of_jointlyInvariant' [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α}
    (h₁ : MeasurePreserving T₁ μ μ) (h₂ : MeasurePreserving T₂ μ μ)
    (hcomm : ∀ x, T₁ (T₂ x) = T₂ (T₁ x))
    (herg : ∀ s : Set α, MeasurableSet s → T₁ ⁻¹' s = s → T₂ ⁻¹' s = s → μ s = 0 ∨ μ s = 1)
    {g : α → ℝ} (hg : Measurable g) (hg₁ : g ∘ T₁ =ᵐ[μ] g) (hg₂ : g ∘ T₂ =ᵐ[μ] g) :
    ∃ c : ℝ, g =ᵐ[μ] fun _ => c := by
  have hc : Commute T₁.toEquiv T₂.toEquiv := Equiv.ext fun x => hcomm x
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet
    (s := univ) (Eventually.of_forall fun _ => mem_univ _) fun U hU => ?_
  set S : Set α := g ⁻¹' U with hSdef
  have hSm : MeasurableSet S := hg hU
  have hS₁ : T₁ ⁻¹' S =ᵐ[μ] S := hg₁.preimage U
  have hS₂ : T₂ ⁻¹' S =ᵐ[μ] S := hg₂.preimage U
  -- the exactly invariant version of `S`
  set S' : Set α := ⋂ p : ℤ × ℤ, ⇑(T₁.toEquiv ^ p.1) ⁻¹' (⇑(T₂.toEquiv ^ p.2) ⁻¹' S) with hS'def
  have hS'm : MeasurableSet S' := MeasurableSet.iInter fun p =>
    measurable_zpow T₁ p.1 (measurable_zpow T₂ p.2 hSm)
  have hS'ae : S' =ᵐ[μ] S := by
    have hp : ∀ p : ℤ × ℤ, ⇑(T₁.toEquiv ^ p.1) ⁻¹' (⇑(T₂.toEquiv ^ p.2) ⁻¹' S) =ᵐ[μ] S := by
      intro p
      have h2 := zpow_preimage_ae_eq h₂ hS₂ p.2
      have hmp := measurePreserving_zpow h₁ p.1
      exact (hmp.quasiMeasurePreserving.preimage_ae_eq h2).trans (zpow_preimage_ae_eq h₁ hS₁ p.1)
    refine (EventuallyEqSet.countable_iInter (fun p => hp p)).trans ?_
    rw [iInter_const]
  -- invariance under both generators
  have e1 : ∀ (i : ℤ) (y : α), (T₁.toEquiv ^ i) (T₁ y) = (T₁.toEquiv ^ (i + 1)) y := by
    intro i y
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    rfl
  have e2 : ∀ (i : ℤ) (y : α), (T₁.toEquiv ^ i) (T₂ y) = T₂ ((T₁.toEquiv ^ i) y) := by
    intro i y
    have h := congrArg (fun σ : Equiv.Perm α => σ y) (hc.zpow_left i).eq
    simpa only [Equiv.Perm.mul_apply, MeasurableEquiv.coe_toEquiv] using h
  have e3 : ∀ (j : ℤ) (y : α), (T₂.toEquiv ^ j) (T₂ y) = (T₂.toEquiv ^ (j + 1)) y := by
    intro j y
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    rfl
  have hinv₁ : T₁ ⁻¹' S' = S' := by
    ext x
    simp only [hS'def, mem_preimage, mem_iInter, Prod.forall, e1]
    exact ⟨fun h i j => by simpa using h (i - 1) j, fun h i j => h (i + 1) j⟩
  have hinv₂ : T₂ ⁻¹' S' = S' := by
    ext x
    simp only [hS'def, mem_preimage, mem_iInter, Prod.forall, e2, e3]
    exact ⟨fun h i j => by simpa using h i (j - 1), fun h i j => h i (j + 1)⟩
  rcases herg S' hS'm hinv₁ hinv₂ with h0 | h1
  · right
    have : μ S = 0 := by rw [← measure_congr hS'ae]; exact h0
    exact measure_eq_zero_iff_ae_notMem.1 this
  · left
    have : μ S = 1 := by rw [← measure_congr hS'ae]; exact h1
    exact (ae_mem_iff_measure_eq hSm.nullMeasurableSet).2 (by rw [this, measure_univ])

end AhlbergHoffman.A2
