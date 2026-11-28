/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Helpers for the cardinality `4m` of a finite `E_*`

Deterministic ingredients of `card_extremeSlopes_of_finite`
(Part III, Section 1, AH 2.4):

* the dual ball is a nonempty compact convex set, so `E_*` is nonempty (Krein-Milman);
* the quarter turn squares to the negation on the plane;
* a map `f` on a finite set with `f⁴ = id` and `f² a ≠ a` for all `a` has all orbits of size `4`,
  so the cardinality of the set is divisible by `4`.
-/

public section

namespace AhlbergHoffman.A2.Prescribed

/-- The quarter turn squares to the negation. -/
theorem cardFinite_planeRot_planeRot (x : Plane) : planeRot (planeRot x) = -x := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- The dual ball is convex. -/
theorem cardFinite_convex_dualBall (μ : PlaneNorm) : Convex ℝ (dualBall μ) := by
  intro ρ hρ σ hσ a b ha hb hab x
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hρ x) ha
  have h2 := mul_le_mul_of_nonneg_left (hσ x) hb
  calc a * ρ x + b * σ x ≤ a * μ.1 x + b * μ.1 x := add_le_add h1 h2
    _ = μ.1 x := by rw [← add_mul, hab, one_mul]

/-- The dual ball is compact. -/
theorem cardFinite_isCompact_dualBall (μ : PlaneNorm) : IsCompact (dualBall μ) := by
  have : ProperSpace (Plane →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have hclosed : IsClosed (dualBall μ) := by
    have : dualBall μ = ⋂ x : Plane, {ρ : Plane →L[ℝ] ℝ | ρ x ≤ μ.1 x} := by
      ext ρ
      simp [dualBall]
    rw [this]
    exact isClosed_iInter fun x =>
      isClosed_le (ContinuousLinearMap.apply ℝ ℝ x).continuous continuous_const
  obtain ⟨C, hC0, hC⟩ := AhlbergHoffman.Convex.exists_le_mul_norm μ.1
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane →L[ℝ] ℝ)) (r := C)).subset fun ρ hρ => ?_
  rw [mem_closedBall_zero_iff]
  exact AhlbergHoffman.Convex.norm_le_of_le hρ hC0 hC

/-- `E_*` is nonempty (Krein-Milman). -/
theorem cardFinite_extremeSlopes_nonempty (μ : PlaneNorm) : (extremeSlopes μ).Nonempty :=
  (cardFinite_isCompact_dualBall μ).extremePoints_nonempty
    ⟨0, fun x => by simp⟩

/-- A map with `f⁴ = id` and no point fixed by `f²` has orbits of size `4` on a finite set
stable under `f`, so the cardinality of the set is divisible by `4`. -/
theorem cardFinite_four_dvd_card {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ S : Finset α, (∀ a ∈ S, f a ∈ S) → (∀ a ∈ S, f (f (f (f a))) = a) →
      (∀ a ∈ S, f (f a) ≠ a) → 4 ∣ S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hcl h4 h2
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have e4 : f (f (f (f a))) = a := h4 a ha
  have n2 : f (f a) ≠ a := h2 a ha
  have n1 : f a ≠ a := fun h => n2 (by rw [h, h])
  have n3 : f (f (f a)) ≠ a := fun h => n1 (by
    have := congrArg f h
    rwa [e4, eq_comm] at this)
  have m12 : f a ≠ f (f a) := fun h => n3 (by
    have := congrArg f (congrArg f h)
    rwa [e4] at this)
  have m13 : f a ≠ f (f (f a)) := fun h => n2 (by
    have := congrArg f h
    rwa [e4] at this)
  have m23 : f (f a) ≠ f (f (f a)) := fun h => n3 (by
    have := congrArg f h
    rwa [e4] at this)
  set O : Finset α := {a, f a, f (f a), f (f (f a))} with hO
  have hOS : O ⊆ S := by
    intro x hx
    simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> rw [h]
    · exact ha
    · exact hcl _ ha
    · exact hcl _ (hcl _ ha)
    · exact hcl _ (hcl _ (hcl _ ha))
  have hOcard : O.card = 4 := by
    rw [hO, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using m23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨m12, m13⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1.symm, n2.symm, n3.symm⟩
  have hsub : S \ O ⊂ S := Finset.sdiff_ssubset hOS ⟨a, by simp [hO]⟩
  have hcl' : ∀ b ∈ S \ O, f b ∈ S \ O := by
    intro b hb
    rw [Finset.mem_sdiff] at hb ⊢
    refine ⟨hcl b hb.1, fun hfb => hb.2 ?_⟩
    have hb4 : f (f (f (f b))) = b := h4 b hb.1
    simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hfb ⊢
    rcases hfb with h | h | h | h
    · right; right; right
      rw [← hb4, h]
    · left
      rw [← hb4, h, e4]
    · right; left
      rw [← hb4, h]
      simp only [e4]
    · right; right; left
      rw [← hb4, h]
      simp only [e4]
  have hdvd := ih (S \ O) hsub hcl' (fun b hb => h4 b (Finset.mem_sdiff.1 hb).1)
    (fun b hb => h2 b (Finset.mem_sdiff.1 hb).1)
  have hcard := Finset.card_sdiff_add_card_eq_card hOS
  rw [← hcard, hOcard]
  exact dvd_add hdvd (dvd_refl 4)

end AhlbergHoffman.A2.Prescribed
