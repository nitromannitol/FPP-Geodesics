/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.SkeletonAux
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact

/-!
# The free `ℤ/4` action on slopes

The quarter-turn rotation acts on nonzero functionals without fixed points and with `R² = -1`,
so a finite rotation-closed set of nonzero slopes has cardinality divisible by four.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- The quarter-turn action on functionals. -/
private noncomputable def slopeRotR (r : Plane →L[ℝ] ℝ) : Plane →L[ℝ] ℝ :=
  r.comp AhlbergHoffman.A2.PartA.planeRotL

private theorem slopeRotR_apply (r : Plane →L[ℝ] ℝ) (x : Plane) :
    slopeRotR r x = r (planeRot x) := by
  simp [slopeRotR, AhlbergHoffman.A2.PartA.planeRotL_apply]

private theorem planeRot_planeRot' (x : Plane) : planeRot (planeRot x) = -x := by
  ext i
  fin_cases i <;> simp [planeRot]

private theorem slopeRotR_sq (r : Plane →L[ℝ] ℝ) : slopeRotR (slopeRotR r) = -r := by
  ext x
  simp [slopeRotR_apply, planeRot_planeRot']

private theorem slopeRotR_neg (r : Plane →L[ℝ] ℝ) : slopeRotR (-r) = -slopeRotR r := by
  ext x
  simp [slopeRotR_apply]

private theorem slopeRotR_zero : slopeRotR 0 = 0 := by
  ext x
  simp [slopeRotR_apply]

private theorem slopeRotR_ne (r : Plane →L[ℝ] ℝ) (h0 : r ≠ 0) : slopeRotR r ≠ r := by
  intro h
  apply h0
  have h2 := slopeRotR_sq r
  rw [h, h] at h2
  have : (2 : ℝ) • r = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; simp
  simpa using this

private theorem slopeRotR_ne_neg (r : Plane →L[ℝ] ℝ) (h0 : r ≠ 0) : slopeRotR r ≠ -r := by
  intro h
  apply h0
  have h2 := slopeRotR_sq r
  rw [h, slopeRotR_neg, h] at h2
  have : (2 : ℝ) • r = 0 := by rw [two_smul]; nth_rewrite 1 [← neg_neg r, ← h2]; simp
  simpa using this

private theorem slopeRot_dvd (S : Finset (Plane →L[ℝ] ℝ)) (h0 : ∀ r ∈ S, r ≠ 0)
    (hc : ∀ r ∈ S, slopeRotR r ∈ S) : 4 ∣ S.card := by
  classical
  by_cases hS : S = ∅
  · subst hS; simp
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.2 hS
  set O : Finset (Plane →L[ℝ] ℝ) := {r, slopeRotR r, -r, -slopeRotR r} with hO
  have hr0 := h0 r hr
  have h1 := slopeRotR_ne r hr0
  have h2 := slopeRotR_ne_neg r hr0
  have hrr0 : slopeRotR r ≠ 0 := fun h => hr0 (by
    have := slopeRotR_sq r
    rw [h, slopeRotR_zero] at this
    exact neg_eq_zero.1 this.symm)
  have hne : ∀ x : Plane →L[ℝ] ℝ, x ≠ 0 → x ≠ -x := fun x hx h => hx (by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    simpa using this)
  have hOc : O.card = 4 := by
    rw [hO, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact fun h => h1 (neg_injective h).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h2, fun h => hne _ hrr0 h⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h1 h.symm, fun h => hne _ hr0 h,
        fun h => h2 (neg_eq_iff_eq_neg.1 h.symm)⟩
  have hOS : O ⊆ S := by
    intro x hx
    simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hx
    have hRr := hc r hr
    rcases hx with rfl | rfl | rfl | rfl
    · exact hr
    · exact hRr
    · have := hc _ hRr; rwa [slopeRotR_sq] at this
    · have := hc _ (hc _ hRr); rwa [slopeRotR_sq] at this
  have hOc' : ∀ x ∈ O, slopeRotR x ∈ O := by
    intro x hx
    simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [slopeRotR_sq]
    · simp [slopeRotR_neg]
    · simp [slopeRotR_neg, slopeRotR_sq]
  have hcard := Finset.card_sdiff_of_subset hOS
  have hlt : (S \ O).card < S.card := by
    rw [hcard, hOc]; have := Finset.card_le_card hOS; omega
  have := slopeRot_dvd (S \ O) (fun r hr => h0 r (Finset.sdiff_subset hr))
    (fun x hx => by
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hc x hx.1, fun hxO => hx.2 ?_⟩
      have h4 := hOc' _ (hOc' _ (hOc' _ hxO))
      have : slopeRotR (slopeRotR (slopeRotR (slopeRotR x))) = x := by
        simp [slopeRotR_sq, slopeRotR_neg]
      rwa [this] at h4)
  rw [hcard, hOc] at this
  have := Finset.card_le_card hOS
  omega
termination_by S.card

theorem exists_card_eq_four_mul_of_planeRot {D : Set (Plane →L[ℝ] ℝ)} (hfin : D.Finite)
    (hne : D.Nonempty) (h0 : ∀ r ∈ D, r ≠ 0)
    (hrot : ∀ r ∈ D, ∃ r' ∈ D, ∀ x : Plane, r' x = r (planeRot x)) :
    ∃ m : ℕ, 1 ≤ m ∧ Cardinal.mk D = ((4 * m : ℕ) : Cardinal) := by
  classical
  have hc : ∀ r ∈ hfin.toFinset, slopeRotR r ∈ hfin.toFinset := by
    intro r hr
    rw [Set.Finite.mem_toFinset] at hr ⊢
    obtain ⟨r', hr', h⟩ := hrot r hr
    have : r' = slopeRotR r := by ext x; rw [h, slopeRotR_apply]
    rwa [← this]
  obtain ⟨k, hk⟩ := slopeRot_dvd hfin.toFinset (fun r hr => h0 r (by simpa using hr)) hc
  refine ⟨k, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hne
    have : 0 < hfin.toFinset.card := Finset.card_pos.2 ⟨r, by simpa using hr⟩
    omega
  · have := hfin.to_subtype
    rw [← Nat.cast_card, Nat.card_eq_card_finite_toFinset hfin, hk]

theorem card_slopeSet_cases_of_countable (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (hD : (slopeSet P).Countable) :
    (∃ m : ℕ, 1 ≤ m ∧ Cardinal.mk (slopeSet P) = ((4 * m : ℕ) : Cardinal)) ∨
      Cardinal.mk (slopeSet P) = Cardinal.aleph0 := by
  by_cases hfin : (slopeSet P).Finite
  · left
    obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
    obtain ⟨r, hr, -⟩ := AhlbergHoffman.Convex.exists_isSupporting_normalDir μ.2
      (a := AhlbergHoffman.Convex.e0) (by simp)
    obtain ⟨p, hp, hrp, hrle⟩ := hr
    have hrS : r ∈ AhlbergHoffman.A2.supportSet μ p := ⟨⟨p, hp, hrp, hrle⟩, hrp⟩
    obtain ⟨q, hq⟩ := (AhlbergHoffman.A2.PartA.isCompact_supportSet μ p).extremePoints_nonempty
      ⟨r, hrS⟩
    have hne : (slopeSet P).Nonempty :=
      ⟨q, AhlbergHoffman.A2.PartA.extremePoints_supportSet_subset_slopeSet P hP μ hμ p hp hq⟩
    obtain ⟨hsub, -, hsym⟩ := slopeSet_subset_isCompact_symmetric P hP μ hμ
    refine exists_card_eq_four_mul_of_planeRot hfin hne ?_ (fun r hr => (hsym r hr).1)
    intro r hr
    obtain ⟨p, -, hrp, -⟩ := hsub hr
    rintro rfl
    simp at hrp
  · right
    have := hD.to_subtype
    have : Infinite (slopeSet P) := (Set.not_finite.1 hfin).to_subtype
    exact Cardinal.mk_eq_aleph0 _

end AhlbergHoffman.A2.PartD
