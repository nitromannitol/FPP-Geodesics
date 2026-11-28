/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon.RouteLabels
import Mathlib.Tactic

/-! # The five signed trips of the common route

The route starts at `t = x − (4R′, 0)` and ends at `q = x + (4R′, 4R′)`, where `x` is the
registration of the marked cut `k` of the preserved copy. Each trip is a chain of neighbour
labels, selected by the phase of the wall it uses:
* trip 0: the anchor cut, then the reference at `t` (one step);
* trip 1: up the left wall, `4R′` consecutive cuts;
* trip 2: the reference at `(t₁, q₂)`, then the upper comparison road (one step);
* trip 3: along the upper road, `8R′` consecutive cuts (no phase);
* trip 4: the upper road at `q₁`, then the reference at `q` (one step).

Every step's first label is registered within `1` of the trip's segment, so its local cells lie in
the trip's support padded by `H + 3`. `chain_comparison` then bounds each trip by
`(#steps) · 51 β ≤ 8R′ · 51 β` (`trip_of_chain`, `commonRoute_trip`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem not_phase_of_spatial (I : Run P p S) {i : I.Coord} (h : i ∈ spatialCoordinates I) :
    i ∉ Fields.phaseCoordinates (I := I) := by
  rintro ⟨w, x, rfl⟩
  exact h

/-- **One trip from a phase-selected chain.** -/
theorem trip_of_chain (I : Run P p S) (hI : Improvement.Side I) (W : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : I.Ω → α) (hq : Measurable[Fields.phaseSigma (I := I)] q)
    (M : ℕ) (lab : α → ℕ → I.Λ) (ph : α → ℕ → Fin (I.plan.phaseSize : ℕ))
    (hw : ∀ t m, labelWorld (lab t m) = labelWorld (lab t (m + 1)))
    (hreg : ∀ t m, m < M →
      |(Gauges.registration I a (lab t m)).1 - (Gauges.registration I a (lab t (m + 1))).1| +
        |(Gauges.registration I a (lab t m)).2 - (Gauges.registration I a (lab t (m + 1))).2| ≤ 1)
    (hJ : ∀ t m, m < M →
      localSpatial I (labelWorld (lab t m)) a I.plan.H (Gauges.registration I a (lab t m)) ⊆
        commonRouteSupport I W o b a k j)
    (hph : ∀ ω m, m ≤ M → Gauges.phase I (lab (q ω) m).2.1 ω = ph (q ω) m)
    (h0 : ∀ ω, lab (q ω) 0 = commonRouteLabel I W o b a k ⟨j.val, by omega⟩ ω)
    (hM : ∀ ω, lab (q ω) M = commonRouteLabel I W o b a k ⟨j.val + 1, by omega⟩ ω) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I W o b a k j ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k ⟨j.val + 1, by omega⟩ ω) ω -
        Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k ⟨j.val, by omega⟩ ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k ⟨j.val + 1, by omega⟩ ω) ω -
        Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k ⟨j.val, by omega⟩ ω) ω)| ∂I.Q F) ≤
        M * (51 * I.β) := by
  obtain ⟨e, hem, hei, hdi, hb⟩ := chain_comparison hPF hp hMoment hμ I hI.local_side q hq M lab ph
    a (commonRouteSupport I W o b a k j) hw hreg hJ hph
  simp only [h0, hM] at hdi hb
  refine ⟨e, ?_, hei, hdi, hb⟩
  exact hem.mono (sup_le (observation_mono I Set.subset_union_left)
    (observation_mono I Set.subset_union_right)) le_rfl

/-- The common setting: the world, its start, and the two ends of the route. -/
theorem route_ends (I : Run P p S) (kind : WorldKind) (o b : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k =
        Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b,
          k, 0) - (4 * (phasedRadius I : ℤ), 0) ∧
      commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k =
        Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b,
          k, 0) + (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ)) := by
  have hL : (commonLag I : ℤ) = 4 * (phasedRadius I : ℤ) := by
    unfold commonLag; push_cast; ring
  refine ⟨?_, rfl⟩
  rw [← hL]
  exact registration_sub_periods I a _ (preservedCopy I o b)
    (by rw [copyOrientation_preservedCopy, Gauges.orientation_worldKey]) k _

/-- The phased reference at `z`, at a given phase `φ` of its wall. -/
def refLabel (I : Run P p S) (W : WorldKey) (i' : ℤ) (a : Fin (I.plan.phaseSize : ℕ))
    (z : ℤ × ℤ) (φ : Fin (I.plan.phaseSize : ℕ)) : I.Λ :=
  (W, Gauges.wallCopy I W (z.1 + i'), ⌈(z.2 : ℝ) + Gauges.phaseFraction I a -
    ((φ : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2⌉, 0)

theorem labelWorld_refLabel (I : Run P p S) (W : WorldKey) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (φ : Fin (I.plan.phaseSize : ℕ)) :
    labelWorld (refLabel I W i' a z φ) = W := rfl

theorem phasedReference_refLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (ω : I.Ω) (h : Recipes.Primary.PhaseExact I o) :
    phasedReference I (Gauges.worldKey kind o (i' • I.periods o)) a z ω =
      refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a z
        (Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) (z.1 + i'))
          ω) :=
  phasedReference_eq I kind o i' a z ω h

/-- The registration of a wall cut `c + n`: the row of `c` moved by `n`. -/
theorem registration_wall_add (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (j c : ℤ) (n : ℕ) (h : Recipes.Primary.PhaseExact I o) :
    Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o),
      Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o)) j, c + n, 0) =
      (j - i', ⌈(c : ℝ) - Gauges.phaseFraction I a - 1 / 2⌉ + n) := by
  rw [registration_wallLabel I kind o i' a j (c + n) h]
  congr 1
  rw [show (((c + n : ℤ)) : ℝ) - Gauges.phaseFraction I a - 1 / 2 =
    ((c : ℝ) - Gauges.phaseFraction I a - 1 / 2) + ((n : ℤ) : ℝ) by push_cast; ring,
    Int.ceil_add_intCast]

/-- The phased reference at `z` is registered at `(z₁, r)` with `z₂ − 1 ≤ r ≤ z₂`. -/
theorem registration_refLabel (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i' : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (z : ℤ × ℤ) (φ : Fin (I.plan.phaseSize : ℕ))
    (h : Recipes.Primary.PhaseExact I o) :
    (Gauges.registration I a (refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a z φ)).1 =
        z.1 ∧
      z.2 - 1 ≤ (Gauges.registration I a
        (refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a z φ)).2 ∧
      (Gauges.registration I a
        (refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a z φ)).2 ≤ z.2 := by
  unfold refLabel
  rw [registration_wallLabel I kind o i' a _ _ h]
  obtain ⟨hb0, hb1⟩ := phase_div_bounds I φ
  obtain ⟨r1, r2⟩ := reference_row_bounds z.2 (Gauges.phaseFraction I a) _ hb0 hb1
  exact ⟨by ring, r1, r2⟩

/-- The local cells of a label registered within `3` of a trip's segment lie in the trip's
support. -/
theorem localSpatial_subset_support (I : Run P p S) (W : WorldKey) (o b : Fin 2)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5) (z : ℤ × ℤ)
    (h1 : min (commonRouteVertex I W o b a k ⟨j.val, by omega⟩).1
      (commonRouteVertex I W o b a k ⟨j.val + 1, by omega⟩).1 - 3 ≤ z.1)
    (h2 : z.1 ≤ max (commonRouteVertex I W o b a k ⟨j.val, by omega⟩).1
      (commonRouteVertex I W o b a k ⟨j.val + 1, by omega⟩).1 + 3)
    (h3 : min (commonRouteVertex I W o b a k ⟨j.val, by omega⟩).2
      (commonRouteVertex I W o b a k ⟨j.val + 1, by omega⟩).2 - 3 ≤ z.2)
    (h4 : z.2 ≤ max (commonRouteVertex I W o b a k ⟨j.val, by omega⟩).2
      (commonRouteVertex I W o b a k ⟨j.val + 1, by omega⟩).2 + 3) :
    localSpatial I W a I.plan.H z ⊆ commonRouteSupport I W o b a k j := by
  rintro i ⟨hsp, hsq⟩
  refine ⟨?_, not_phase_of_spatial I hsp⟩
  simp only [Fields.square, Set.mem_ofPred_eq] at hsq
  rw [abs_le, abs_le] at hsq
  simp only [Set.mem_ofPred_eq]
  push_cast
  omega

/-- **Trip 0**: the anchor cut, then the reference at the route's start. -/
theorem trip_zero (I : Run P p S) (hI : Improvement.Side I) (kind : WorldKind) (o b : Fin 2)
    (i' : ℤ) (W : WorldKey) (hW : W = Gauges.worldKey kind o (i' • I.periods o))
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I W o b a k 0 ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k 1 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 0 ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 1 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 0 ω) ω)| ∂I.Q F) ≤
        ((1 : ℕ) : ℝ) * (51 * I.β) := by
  subst hW
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  have hreg0 : Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o),
      preservedCopy I o b, k - (commonLag I : ℤ), 0) =
      commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k := rfl
  exact trip_of_chain hPF hp hMoment hμ I hI _ o b a k 0
    (fun ω => Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
      ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 + i')) ω)
    (phaseMeasurable_phase I _) 1
    (fun φ n => if n = 0 then (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b,
        k - (commonLag I : ℤ), 0)
      else refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a
        (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k) φ)
    (fun φ n => if n = 0 then ⟨0, I.plan.phaseSize.pos⟩ else φ)
    (fun φ n => by split_ifs <;> rfl)
    (fun φ n hn => by
      obtain rfl : n = 0 := by omega
      simp only [↓reduceIte, Nat.zero_add, one_ne_zero]
      obtain ⟨r1, r2, r3⟩ := registration_refLabel I kind o i' a
        (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k) φ hPE
      rw [hreg0, r1, sub_self, abs_zero, zero_add, abs_le]
      constructor <;> omega)
    (fun φ n hn => by
      obtain rfl : n = 0 := by omega
      simp only [↓reduceIte, labelWorld]
      rw [hreg0]
      refine localSpatial_subset_support I _ o b a k 0 _ ?_ ?_ ?_ ?_ <;>
        simp only [commonRouteVertex, Fin.val_zero, min_self, max_self] <;> omega)
    (fun ω n hn => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp only [↓reduceIte]
        exact preservedCopy_phase I o b ω
      · simp only [one_ne_zero, ↓reduceIte]
        rfl)
    (fun ω => rfl)
    (fun ω => by
      simp only [one_ne_zero, ↓reduceIte]
      show _ = phasedReference I _ a (commonRouteStart I _ o b a k) ω
      rw [phasedReference_refLabel I kind o i' a _ ω hPE])

/-- **Trip 1**: up the left wall, `4R′` consecutive cuts.** -/
theorem trip_one (I : Run P p S) (hI : Improvement.Side I) (kind : WorldKind) (o b : Fin 2)
    (i' : ℤ) (W : WorldKey) (hW : W = Gauges.worldKey kind o (i' • I.periods o))
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I W o b a k 1 ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k 2 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 1 ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 2 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 1 ω) ω)| ∂I.Q F) ≤
        ((4 * phasedRadius I : ℕ) : ℝ) * (51 * I.β) := by
  subst hW
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  obtain ⟨hts, hte⟩ := route_ends I kind o b i' a k
  have ts1 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 - 4 * (phasedRadius I : ℤ) := by
    rw [hts]; rfl
  have ts2 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 := by
    rw [hts]; simp
  have te1 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have te2 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have hR0 : (0 : ℤ) ≤ (phasedRadius I : ℤ) := Int.natCast_nonneg _
  exact trip_of_chain hPF hp hMoment hμ I hI _ o b a k 1
    (fun ω => Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
        ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 + i')) ω)
    (phaseMeasurable_phase I _) (4 * phasedRadius I)
    (fun φ n => (Gauges.worldKey kind o (i' • I.periods o), Gauges.wallCopy I (Gauges.worldKey kind
        o (i' • I.periods o)) ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b
            a k).1 + i'),
      ⌈(((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 : ℤ) : ℝ) +
          Gauges.phaseFraction I a -
        ((φ : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2⌉ + n, 0))
    (fun φ n => φ)
    (fun φ n => rfl)
    (fun φ n hn => by
      rw [registration_wall_add I kind o i' a _ _ n hPE,
        registration_wall_add I kind o i' a _ _ (n + 1) hPE]
      simp only [sub_self, abs_zero, zero_add]
      push_cast
      rw [show ∀ x : ℤ, x + (n : ℤ) - (x + ((n : ℤ) + 1)) = -1 from fun x => by ring]
      norm_num)
    (fun φ n hn => by
      obtain ⟨r1, r2, r3⟩ := registration_refLabel I kind o i' a (commonRouteStart I
          (Gauges.worldKey kind o (i' • I.periods o)) o b a k) φ hPE
      have h0 := registration_wall_add I kind o i' a ((commonRouteStart I (Gauges.worldKey kind o
          (i' • I.periods o)) o b a k).1 + i')
        ⌈(((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 : ℤ) : ℝ) +
            Gauges.phaseFraction I a -
          ((φ : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2⌉ 0 hPE
      have hn' := registration_wall_add I kind o i' a ((commonRouteStart I (Gauges.worldKey kind o
          (i' • I.periods o)) o b a k).1 + i')
        ⌈(((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 : ℤ) : ℝ) +
            Gauges.phaseFraction I a -
          ((φ : ℕ) : ℝ) / ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2⌉ n hPE
      simp only [Nat.cast_zero, add_zero] at h0
      unfold refLabel at r1 r2 r3
      rw [h0] at r2 r3
      simp only [labelWorld]
      rw [hn']
      refine localSpatial_subset_support I _ o b a k 1 _ ?_ ?_ ?_ ?_ <;>
        simp only [commonRouteVertex, Fin.val_one, min_self, max_self] at r2 r3 ⊢ <;> omega)
    (fun ω n hn => rfl)
    (fun ω => by
      show _ = phasedReference I _ a (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods
          o)) o b a k) ω
      rw [phasedReference_refLabel I kind o i' a _ ω hPE]
      simp only [Nat.cast_zero, add_zero]
      rfl)
    (fun ω => by
      show _ = phasedReference I _ a ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods
          o)) o b a k).1, (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2)
              ω
      rw [phasedReference_refLabel I kind o i' a _ ω hPE]
      unfold refLabel
      simp only [Prod.mk.injEq, true_and, and_true]
      rw [te2, ← ts2]
      push_cast
      rw [show (((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 : ℝ) +
          4 * (phasedRadius I : ℝ) + Gauges.phaseFraction I a -
          ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
              ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 + i')) ω
                  : ℕ) : ℝ) /
            ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2) =
          (((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 : ℝ) +
              Gauges.phaseFraction I a -
          ((Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
              ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 + i')) ω
                  : ℕ) : ℝ) /
            ((I.plan.phaseSize : ℕ) : ℝ) - 1 / 2) + ((4 * (phasedRadius I : ℤ) : ℤ) : ℝ) by
          push_cast; ring, Int.ceil_add_intCast])

/-- **Trip 2**: the reference at the corner, then the upper comparison road.** -/
theorem trip_two (I : Run P p S) (hI : Improvement.Side I) (kind : WorldKind) (o b : Fin 2)
    (i' : ℤ) (W : WorldKey) (hW : W = Gauges.worldKey kind o (i' • I.periods o))
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I W o b a k 2 ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k 3 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 2 ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 3 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 2 ω) ω)| ∂I.Q F) ≤
        ((1 : ℕ) : ℝ) * (51 * I.β) := by
  subst hW
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  obtain ⟨hts, hte⟩ := route_ends I kind o b i' a k
  have ts1 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 - 4 * (phasedRadius I : ℤ) := by
    rw [hts]; rfl
  have ts2 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 := by
    rw [hts]; simp
  have te1 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have te2 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have hR0 : (0 : ℤ) ≤ (phasedRadius I : ℤ) := Int.natCast_nonneg _
  exact trip_of_chain hPF hp hMoment hμ I hI _ o b a k ⟨2, by norm_num⟩
    (fun ω => Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
        ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 + i')) ω)
    (phaseMeasurable_phase I _) 1
    (fun φ n => if n = 0 then refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a
        ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1,
            (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2) φ
      else (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I (Gauges.worldKey kind
          o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b
              a k).2, (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 +
                  i', 0))
    (fun φ n => if n = 0 then φ else ⟨0, I.plan.phaseSize.pos⟩)
    (fun φ n => by split_ifs <;> rfl)
    (fun φ n hn => by
      obtain rfl : n = 0 := by omega
      simp only [↓reduceIte, Nat.zero_add, one_ne_zero]
      obtain ⟨r1, r2, r3⟩ := registration_refLabel I kind o i' a ((commonRouteStart I
          (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1, (commonRouteEnd I
              (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2) φ hPE
      rw [registration_upperLabel I kind o i' a _ _ hPE, r1]
      simp only [add_sub_cancel_right, sub_self, abs_zero, zero_add]
      rw [abs_le]
      constructor <;> omega)
    (fun φ n hn => by
      obtain rfl : n = 0 := by omega
      obtain ⟨r1, r2, r3⟩ := registration_refLabel I kind o i' a ((commonRouteStart I
          (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1, (commonRouteEnd I
              (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2) φ hPE
      simp only [↓reduceIte, labelWorld_refLabel]
      refine localSpatial_subset_support I _ o b a k ⟨2, by norm_num⟩ _ ?_ ?_ ?_ ?_ <;>
        simp only [commonRouteVertex, min_self, max_self] at r1 r2 r3 ⊢ <;> omega)
    (fun ω n hn => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp only [↓reduceIte]
        rfl
      · simp only [one_ne_zero, ↓reduceIte]
        exact upperCopy_phase I _ a _ ω)
    (fun ω => by
      simp only [↓reduceIte]
      show _ = phasedReference I _ a ((commonRouteStart I (Gauges.worldKey kind o (i' • I.periods
          o)) o b a k).1, (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2)
              ω
      rw [phasedReference_refLabel I kind o i' a _ ω hPE])
    (fun ω => by
      simp only [one_ne_zero, ↓reduceIte]
      show _ = (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I (Gauges.worldKey
          kind o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods
              o)) o b a k).2,
        (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 +
            Gauges.absoluteStartColumn I (Gauges.worldKey kind o (i' • I.periods o)), 0)
      rw [absoluteStartColumn_worldKey])

/-- **Trip 3**: along the upper comparison road, `8R′` consecutive cuts.** -/
theorem trip_three (I : Run P p S) (hI : Improvement.Side I) (kind : WorldKind) (o b : Fin 2)
    (i' : ℤ) (W : WorldKey) (hW : W = Gauges.worldKey kind o (i' • I.periods o))
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I W o b a k 3 ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k 4 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 3 ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 4 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 3 ω) ω)| ∂I.Q F) ≤
        ((8 * phasedRadius I : ℕ) : ℝ) * (51 * I.β) := by
  subst hW
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  obtain ⟨hts, hte⟩ := route_ends I kind o b i' a k
  have ts1 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 - 4 * (phasedRadius I : ℤ) := by
    rw [hts]; rfl
  have ts2 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 := by
    rw [hts]; simp
  have te1 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have te2 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have hR0 : (0 : ℤ) ≤ (phasedRadius I : ℤ) := Int.natCast_nonneg _
  exact trip_of_chain hPF hp hMoment hμ I hI _ o b a k ⟨3, by norm_num⟩ (α := Unit)
    (fun _ => ()) measurable_const (8 * phasedRadius I)
    (fun _ n => (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I (Gauges.worldKey
        kind o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o))
            o b a k).2, (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1
                + i' + n, 0))
    (fun _ _ => ⟨0, I.plan.phaseSize.pos⟩)
    (fun _ n => rfl)
    (fun _ n hn => by
      rw [registration_upperLabel I kind o i' a _ _ hPE,
        registration_upperLabel I kind o i' a _ _ hPE]
      simp only [sub_self, abs_zero, add_zero]
      push_cast
      rw [abs_le]
      constructor <;> omega)
    (fun _ n hn => by
      simp only [labelWorld]
      rw [registration_upperLabel I kind o i' a _ _ hPE]
      refine localSpatial_subset_support I _ o b a k ⟨3, by norm_num⟩ _ ?_ ?_ ?_ ?_ <;>
        simp only [commonRouteVertex, min_self, max_self] <;> omega)
    (fun ω n hn => upperCopy_phase I _ a _ ω)
    (fun ω => by
      show _ = (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I (Gauges.worldKey
          kind o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods
              o)) o b a k).2,
        (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 +
            Gauges.absoluteStartColumn I (Gauges.worldKey kind o (i' • I.periods o)), 0)
      rw [absoluteStartColumn_worldKey]
      simp)
    (fun ω => by
      show _ = (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I (Gauges.worldKey
          kind o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods
              o)) o b a k).2,
        (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 +
            Gauges.absoluteStartColumn I (Gauges.worldKey kind o (i' • I.periods o)), 0)
      rw [absoluteStartColumn_worldKey]
      simp only [Prod.mk.injEq, true_and, and_true]
      push_cast
      omega)

/-- **Trip 4**: the upper comparison road at the end column, then the reference at the end.** -/
theorem trip_four (I : Run P p S) (hI : Improvement.Side I) (kind : WorldKind) (o b : Fin 2)
    (i' : ℤ) (W : WorldKey) (hW : W = Gauges.worldKey kind o (i' • I.periods o))
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I W o b a k 4 ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I W o b a k 5 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 4 ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 5 ω) ω -
        Gauges.potential hPF hp hMoment hμ I (commonRouteLabel I W o b a k 4 ω) ω)| ∂I.Q F) ≤
        ((1 : ℕ) : ℝ) * (51 * I.β) := by
  subst hW
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  obtain ⟨hts, hte⟩ := route_ends I kind o b i' a k
  have ts1 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 - 4 * (phasedRadius I : ℤ) := by
    rw [hts]; rfl
  have ts2 : (commonRouteStart I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 := by
    rw [hts]; simp
  have te1 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).1 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have te2 : (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).2 =
      (Gauges.registration I a (Gauges.worldKey kind o (i' • I.periods o), preservedCopy I o b, k,
          0)).2 + 4 * (phasedRadius I : ℤ) := by
    rw [hte]; rfl
  have hR0 : (0 : ℤ) ≤ (phasedRadius I : ℤ) := Int.natCast_nonneg _
  exact trip_of_chain hPF hp hMoment hμ I hI _ o b a k ⟨4, by norm_num⟩
    (fun ω => Gauges.phase I (Gauges.wallCopy I (Gauges.worldKey kind o (i' • I.periods o))
        ((commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 + i')) ω)
    (phaseMeasurable_phase I _) 1
    (fun φ n => if n = 0 then (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I
        (Gauges.worldKey kind o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i'
            • I.periods o)) o b a k).2, (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods
                o)) o b a k).1 + i', 0)
      else refLabel I (Gauges.worldKey kind o (i' • I.periods o)) i' a (commonRouteEnd I
          (Gauges.worldKey kind o (i' • I.periods o)) o b a k) φ)
    (fun φ n => if n = 0 then ⟨0, I.plan.phaseSize.pos⟩ else φ)
    (fun φ n => by split_ifs <;> rfl)
    (fun φ n hn => by
      obtain rfl : n = 0 := by omega
      simp only [↓reduceIte, Nat.zero_add, one_ne_zero]
      obtain ⟨r1, r2, r3⟩ := registration_refLabel I kind o i' a (commonRouteEnd I (Gauges.worldKey
          kind o (i' • I.periods o)) o b a k) φ hPE
      rw [registration_upperLabel I kind o i' a _ _ hPE, r1]
      simp only [add_sub_cancel_right, sub_self, abs_zero, zero_add]
      rw [abs_le]
      constructor <;> omega)
    (fun φ n hn => by
      obtain rfl : n = 0 := by omega
      simp only [↓reduceIte, labelWorld]
      rw [registration_upperLabel I kind o i' a _ _ hPE]
      refine localSpatial_subset_support I _ o b a k ⟨4, by norm_num⟩ _ ?_ ?_ ?_ ?_ <;>
        simp only [commonRouteVertex, min_self, max_self] <;> omega)
    (fun ω n hn => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp only [↓reduceIte]
        exact upperCopy_phase I _ a _ ω
      · simp only [one_ne_zero, ↓reduceIte]
        rfl)
    (fun ω => by
      simp only [↓reduceIte]
      show _ = (Gauges.worldKey kind o (i' • I.periods o), upperComparisonCopy I (Gauges.worldKey
          kind o (i' • I.periods o)) a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods
              o)) o b a k).2,
        (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o)) o b a k).1 +
            Gauges.absoluteStartColumn I (Gauges.worldKey kind o (i' • I.periods o)), 0)
      rw [absoluteStartColumn_worldKey])
    (fun ω => by
      simp only [one_ne_zero, ↓reduceIte]
      show _ = phasedReference I _ a (commonRouteEnd I (Gauges.worldKey kind o (i' • I.periods o))
          o b a k) ω
      rw [phasedReference_refLabel I kind o i' a _ ω hPE])

/-- The comparison and transition worlds start at a multiple of their period. -/
theorem world_form (I : Run P p S) (o b : Fin 2) (w : WorldKey)
    (hw : w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
      ∃ side i, w = transitionKey I o side i) :
    ∃ (kind : WorldKind) (i' : ℤ), w = Gauges.worldKey kind o (i' • I.periods o) := by
  rcases hw with rfl | ⟨side, i, rfl⟩
  · split_ifs
    · exact ⟨WorldKind.primary, 0, by rw [zero_smul]; rfl⟩
    · exact ⟨WorldKind.spare, 0, by rw [zero_smul]; rfl⟩
  · exact ⟨_, i, rfl⟩

/-- **One trip has a local representative** within `8R′ · 51 β`. -/
theorem commonRoute_trip (I : Run P p S) (hI : Improvement.Side I) (o b : Fin 2) (w : WorldKey)
    (hw : w = (if b = 0 then primaryKey o else spareComparisonKey o) ∨
      ∃ side i, w = transitionKey I o side i)
    (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (j : Fin 5) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation
        (commonRouteSupport I w o b a k j ∪ Fields.phaseCoordinates (I := I))] e ∧
      Integrable e (I.Q F) ∧
      Integrable (fun ω => Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I w o b a k ⟨j.val + 1, by omega⟩ ω) ω -
        Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I w o b a k ⟨j.val, by omega⟩ ω) ω) (I.Q F) ∧
      (∫ ω, |e ω - (Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I w o b a k ⟨j.val + 1, by omega⟩ ω) ω -
        Gauges.potential hPF hp hMoment hμ I
          (commonRouteLabel I w o b a k ⟨j.val, by omega⟩ ω) ω)| ∂I.Q F) ≤
        ((8 * phasedRadius I : ℕ) : ℝ) * (51 * I.β) := by
  obtain ⟨kind, i', hW⟩ := world_form I o b w hw
  have hβ : (0 : ℝ) ≤ 51 * I.β := by have := I.β_pos; positivity
  have hR : (1 : ℝ) ≤ ((8 * phasedRadius I : ℕ) : ℝ) := by
    have : 1 ≤ 8 * phasedRadius I := by unfold phasedRadius; omega
    exact_mod_cast this
  have hR4 : ((4 * phasedRadius I : ℕ) : ℝ) ≤ ((8 * phasedRadius I : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 4 * phasedRadius I ≤ 8 * phasedRadius I)
  have hR1 : ((1 : ℕ) : ℝ) ≤ ((8 * phasedRadius I : ℕ) : ℝ) := by exact_mod_cast hR
  fin_cases j
  · obtain ⟨e, h1, h2, h3, h4⟩ := trip_zero hPF hp hMoment hμ I hI kind o b i' w hW a k
    exact ⟨e, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hR1 hβ)⟩
  · obtain ⟨e, h1, h2, h3, h4⟩ := trip_one hPF hp hMoment hμ I hI kind o b i' w hW a k
    exact ⟨e, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hR4 hβ)⟩
  · obtain ⟨e, h1, h2, h3, h4⟩ := trip_two hPF hp hMoment hμ I hI kind o b i' w hW a k
    exact ⟨e, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hR1 hβ)⟩
  · obtain ⟨e, h1, h2, h3, h4⟩ := trip_three hPF hp hMoment hμ I hI kind o b i' w hW a k
    exact ⟨e, h1, h2, h3, h4⟩
  · obtain ⟨e, h1, h2, h3, h4⟩ := trip_four hPF hp hMoment hμ I hI kind o b i' w hW a k
    exact ⟨e, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hR1 hβ)⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
