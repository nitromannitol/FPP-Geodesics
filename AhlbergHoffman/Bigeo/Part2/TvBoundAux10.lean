/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.TvBoundAux3
public import AhlbergHoffman.Bigeo.Part2.TvBoundAux5
public import AhlbergHoffman.Infra.RayGlue

/-!
# Uniform counting of edges by height
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

/-- The four unit steps. -/
def tvSteps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

theorem tv_grid_adj_sub_mem {a b : ℤ × ℤ} (h : grid.Adj a b) : b - a ∈ tvSteps := by
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · rcases h with h | h
    · subst h; simp [tvSteps]
    · subst h; simp [tvSteps]
  · rcases h with h | h
    · subst h; simp [tvSteps]
    · subst h; simp [tvSteps]

theorem tv_steps_card : tvSteps.card ≤ 4 := by
  unfold tvSteps
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))

/-- The chart points of height `h` near column `k`. -/
def tvBox (k : ℤ) (N : ℤ) (h : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (k - N) (k + N) ×ˢ {(h : ℤ), -(h : ℤ)}

theorem tv_box_card (k N : ℤ) (h : ℕ) : (tvBox k N h).card ≤ 2 * (2 * N + 1).toNat := by
  unfold tvBox
  rw [Finset.card_product, Int.card_Icc]
  have : ({(h : ℤ), -(h : ℤ)} : Finset ℤ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have e : (k + N + 1 - (k - N)).toNat = (2 * N + 1).toNat := by congr 1; ring
  rw [e]; nlinarith

theorem tv_height_count {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (k : ℤ) (R : ℕ) (h : ℕ) :
    (((tv_region_finite S k R).toFinset.filter (fun e => S.height e = h)).card : ℝ) ≤
      4 * (2 * (2 * ((⌈1 + ((h : ℝ) + S.H₀) / S.J.s⌉ : ℤ) : ℝ) + 1)) := by
  classical
  set N : ℤ := ⌈1 + ((h : ℝ) + S.H₀) / S.J.s⌉ with hN
  let q : (ℤ × ℤ) × (ℤ × ℤ) → Sym2 (ℤ × ℤ) :=
    fun p => s(S.J.F.R.symm p.1, S.J.F.R.symm (p.1 + p.2))
  have hsub : ((tv_region_finite S k R).toFinset.filter (fun e => S.height e = h)).image
      Subtype.val ⊆ (tvBox k N h ×ˢ tvSteps).image q := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
    have hreg : e ∈ S.region k R := (tv_region_finite S k R).mem_toFinset.1 he1
    obtain ⟨e, hg⟩ := e
    induction e using Sym2.inductionOn with
    | _ u v =>
    have hadj : grid.Adj u v := hg
    change s(u, v) ∈ _
    -- key claim for an endpoint
    have claim : ∀ u v : ℤ × ℤ, grid.Adj u v → (S.J.x2 u).natAbs = h →
        |((S.J.x1 u : ℤ) : ℝ) - k| ≤ (N : ℝ) → s(u, v) ∈ (tvBox k N h ×ˢ tvSteps).image q := by
      intro u v hadj h2 h1
      rw [Finset.mem_image]
      refine ⟨(S.J.F.R u, S.J.F.R v - S.J.F.R u), ?_, ?_⟩
      · rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · unfold tvBox
          rw [Finset.mem_product]
          refine ⟨?_, ?_⟩
          · have h1' : |S.J.x1 u - k| ≤ N := by exact_mod_cast h1
            obtain ⟨a, b⟩ := abs_le.1 h1'
            rw [Finset.mem_Icc]
            change k - N ≤ S.J.x1 u ∧ S.J.x1 u ≤ k + N
            constructor <;> linarith
          · change (S.J.x2 u) ∈ ({(h : ℤ), -(h : ℤ)} : Finset ℤ)
            rcases Int.natAbs_eq (S.J.x2 u) with e | e <;> rw [h2] at e <;> simp [e]
        · exact tv_grid_adj_sub_mem (AhlbergHoffman.Glue.grid_eq_squareLattice ▸ (S.J.F.adj_iff _ _).2 (AhlbergHoffman.Glue.grid_eq_squareLattice ▸ hadj))
      · simp only [q, add_sub_cancel, AddEquiv.symm_apply_apply]
    have hh : S.height ⟨s(u, v), hg⟩ = max (S.J.x2 u).natAbs (S.J.x2 v).natAbs := by
      simp [PertSetup.height]
    have hbound : ∀ w ∈ (s(u, v) : Sym2 (ℤ × ℤ)), |((S.J.x1 w : ℤ) : ℝ) - k| ≤ (N : ℝ) := by
      intro w hw
      have := hreg.2 w hw
      have hh' : (S.height ⟨s(u, v), hg⟩ : ℝ) = h := by exact_mod_cast he2
      calc _ ≤ _ := this
        _ = _ := by rw [hh']
        _ ≤ _ := Int.le_ceil _
    rcases max_choice (S.J.x2 u).natAbs (S.J.x2 v).natAbs with m | m
    · rw [hh, m] at he2
      exact claim u v hadj he2 (hbound u (Sym2.mem_mk_left _ _))
    · rw [hh, m] at he2
      rw [Sym2.eq_swap]
      exact claim v u hadj.symm he2 (hbound v (Sym2.mem_mk_right _ _))
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc1
  have hc2 := Finset.card_image_le (s := tvBox k N h ×ˢ tvSteps) (f := q)
  rw [Finset.card_product] at hc2
  have hc3 := tv_box_card k N h
  have hc4 := tv_steps_card
  have hc5 : (tvBox k N h).card * tvSteps.card ≤ (2 * (2 * N + 1).toNat) * 4 :=
    Nat.mul_le_mul hc3 hc4
  have hcard : ((tv_region_finite S k R).toFinset.filter (fun e => S.height e = h)).card ≤
      (2 * (2 * N + 1).toNat) * 4 := hc1.trans (hc2.trans hc5)
  have hNpos : 0 ≤ N := by
    rw [hN]; apply Int.ceil_nonneg
    have : 0 ≤ ((h : ℝ) + S.H₀) / S.J.s := by have := S.J.s_pos; positivity
    linarith
  have ht : ((2 * N + 1).toNat : ℝ) = 2 * (N : ℝ) + 1 := by
    have : ((2 * N + 1).toNat : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : (((2 * N + 1).toNat : ℤ) : ℝ) = ((2 * N + 1 : ℤ) : ℝ) := by rw [this]
    push_cast at h2
    exact h2
  have := (Nat.cast_le (α := ℝ)).2 hcard
  push_cast at this
  rw [ht] at this
  linarith

theorem tv_height_count_le {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (k : ℤ) (R : ℕ) (h : ℕ) :
    (((tv_region_finite S k R).toFinset.filter (fun e => S.height e = h)).card : ℝ) ≤
      (40 + 16 / S.J.s) * ((h : ℝ) + S.H₀ + 1) := by
  have h1 := tv_height_count S k R h
  have hs := S.J.s_pos
  have h2 : ((⌈1 + ((h : ℝ) + S.H₀) / S.J.s⌉ : ℤ) : ℝ) ≤ 1 + ((h : ℝ) + S.H₀) / S.J.s + 1 :=
    (Int.ceil_lt_add_one _).le
  have h3 : 0 ≤ (h : ℝ) + S.H₀ := by positivity
  have h4 : (16 / S.J.s) * ((h : ℝ) + S.H₀ + 1) = 16 * (((h : ℝ) + S.H₀) / S.J.s) + 16 / S.J.s := by
    field_simp
  have h5 : 0 ≤ 16 / S.J.s := by positivity
  nlinarith [mul_nonneg h5 h3]

theorem tv_height_sum_le {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}
    (S : PertSetup μ D₀) (k : ℤ) (R : ℕ) :
    ∑ e ∈ (tv_region_finite S k R).toFinset, S.δ (S.height e) ^ 2 ≤
      ((40 + 16 / S.J.s) * ∑' n : ℕ, ((n : ℝ) + S.H₀ + 1) /
        (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ 2)) * S.η ^ 2 := by
  classical
  have hs := S.J.s_pos
  set F := (tv_region_finite S k R).toFinset with hF
  have hmaps : ∀ e ∈ F, S.height e ∈ Finset.range (R + 1) := fun e he =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((tv_region_finite S k R).mem_toFinset.1 he).1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set w : ℕ → ℝ := fun n => ((n : ℝ) + S.H₀ + 1) /
        (((n : ℝ) + 2) ^ 2 * Real.log ((n : ℝ) + 2) ^ 2) with hw
  have hsum := tv_summable_height_weights S.H₀
  have hwnn : ∀ n, 0 ≤ w n := fun n => by simp only [hw]; positivity
  calc ∑ h ∈ Finset.range (R + 1), ∑ e ∈ F with S.height e = h, S.δ (S.height e) ^ 2
      ≤ ∑ h ∈ Finset.range (R + 1), (40 + 16 / S.J.s) * w h * S.η ^ 2 := by
        apply Finset.sum_le_sum
        intro h _
        have : ∑ e ∈ F with S.height e = h, S.δ (S.height e) ^ 2 =
            ((F.filter (fun e => S.height e = h)).card : ℝ) * S.δ h ^ 2 := by
          rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2])]
          simp
        rw [this]
        have hd : S.δ h ^ 2 = S.η ^ 2 / (((h : ℝ) + 2) ^ 2 * Real.log ((h : ℝ) + 2) ^ 2) := by
          unfold PertSetup.δ; rw [div_pow, mul_pow]
        have hc := tv_height_count_le S k R h
        have hnn : 0 ≤ S.δ h ^ 2 := sq_nonneg _
        calc _ ≤ ((40 + 16 / S.J.s) * ((h : ℝ) + S.H₀ + 1)) * S.δ h ^ 2 :=
              mul_le_mul_of_nonneg_right hc hnn
          _ = _ := by simp only [hw]; rw [hd]; field_simp
    _ = (40 + 16 / S.J.s) * (∑ h ∈ Finset.range (R + 1), w h) * S.η ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
        have := hsum.sum_le_tsum (Finset.range (R + 1)) (fun n _ => hwnn n)
        have h40 : 0 ≤ 40 + 16 / S.J.s := by positivity
        gcongr

end AhlbergHoffman.Bigeo.Part2
