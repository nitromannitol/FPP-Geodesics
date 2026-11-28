/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
public import AhlbergHoffman.Strict.R415.Closure.Numeric.Evidence
public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
import Mathlib.Tactic

/-! # The retained sites of the source record are ordered in the thin cone

The progress argument for the retained pieces of a thin sequence, without a multiplicity
hypothesis: every non-bad piece advances in both `E`-coordinates, every interval around a
retained piece has bad density at most `θh`, so the `E`-coordinates of the cut positions increase
along the retained pieces, and the sites are within `ρs` of their cuts.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- The statements write `l.map (fun a => (a : P4.Plane))`, which elaborates as the
identity map of the coerced list; pairwise relations on it are relations of the sites. -/
theorem pairwise_coe_iff {R : P4.Plane → P4.Plane → Prop} (l : List Access.Site) :
    (l.map (fun a => (a : P4.Plane))).Pairwise R ↔
      l.Pairwise (fun a b : Access.Site => R (a : P4.Plane) (b : P4.Plane)) := by
  simp only [List.pairwise_map, bind_pure_comp, List.map_eq_map]

/-! ### Progress along retained pieces -/

/-- **Progress over every interval around a retained piece.** -/
theorem retained_prog (θ : Access.ThinShape) (M : ℕ) (pos : ℕ → Fin 2 → ℝ) (B R : Finset ℕ)
    {κ₀ Cs θh : ℝ} (hκ₀ : 0 < κ₀) (hCs : 0 ≤ Cs)
    (hgood : ∀ k < M, k ∉ B → ∀ a, κ₀ ≤ eCoord θ.E a (pos (k + 1) - pos k))
    (hstep : ∀ k < M, ‖pos (k + 1) - pos k‖ ≤ Cs)
    (hdens : ∀ i ∈ range M \ R, ∀ a b, b ≤ M → a ≤ i → i < b →
      ((Finset.Ico a b ∩ B).card : ℝ) ≤ θh * (Finset.Ico a b).card)
    (hθh : (matAbsSum θ.E⁻¹ * Cs + κ₀) * θh ≤ κ₀ / 2) :
    ∀ i ∈ range M \ R, ∀ a' b, b ≤ M → a' ≤ i → i < b → ∀ a,
      κ₀ * ((b - a' : ℕ) : ℝ) / 2 ≤ eCoord θ.E a (pos b) - eCoord θ.E a (pos a') := by
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hmi : 0 ≤ mi := matAbsSum_nonneg _
  have hinc : ∀ k < M, ∀ a, -(mi * Cs) ≤ eCoord θ.E a (pos (k + 1) - pos k) ∧
      eCoord θ.E a (pos (k + 1) - pos k) ≤ mi * Cs := by
    intro k hk a
    exact abs_le.1 ((abs_eCoord_le θ.E a _).trans (mul_le_mul_of_nonneg_left (hstep k hk) hmi))
  intro i hi a' b hb hai hib a
  have h := interval_progress B (fun k => eCoord θ.E a (pos k)) hκ₀.le
    (mul_nonneg hmi hCs) zero_le_one (show a' ≤ b by omega)
    (fun k hk hkB => by
      rw [mul_one, ← eCoord_sub]
      exact hgood k (by rw [Finset.mem_Ico] at hk; omega) hkB a)
    (fun k hk => by
      rw [mul_one, ← eCoord_sub]
      exact (hinc k (by rw [Finset.mem_Ico] at hk; omega) a).1)
    (hdens i hi a' b hb hai hib) hθh
  simpa only [mul_one] using h

/-- **The `E`-coordinates of the positions increase from every retained piece on.** -/
theorem retained_mono (θ : Access.ThinShape) (M : ℕ) (pos : ℕ → Fin 2 → ℝ) (B R : Finset ℕ)
    {κ₀ Cs θh : ℝ} (hκ₀ : 0 < κ₀) (hCs : 0 ≤ Cs)
    (hgood : ∀ k < M, k ∉ B → ∀ a, κ₀ ≤ eCoord θ.E a (pos (k + 1) - pos k))
    (hstep : ∀ k < M, ‖pos (k + 1) - pos k‖ ≤ Cs)
    (hdens : ∀ i ∈ range M \ R, ∀ a b, b ≤ M → a ≤ i → i < b →
      ((Finset.Ico a b ∩ B).card : ℝ) ≤ θh * (Finset.Ico a b).card)
    (hθh : (matAbsSum θ.E⁻¹ * Cs + κ₀) * θh ≤ κ₀ / 2) :
    ∀ i ∈ range M \ R, ∀ j, i ≤ j → j ≤ M → ∀ a,
      eCoord θ.E a (pos i) ≤ eCoord θ.E a (pos j) := by
  have hprog := retained_prog θ M pos B R hκ₀ hCs hgood hstep hdens hθh
  intro i hi j hij hjM a
  rcases hij.lt_or_eq with hlt | rfl
  · have h := hprog i hi i j hjM le_rfl hlt a
    have : 0 ≤ κ₀ * ((j - i : ℕ) : ℝ) / 2 := by positivity
    linarith
  · exact le_rfl

/-- **The retained sites are pairwise ordered in the thin cone, up to the rounding `θ.H`.** -/
theorem retained_order (θ : Access.ThinShape) (M : ℕ) (pos : ℕ → Fin 2 → ℝ)
    (site : ℕ → Access.Site) (B R : Finset ℕ) {κ₀ Cs ρs θh : ℝ} (hκ₀ : 0 < κ₀) (hCs : 0 ≤ Cs)
    (hgood : ∀ k < M, k ∉ B → ∀ a, κ₀ ≤ eCoord θ.E a (pos (k + 1) - pos k))
    (hstep : ∀ k < M, ‖pos (k + 1) - pos k‖ ≤ Cs)
    (hdens : ∀ i ∈ range M \ R, ∀ a b, b ≤ M → a ≤ i → i < b →
      ((Finset.Ico a b ∩ B).card : ℝ) ≤ θh * (Finset.Ico a b).card)
    (hθh : (matAbsSum θ.E⁻¹ * Cs + κ₀) * θh ≤ κ₀ / 2)
    (hsite : ∀ i ∈ range M \ R, ‖((site i : Access.Site) : Fin 2 → ℝ) - pos i‖ ≤ ρs)
    (hHord : 2 * matAbsSum θ.E⁻¹ * ρs ≤ θ.H) :
    (((range M \ R).sort (· ≤ ·)).map site).Pairwise
      (fun z w : Access.Site => ∀ a, -θ.H ≤ eCoord θ.E a ((w : Fin 2 → ℝ) - z)) := by
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hmi : 0 ≤ mi := matAbsSum_nonneg _
  set S := range M \ R with hS
  have hSM : ∀ i ∈ S, i < M := fun i hi => by
    rw [hS, Finset.mem_sdiff, Finset.mem_range] at hi; exact hi.1
  have hmono := retained_mono θ M pos B R hκ₀ hCs hgood hstep hdens hθh
  have hsiteE : ∀ i ∈ S, ∀ a,
      eCoord θ.E a (pos i) - mi * ρs ≤ eCoord θ.E a (site i : Fin 2 → ℝ) ∧
      eCoord θ.E a (site i : Fin 2 → ℝ) ≤ eCoord θ.E a (pos i) + mi * ρs := by
    intro i hi a
    have h := abs_le.1 ((abs_eCoord_le θ.E a _).trans
      (mul_le_mul_of_nonneg_left (hsite i hi) hmi))
    rw [eCoord_sub] at h
    constructor <;> linarith [h.1, h.2]
  have hord : ∀ i ∈ S, ∀ j ∈ S, i < j → ∀ a,
      -θ.H ≤ eCoord θ.E a ((site j : Fin 2 → ℝ) - (site i : Fin 2 → ℝ)) := by
    intro i hi j hj hij a
    rw [eCoord_sub]
    have h1 := hmono i hi j hij.le (hSM j hj).le a
    have h2 := (hsiteE i hi a).2
    have h3 := (hsiteE j hj a).1
    linarith
  rw [List.pairwise_map]
  exact (Finset.sortedLT_sort S).pairwise.imp_of_mem fun hi hj hij =>
    hord _ ((Finset.mem_sort (· ≤ ·)).1 hi) _ ((Finset.mem_sort (· ≤ ·)).1 hj) hij

/-- **The retained sites lie in the thin box**, from the start bound, the final coordinates and
the progress. -/
theorem retained_box (θ : Access.ThinShape) (Nsc : ℝ) (M : ℕ) (pos : ℕ → Fin 2 → ℝ)
    (site : ℕ → Access.Site) (B R : Finset ℕ) {κ₀ Cs S₀ ρs θh T₀ T₁ : ℝ} (hκ₀ : 0 < κ₀)
    (hCs : 0 ≤ Cs)
    (hgood : ∀ k < M, k ∉ B → ∀ a, κ₀ ≤ eCoord θ.E a (pos (k + 1) - pos k))
    (hstep : ∀ k < M, ‖pos (k + 1) - pos k‖ ≤ Cs)
    (hstart : ‖pos 0‖ ≤ S₀)
    (hend0 : eCoord θ.E 0 (pos M) ≤ T₀) (hend1 : eCoord θ.E 1 (pos M) ≤ T₁)
    (hdens : ∀ i ∈ range M \ R, ∀ a b, b ≤ M → a ≤ i → i < b →
      ((Finset.Ico a b ∩ B).card : ℝ) ≤ θh * (Finset.Ico a b).card)
    (hθh : (matAbsSum θ.E⁻¹ * Cs + κ₀) * θh ≤ κ₀ / 2)
    (hsite : ∀ i ∈ range M \ R, ‖((site i : Access.Site) : Fin 2 → ℝ) - pos i‖ ≤ ρs)
    (hHlow : matAbsSum θ.E⁻¹ * (S₀ + Cs + ρs) ≤ θ.H)
    (hbox0 : T₀ + matAbsSum θ.E⁻¹ * ρs ≤ θ.c * Nsc + θ.H)
    (hbox1 : T₁ + matAbsSum θ.E⁻¹ * ρs ≤ θ.δ * Nsc + θ.H) :
    ∀ i ∈ range M \ R, P4.InThinBox θ.E θ.H θ.c Nsc θ.δ ((site i : Access.Site) : Fin 2 → ℝ) := by
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hmi : 0 ≤ mi := matAbsSum_nonneg _
  set S := range M \ R with hS
  have hSM : ∀ i ∈ S, i < M := fun i hi => by
    rw [hS, Finset.mem_sdiff, Finset.mem_range] at hi; exact hi.1
  have hprog := retained_prog θ M pos B R hκ₀ hCs hgood hstep hdens hθh
  have hmono := retained_mono θ M pos B R hκ₀ hCs hgood hstep hdens hθh
  have hinc : ∀ k < M, ∀ a, eCoord θ.E a (pos (k + 1) - pos k) ≤ mi * Cs := fun k hk a =>
    (abs_le.1 ((abs_eCoord_le θ.E a _).trans (mul_le_mul_of_nonneg_left (hstep k hk) hmi))).2
  have hv0 : ∀ a, -(mi * S₀) ≤ eCoord θ.E a (pos 0) := fun a =>
    (abs_le.1 ((abs_eCoord_le θ.E a _).trans (mul_le_mul_of_nonneg_left hstart hmi))).1
  have hlow : ∀ i ∈ S, ∀ a, -(mi * S₀) - mi * Cs ≤ eCoord θ.E a (pos i) := by
    intro i hi a
    have h1 := hprog i hi 0 (i + 1) (hSM i hi) (Nat.zero_le _) (Nat.lt_succ_self _) a
    have h2 := hinc i (hSM i hi) a
    rw [eCoord_sub] at h2
    have : 0 ≤ κ₀ * ((i + 1 - 0 : ℕ) : ℝ) / 2 := by positivity
    linarith [hv0 a]
  have hsiteE : ∀ i ∈ S, ∀ a,
      eCoord θ.E a (pos i) - mi * ρs ≤ eCoord θ.E a (site i : Fin 2 → ℝ) ∧
      eCoord θ.E a (site i : Fin 2 → ℝ) ≤ eCoord θ.E a (pos i) + mi * ρs := by
    intro i hi a
    have h := abs_le.1 ((abs_eCoord_le θ.E a _).trans
      (mul_le_mul_of_nonneg_left (hsite i hi) hmi))
    rw [eCoord_sub] at h
    constructor <;> linarith [h.1, h.2]
  intro i hi
  have hlow' : ∀ a, -θ.H ≤ eCoord θ.E a (site i : Fin 2 → ℝ) := by
    intro a
    have := hlow i hi a
    have := (hsiteE i hi a).1
    have e1 : mi * (S₀ + Cs + ρs) = mi * S₀ + mi * Cs + mi * ρs := by ring
    linarith
  have u0 := hmono i hi M (hSM i hi).le le_rfl 0
  have u1 := hmono i hi M (hSM i hi).le le_rfl 1
  have v0 := (hsiteE i hi 0).2
  have v1 := (hsiteE i hi 1).2
  refine ⟨hlow' 0, ?_, hlow' 1, ?_⟩
  · change eCoord θ.E 0 _ ≤ θ.c * Nsc + θ.H; linarith
  · change eCoord θ.E 1 _ ≤ θ.δ * Nsc + θ.H; linarith

/-- **A visiting tour of the retained sites**: the chronological list itself, whose visit length
is bounded by the final coordinates and `4 θ.H` per step. -/
theorem retained_tour (θ : Access.ThinShape) (hE : θ.E * θ.E⁻¹ = 1) (Nsc : ℕ) (M : ℕ)
    (pos : ℕ → Fin 2 → ℝ) (site : ℕ → Access.Site) (B R : Finset ℕ)
    {κ₀ Cs S₀ ρs θh T₀ T₁ : ℝ} (hκ₀ : 0 < κ₀) (hCs : 0 ≤ Cs) (hρs : 0 ≤ ρs)
    (hgood : ∀ k < M, k ∉ B → ∀ a, κ₀ ≤ eCoord θ.E a (pos (k + 1) - pos k))
    (hstep : ∀ k < M, ‖pos (k + 1) - pos k‖ ≤ Cs)
    (hstart : ‖pos 0‖ ≤ S₀)
    (hend0 : eCoord θ.E 0 (pos M) ≤ T₀) (hend1 : eCoord θ.E 1 (pos M) ≤ T₁)
    (hdens : ∀ i ∈ range M \ R, ∀ a b, b ≤ M → a ≤ i → i < b →
      ((Finset.Ico a b ∩ B).card : ℝ) ≤ θh * (Finset.Ico a b).card)
    (hθh : (matAbsSum θ.E⁻¹ * Cs + κ₀) * θh ≤ κ₀ / 2)
    (hsite : ∀ i ∈ range M \ R, ‖((site i : Access.Site) : Fin 2 → ℝ) - pos i‖ ≤ ρs)
    (hHord : 2 * matAbsSum θ.E⁻¹ * ρs ≤ θ.H)
    (hHlow : matAbsSum θ.E⁻¹ * (S₀ + Cs + ρs) ≤ θ.H) (hc : 0 ≤ θ.c)
    (hvisit : matAbsSum θ.E * (T₀ + T₁ + 2 * matAbsSum θ.E⁻¹ * ρs + 4 * θ.H * M) ≤
      θ.c * (Nsc + 1 : ℕ)) :
    ∃ tour : List Access.Site, P4.latticeVisitLength 0 tour ≤ θ.c * (Nsc + 1 : ℕ) ∧
      (((range M \ R).sort (· ≤ ·)).map site).toFinset ⊆ tour.toFinset := by
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hmi : 0 ≤ mi := matAbsSum_nonneg _
  have hmE : 0 ≤ matAbsSum θ.E := matAbsSum_nonneg _
  have hH0 : 0 ≤ θ.H := le_trans (by positivity) hHord
  set S := range M \ R with hS
  have hSM : ∀ i ∈ S, i < M := fun i hi => by
    rw [hS, Finset.mem_sdiff, Finset.mem_range] at hi; exact hi.1
  have hprog := retained_prog θ M pos B R hκ₀ hCs hgood hstep hdens hθh
  have hmono := retained_mono θ M pos B R hκ₀ hCs hgood hstep hdens hθh
  have hpair := retained_order θ M pos site B R hκ₀ hCs hgood hstep hdens hθh hsite hHord
  have hinc : ∀ k < M, ∀ a, eCoord θ.E a (pos (k + 1) - pos k) ≤ mi * Cs := fun k hk a =>
    (abs_le.1 ((abs_eCoord_le θ.E a _).trans (mul_le_mul_of_nonneg_left (hstep k hk) hmi))).2
  have hv0 : ∀ a, -(mi * S₀) ≤ eCoord θ.E a (pos 0) := fun a =>
    (abs_le.1 ((abs_eCoord_le θ.E a _).trans (mul_le_mul_of_nonneg_left hstart hmi))).1
  have hsiteE : ∀ i ∈ S, ∀ a,
      eCoord θ.E a (pos i) - mi * ρs ≤ eCoord θ.E a (site i : Fin 2 → ℝ) ∧
      eCoord θ.E a (site i : Fin 2 → ℝ) ≤ eCoord θ.E a (pos i) + mi * ρs := by
    intro i hi a
    have h := abs_le.1 ((abs_eCoord_le θ.E a _).trans
      (mul_le_mul_of_nonneg_left (hsite i hi) hmi))
    rw [eCoord_sub] at h
    constructor <;> linarith [h.1, h.2]
  have hlow' : ∀ i ∈ S, ∀ a, -θ.H ≤ eCoord θ.E a (site i : Fin 2 → ℝ) := by
    intro i hi a
    have h1 := hprog i hi 0 (i + 1) (hSM i hi) (Nat.zero_le _) (Nat.lt_succ_self _) a
    have h2 := hinc i (hSM i hi) a
    rw [eCoord_sub] at h2
    have : 0 ≤ κ₀ * ((i + 1 - 0 : ℕ) : ℝ) / 2 := by positivity
    have := (hsiteE i hi a).1
    have e1 : mi * (S₀ + Cs + ρs) = mi * S₀ + mi * Cs + mi * ρs := by ring
    linarith [hv0 a]
  have hup : ∀ i ∈ S, eCoord θ.E 0 (site i : Fin 2 → ℝ) ≤ T₀ + mi * ρs ∧
      eCoord θ.E 1 (site i : Fin 2 → ℝ) ≤ T₁ + mi * ρs := by
    intro i hi
    have u0 := hmono i hi M (hSM i hi).le le_rfl 0
    have u1 := hmono i hi M (hSM i hi).le le_rfl 1
    have := (hsiteE i hi 0).2
    have := (hsiteE i hi 1).2
    constructor <;> linarith
  refine ⟨(S.sort (· ≤ ·)).map site, ?_, subset_rfl⟩
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, Finset.sort_empty, List.map_nil]
    simp only [P4.latticeVisitLength]
    exact mul_nonneg hc (Nat.cast_nonneg _)
  · have hstart' : ∀ w ∈ (S.sort (· ≤ ·)).map site, ∀ a,
        -θ.H ≤ eCoord θ.E a ((w : Fin 2 → ℝ) - ((0 : Access.Site) : Fin 2 → ℝ)) := by
      intro w hw a
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      rw [Submodule.coe_zero, sub_zero]
      exact hlow' i ((Finset.mem_sort (· ≤ ·)).1 hi) a
    have hcons := consecOK_of_pairwise _ (0 : Access.Site) hstart' hpair
    have hv := latticeVisitLength_le hE hH0 _ 0 hcons
    have hne : (S.sort (· ≤ ·)).map site ≠ [] := by
      intro h
      rw [List.map_eq_nil_iff] at h
      have := congrArg List.length h
      rw [Finset.length_sort, List.length_nil, Finset.card_eq_zero] at this
      exact hSne.ne_empty this
    obtain ⟨i, hi, hieq⟩ := List.mem_map.1 (getLastD_mem hne 0)
    rw [← hieq, Submodule.coe_zero, eCoord_zero, eCoord_zero] at hv
    have hlen : (((S.sort (· ≤ ·)).map site).length : ℝ) ≤ M := by
      rw [List.length_map, Finset.length_sort]
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range M).le
    have hi' := (Finset.mem_sort (· ≤ ·)).1 hi
    have hinner : eCoord θ.E 0 (site i : Fin 2 → ℝ) - 0 + (eCoord θ.E 1 (site i : Fin 2 → ℝ) - 0) +
        4 * θ.H * (((S.sort (· ≤ ·)).map site).length : ℝ) ≤
        T₀ + T₁ + 2 * mi * ρs + 4 * θ.H * M := by
      have := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 4 * θ.H)
      linarith [(hup i hi').1, (hup i hi').2]
    exact hv.trans ((mul_le_mul_of_nonneg_left hinner hmE).trans hvisit)

/-! ### Cut chains -/

section Cuts

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {K H : ℝ}
  {N : ℕ}

/-- Non-bad pieces of a cut chain advance by `κ' K / 2` in both `E`-coordinates, and every piece
moves by at most `2 K`. -/
theorem cuts_good_step (θ : Access.ThinShape)
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hH10 : H < K / 10) (hN : 0 < N) (Ub : Set Plane) (h : Plane →L[ℝ] ℝ) {κ' : ℝ}
    (hκ' : 0 < κ') (hcone : ∀ x ∈ Ub, ∀ a, κ' * ‖φ x‖ ≤ eCoord θ.E a (φ x)) :
    (∀ k < N - 1, k ∉ (range (N - 1)).filter (fun i =>
      IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))) → ∀ a,
      κ' * K / 2 ≤ eCoord θ.E a (Geometry.walkCoordinates φ n γ (cutVisit p (k + 1)) -
        Geometry.walkCoordinates φ n γ (cutVisit p k))) ∧
    (∀ k < N - 1, ‖Geometry.walkCoordinates φ n γ (cutVisit p (k + 1)) -
      Geometry.walkCoordinates φ n γ (cutVisit p k)‖ ≤ 2 * K) := by
  have hH0 : 0 ≤ H := le_trans dist_nonneg (p.near_mark ⟨0, hN⟩)
  have hHK : H ≤ K := by linarith
  refine ⟨fun k hk hkB a => ?_, fun k hk => ?_⟩
  · have hnb : ¬ IsBadPiece Ub h n γ (cutVisit p k) (cutVisit p (k + 1)) := fun hb =>
      hkB (mem_filter.2 ⟨mem_range.2 hk, hb⟩)
    have hx : (1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
        toPlane (γ.getVert (cutVisit p k))) ∈ Ub := by
      by_contra hx
      exact hnb (Or.inl hx)
    have hwc : Geometry.walkCoordinates φ n γ (cutVisit p (k + 1)) -
        Geometry.walkCoordinates φ n γ (cutVisit p k) =
        φ ((1 / n) • (toPlane (γ.getVert (cutVisit p (k + 1))) -
          toPlane (γ.getVert (cutVisit p k)))) := by
      rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast, ← map_sub,
        ← smul_sub]
    have hdisp := (p.displacement hH10 ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl).1
    rw [← cutVisit_cast p (show k < N by omega), ← cutVisit_cast p (show k + 1 < N by omega),
      dist_comm, dist_eq_norm, hwc] at hdisp
    rw [hwc]
    have := hcone _ hx a
    nlinarith
  · rw [← dist_eq_norm]
    exact dist_cutVisit_succ_le p hHK (h := k) (by omega)

/-- **The retained sites of a cut chain are pairwise ordered in the thin cone.** -/
theorem cuts_order (θ : Access.ThinShape)
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hH10 : H < K / 10) (hN : 0 < N) (Ub : Set Plane) (h : Plane →L[ℝ] ℝ) {κ' ρs θh : ℝ}
    (hκ' : 0 < κ') (hcone : ∀ x ∈ Ub, ∀ a, κ' * ‖φ x‖ ≤ eCoord θ.E a (φ x))
    (site : ℕ → Access.Site)
    (hsite : ∀ i < N - 1,
      ‖(site i : Fin 2 → ℝ) - Geometry.walkCoordinates φ n γ (cutVisit p i)‖ ≤ ρs)
    (hθh : (4 * matAbsSum θ.E⁻¹ + κ') * θh ≤ κ' / 2)
    (hHord : 2 * matAbsSum θ.E⁻¹ * ρs ≤ θ.H) (R : Finset ℕ)
    (hdens : ∀ i ∈ range (N - 1) \ R, ∀ a b, b ≤ N - 1 → a ≤ i → i < b →
      ((Finset.Ico a b ∩ (range (N - 1)).filter fun i =>
        IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))).card : ℝ) ≤
        θh * (Finset.Ico a b).card) :
    (((range (N - 1) \ R).sort (· ≤ ·)).map site).Pairwise
      (fun z w : Access.Site => ∀ a, -θ.H ≤ eCoord θ.E a ((w : Fin 2 → ℝ) - z)) := by
  have hH0 : 0 ≤ H := le_trans dist_nonneg (p.near_mark ⟨0, hN⟩)
  have hK : 0 < K := by linarith
  obtain ⟨hgood, hstep⟩ := cuts_good_step θ p hH10 hN Ub h hκ' hcone
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hθh' : (mi * (2 * K) + κ' * K / 2) * θh ≤ κ' * K / 2 / 2 := by
    have e1 : (mi * (2 * K) + κ' * K / 2) * θh = K / 2 * ((4 * mi + κ') * θh) := by ring
    have e2 : κ' * K / 2 / 2 = K / 2 * (κ' / 2) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hθh (by positivity)
  exact retained_order θ (N - 1) (fun k => Geometry.walkCoordinates φ n γ (cutVisit p k)) site
    ((range (N - 1)).filter fun i => IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))) R
    (κ₀ := κ' * K / 2) (Cs := 2 * K) (by positivity) (by positivity) hgood hstep hdens hθh'
    (fun i hi => hsite i (mem_range.1 (mem_sdiff.1 hi).1)) hHord

/-- **The retained sites of a cut chain lie in the thin box.** -/
theorem cuts_box (θ : Access.ThinShape)
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hH10 : H < K / 10) (hN : 0 < N)
    (hres : ∀ s ∈ Set.Icc (p.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates φ n γ s)
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) < K)
    (Ub : Set Plane) (h : Plane →L[ℝ] ℝ) {κ' ρs θh : ℝ}
    (hκ' : 0 < κ') (hcone : ∀ x ∈ Ub, ∀ a, κ' * ‖φ x‖ ≤ eCoord θ.E a (φ x)) (Nsc : ℝ)
    (site : ℕ → Access.Site)
    (hsite : ∀ i < N - 1,
      ‖(site i : Fin 2 → ℝ) - Geometry.walkCoordinates φ n γ (cutVisit p i)‖ ≤ ρs)
    (hθh : (4 * matAbsSum θ.E⁻¹ + κ') * θh ≤ κ' / 2)
    (hHlow : matAbsSum θ.E⁻¹ * (3 * K + ρs) ≤ θ.H)
    (hbox0 : eCoord θ.E 0 (φ ((1 / n) • toPlane z)) + matAbsSum θ.E⁻¹ * (2 * K + ρs) ≤
      θ.c * Nsc + θ.H)
    (hbox1 : eCoord θ.E 1 (φ ((1 / n) • toPlane z)) + matAbsSum θ.E⁻¹ * (2 * K + ρs) ≤
      θ.δ * Nsc + θ.H) (R : Finset ℕ)
    (hdens : ∀ i ∈ range (N - 1) \ R, ∀ a b, b ≤ N - 1 → a ≤ i → i < b →
      ((Finset.Ico a b ∩ (range (N - 1)).filter fun i =>
        IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))).card : ℝ) ≤
        θh * (Finset.Ico a b).card) :
    ∀ i ∈ range (N - 1) \ R,
      P4.InThinBox θ.E θ.H θ.c Nsc θ.δ ((site i : Access.Site) : Fin 2 → ℝ) := by
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hmi : 0 ≤ mi := matAbsSum_nonneg _
  have hH0 : 0 ≤ H := le_trans dist_nonneg (p.near_mark ⟨0, hN⟩)
  have hK : 0 < K := by linarith
  have hHK : H ≤ K := by linarith
  obtain ⟨hgood, hstep⟩ := cuts_good_step θ p hH10 hN Ub h hκ' hcone
  have hz : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
  have hwc0 : Geometry.walkCoordinates φ n γ (0 : ℝ) = 0 := by
    have := Geometry.walkCoordinates_natCast φ n γ 0
    rw [Nat.cast_zero] at this
    rw [this, SimpleGraph.Walk.getVert_zero, hz, smul_zero, map_zero]
  have hwcend : Geometry.walkCoordinates φ n γ (γ.length : ℝ) = φ ((1 / n) • toPlane z) := by
    rw [Geometry.walkCoordinates_natCast, SimpleGraph.Walk.getVert_length]
  have hstart : ‖Geometry.walkCoordinates φ n γ (cutVisit p 0)‖ ≤ K := by
    have := dist_cutVisit_zero_le p hN
    rw [hwc0, dist_zero_right] at this
    exact this
  have hlast := dist_cutVisit_last_le p hHK hres hN
  rw [hwcend, dist_comm, dist_eq_norm] at hlast
  have hend : ∀ a, eCoord θ.E a (Geometry.walkCoordinates φ n γ (cutVisit p (N - 1))) ≤
      eCoord θ.E a (φ ((1 / n) • toPlane z)) + mi * (2 * K) := by
    intro a
    have h1 := (abs_le.1 ((abs_eCoord_le θ.E a _).trans
      (mul_le_mul_of_nonneg_left hlast hmi))).2
    rw [eCoord_sub] at h1
    linarith
  have hθh' : (mi * (2 * K) + κ' * K / 2) * θh ≤ κ' * K / 2 / 2 := by
    have e1 : (mi * (2 * K) + κ' * K / 2) * θh = K / 2 * ((4 * mi + κ') * θh) := by ring
    have e2 : κ' * K / 2 / 2 = K / 2 * (κ' / 2) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hθh (by positivity)
  refine retained_box θ Nsc (N - 1) (fun k => Geometry.walkCoordinates φ n γ (cutVisit p k)) site
    ((range (N - 1)).filter fun i => IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))) R
    (κ₀ := κ' * K / 2) (Cs := 2 * K) (S₀ := K)
    (T₀ := eCoord θ.E 0 (φ ((1 / n) • toPlane z)) + mi * (2 * K))
    (T₁ := eCoord θ.E 1 (φ ((1 / n) • toPlane z)) + mi * (2 * K))
    (by positivity) (by positivity) hgood hstep hstart (hend 0) (hend 1) hdens hθh'
    (fun i hi => hsite i (mem_range.1 (mem_sdiff.1 hi).1)) ?_ ?_ ?_
  · have e : K + 2 * K + ρs = 3 * K + ρs := by ring
    rw [e]; exact hHlow
  · have e : mi * (2 * K + ρs) = mi * (2 * K) + mi * ρs := by ring
    linarith
  · have e : mi * (2 * K + ρs) = mi * (2 * K) + mi * ρs := by ring
    linarith

/-- **A visiting tour of the retained sites of a cut chain**, with the number of exit marks
bounded through the walk length. -/
theorem cuts_tour (θ : Access.ThinShape) (hE : θ.E * θ.E⁻¹ = 1)
    (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (hH10 : H < K / 10) (hN : 0 < N) (hn : 0 < n)
    (hres : ∀ s ∈ Set.Icc (p.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates φ n γ s)
        (Geometry.walkCoordinates φ n γ (p.marks.time (Fin.last N))) < K)
    (Ub : Set Plane) (h : Plane →L[ℝ] ℝ) {κ' ρs θh Lw : ℝ}
    (hκ' : 0 < κ') (hρs : 0 ≤ ρs) (hcone : ∀ x ∈ Ub, ∀ a, κ' * ‖φ x‖ ≤ eCoord θ.E a (φ x))
    (Nsc : ℕ) (site : ℕ → Access.Site)
    (hsite : ∀ i < N - 1,
      ‖(site i : Fin 2 → ℝ) - Geometry.walkCoordinates φ n γ (cutVisit p i)‖ ≤ ρs)
    (hθh : (4 * matAbsSum θ.E⁻¹ + κ') * θh ≤ κ' / 2)
    (hHord : 2 * matAbsSum θ.E⁻¹ * ρs ≤ θ.H)
    (hHlow : matAbsSum θ.E⁻¹ * (3 * K + ρs) ≤ θ.H) (hc : 0 ≤ θ.c)
    (hlen : (γ.length : ℝ) ≤ Lw)
    (hvisit : matAbsSum θ.E * (eCoord θ.E 0 (φ ((1 / n) • toPlane z)) +
      eCoord θ.E 1 (φ ((1 / n) • toPlane z)) + 2 * matAbsSum θ.E⁻¹ * (2 * K + ρs) +
      4 * θ.H * (Geometry.frameStepBound φ * Lw / (n * K))) ≤ θ.c * (Nsc + 1 : ℕ))
    (R : Finset ℕ)
    (hdens : ∀ i ∈ range (N - 1) \ R, ∀ a b, b ≤ N - 1 → a ≤ i → i < b →
      ((Finset.Ico a b ∩ (range (N - 1)).filter fun i =>
        IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1))).card : ℝ) ≤
        θh * (Finset.Ico a b).card) :
    ∃ tour : List Access.Site, P4.latticeVisitLength 0 tour ≤ θ.c * (Nsc + 1 : ℕ) ∧
      (((range (N - 1) \ R).sort (· ≤ ·)).map site).toFinset ⊆ tour.toFinset := by
  set mi := matAbsSum θ.E⁻¹ with hmi_def
  have hmi : 0 ≤ mi := matAbsSum_nonneg _
  have hH0 : 0 ≤ H := le_trans dist_nonneg (p.near_mark ⟨0, hN⟩)
  have hK : 0 < K := by linarith
  have hHK : H ≤ K := by linarith
  obtain ⟨hgood, hstep⟩ := cuts_good_step θ p hH10 hN Ub h hκ' hcone
  have hz : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
  have hwc0 : Geometry.walkCoordinates φ n γ (0 : ℝ) = 0 := by
    have := Geometry.walkCoordinates_natCast φ n γ 0
    rw [Nat.cast_zero] at this
    rw [this, SimpleGraph.Walk.getVert_zero, hz, smul_zero, map_zero]
  have hwcend : Geometry.walkCoordinates φ n γ (γ.length : ℝ) = φ ((1 / n) • toPlane z) := by
    rw [Geometry.walkCoordinates_natCast, SimpleGraph.Walk.getVert_length]
  have hstart : ‖Geometry.walkCoordinates φ n γ (cutVisit p 0)‖ ≤ K := by
    have := dist_cutVisit_zero_le p hN
    rw [hwc0, dist_zero_right] at this
    exact this
  have hlast := dist_cutVisit_last_le p hHK hres hN
  rw [hwcend, dist_comm, dist_eq_norm] at hlast
  have hend : ∀ a, eCoord θ.E a (Geometry.walkCoordinates φ n γ (cutVisit p (N - 1))) ≤
      eCoord θ.E a (φ ((1 / n) • toPlane z)) + mi * (2 * K) := by
    intro a
    have h1 := (abs_le.1 ((abs_eCoord_le θ.E a _).trans
      (mul_le_mul_of_nonneg_left hlast hmi))).2
    rw [eCoord_sub] at h1
    linarith
  have hθh' : (mi * (2 * K) + κ' * K / 2) * θh ≤ κ' * K / 2 / 2 := by
    have e1 : (mi * (2 * K) + κ' * K / 2) * θh = K / 2 * ((4 * mi + κ') * θh) := by ring
    have e2 : κ' * K / 2 / 2 = K / 2 * (κ' / 2) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hθh (by positivity)
  have hfs : 0 ≤ Geometry.frameStepBound φ :=
    zero_le_one.trans (Geometry.one_le_frameStepBound φ)
  have hNb : ((N - 1 : ℕ) : ℝ) ≤ Geometry.frameStepBound φ * Lw / (n * K) := by
    have hbud := p.marks.count_budget (Geometry.walkCoordinates_lipschitz φ hn γ)
    simp only [Geometry.walkSpeed, sub_zero] at hbud
    rw [le_div_iff₀ (mul_pos hn hK)]
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) * (n * K) ≤ N * (n * K) :=
          mul_le_mul_of_nonneg_right hN1 (by positivity)
      _ = N * K * n := by ring
      _ ≤ Geometry.frameStepBound φ / n * γ.length * n :=
        mul_le_mul_of_nonneg_right hbud hn.le
      _ = Geometry.frameStepBound φ * γ.length := by field_simp
      _ ≤ Geometry.frameStepBound φ * Lw := mul_le_mul_of_nonneg_left hlen hfs
  refine retained_tour θ hE Nsc (N - 1) (fun k => Geometry.walkCoordinates φ n γ (cutVisit p k))
    site ((range (N - 1)).filter fun i => IsBadPiece Ub h n γ (cutVisit p i) (cutVisit p (i + 1)))
    R (κ₀ := κ' * K / 2) (Cs := 2 * K) (S₀ := K)
    (T₀ := eCoord θ.E 0 (φ ((1 / n) • toPlane z)) + mi * (2 * K))
    (T₁ := eCoord θ.E 1 (φ ((1 / n) • toPlane z)) + mi * (2 * K))
    (by positivity) (by positivity) hρs hgood hstep hstart (hend 0) (hend 1) hdens hθh'
    (fun i hi => hsite i (mem_range.1 (mem_sdiff.1 hi).1)) hHord ?_ hc ?_
  · have e : K + 2 * K + ρs = 3 * K + ρs := by ring
    rw [e]; exact hHlow
  · have hmE := matAbsSum_nonneg θ.E
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hmE) hvisit
    have hθH : 0 ≤ θ.H := le_trans (by positivity) hHord
    have := mul_le_mul_of_nonneg_left hNb (by positivity : (0 : ℝ) ≤ 4 * θ.H)
    have e : 2 * mi * (2 * K + ρs) = 2 * mi * ρs + 2 * (mi * (2 * K)) := by ring
    linarith

end Cuts

/-! ### The source frame and the numeric source geometry -/

theorem sourceFrame_apply {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
    {S : Schedule μ} (I : Run P p S) (o : Fin 2) (x : Plane) :
    Closure.sourceFrame I o x = orientedFrame I.plan.g o x := by
  fin_cases o <;> funext i <;> fin_cases i <;> rfl

/-- The source-geometry facts used by the retained-site estimates (OrderedNumeric, its twelfth
clause). -/
theorem sourceGeometry_facts {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm} {p : ℝ}
    {f : FlatFace μ} {b : Plan f} {o : Fin 2} {θ : Access.ThinShape} {ch : ExtractionChoices}
    (hg : sourceGeometry (P := P) (F := F) (p := p) b o θ ch) :
    θ.E * θ.E⁻¹ = 1 ∧ 0 ≤ θ.c ∧ ch.H < ch.K / 10 ∧ 0 < ch.κ' ∧
      (∀ x ∈ ch.Ub, ∀ a, ch.κ' * ‖orientedFrame b.g o x‖ ≤ eCoord θ.E a ((orientedFrame b.g o) x)) ∧
      (4 * matAbsSum θ.E⁻¹ + ch.κ') * ch.θh ≤ ch.κ' / 2 ∧
      2 * matAbsSum θ.E⁻¹ * ch.ρs ≤ θ.H ∧
      matAbsSum θ.E⁻¹ * (3 * ch.K + ch.ρs) ≤ θ.H ∧
      (∀ x ∈ ch.Ub, ‖orientedFrame b.g o x‖ / 4 ≤ f.h x) ∧ 1 ≤ ch.ρs ∧
      (8 * (|f.h (Recipes.Output.outputDirection b.g o)| +
        |f.h (Recipes.Output.outputDirection b.g (Gauges.transverse o))|) + 1) * ch.θh ≤ 1 / 8 ∧
      4 + 64 * (|f.h (Recipes.Output.outputDirection b.g o)| +
        |f.h (Recipes.Output.outputDirection b.g (Gauges.transverse o))|) * (ch.ρs + 1) / ch.K ≤
        θ.m₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c27, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, c42, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c57, c58,
    c59, c60, c61, c62, -, c64, c65, c66, c67⟩ := hg
  exact ⟨c57, c27, c42, c58, c59, c60, c61, c62, c64, c65, c66, c67⟩

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- The source geometry of a source run, from OrderedNumeric. -/
theorem sourceGeometry_run (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :
    sourceGeometry (P := P) (F := F) (p := p) I.plan o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, -⟩ := hnum
  exact h12 I.f I.request o

/-- **The retained sites of the source record are pairwise ordered in the thin cone.** -/
theorem retainedSites_order
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ} (hN : 0 < N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) :
    ((retainedSitesAt hPF hp hMoment hμ I o γ
        (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω) ω).map
        (fun a => (a : P4.Plane))).Pairwise
      (fun (z w : P4.Plane) => ∀ (j : Fin 2),
        -(shapeAt hPF hp hMoment hμ I o).H ≤ (shapeAt hPF hp hMoment hμ I o).E⁻¹.mulVec (w - z) j) := by
  refine (pairwise_coe_iff _).2 ?_
  obtain ⟨-, -, hH10, hκ', hcone, hθh, hHord, -, -, hρs, -, -⟩ :=
    sourceGeometry_facts (sourceGeometry_run hPF hp hMoment hμ hnum I o)
  have hcone' : ∀ x ∈ (fineAt hPF hp hMoment hμ I o).Ub, ∀ a,
      (fineAt hPF hp hMoment hμ I o).κ' * ‖sourceFrame I o x‖ ≤
        eCoord (shapeAt hPF hp hMoment hμ I o).E a (sourceFrame I o x) := by
    intro x hx a
    have h := hcone x hx a
    have e : sourceFrame I o x = orientedFrame I.plan.g o x := sourceFrame_apply I o x
    rw [e]
    exact h
  generalize cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω = cuts
  have hsite : ∀ i < N - 1,
      ‖((siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))) :
        Access.Site) : Fin 2 → ℝ) -
        Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts i)‖ ≤
          (fineAt hPF hp hMoment hμ I o).ρs := by
    intro i _
    rw [Geometry.walkCoordinates_natCast]
    exact (norm_siteOf_sub_le _).trans hρs
  have hord := cuts_order (shapeAt hPF hp hMoment hμ I o) cuts hH10 hN
    (fineAt hPF hp hMoment hμ I o).Ub I.f.h hκ' hcone'
    (fun i => siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))))
    hsite hθh hHord
    (Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
      IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ
        (cutVisit cuts i) (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh)
    (fun i hi a b hb hai hib => Geometry.retained_interval_density _ _ _
      (mem_sdiff.1 hi).2 hb hai hib)
  unfold retainedSitesAt
  exact hord

/-- **The retained sites of the source record lie in the thin box.** -/
theorem retainedSites_box
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (hinit : initialBounds hPF hp hMoment hμ I) (o : Fin 2)
    (γ : grid.Walk 0 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    {Mf N : ℕ} (hN : 0 < N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (hres : ∀ u ∈ Set.Icc (marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ u)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time (Fin.last N))) <
        (fineAt hPF hp hMoment hμ I o).K)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) :
    ∀ z ∈ retainedSitesAt hPF hp hMoment hμ I o γ
        (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω) ω,
      P4.InThinBox (shapeAt hPF hp hMoment hμ I o).E (shapeAt hPF hp hMoment hμ I o).H
        (shapeAt hPF hp hMoment hμ I o).c (I.N : ℝ) (shapeAt hPF hp hMoment hμ I o).δ
        (z : P4.Plane) := by
  obtain ⟨-, -, hH10, hκ', hcone, hθh, -, hHlow, -, hρs, -, -⟩ :=
    sourceGeometry_facts (sourceGeometry_run hPF hp hMoment hμ hnum I o)
  have hscale := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c25, c26, -⟩ :=
    hscale
  have hcone' : ∀ x ∈ (fineAt hPF hp hMoment hμ I o).Ub, ∀ a,
      (fineAt hPF hp hMoment hμ I o).κ' * ‖sourceFrame I o x‖ ≤
        eCoord (shapeAt hPF hp hMoment hμ I o).E a (sourceFrame I o x) := by
    intro x hx a
    have h := hcone x hx a
    have e : sourceFrame I o x = orientedFrame I.plan.g o x := sourceFrame_apply I o x
    rw [e]
    exact h
  have hres' : ∀ s ∈ Set.Icc
      ((cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω).marks.time (Fin.last N))
        (γ.length : ℝ),
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ s)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ
          ((cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω).marks.time
            (Fin.last N))) < (fineAt hPF hp hMoment hμ I o).K := hres
  generalize cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω = cuts at hres' ⊢
  have hsite : ∀ i < N - 1,
      ‖((siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))) :
        Access.Site) : Fin 2 → ℝ) -
        Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts i)‖ ≤
          (fineAt hPF hp hMoment hμ I o).ρs := by
    intro i _
    rw [Geometry.walkCoordinates_natCast]
    exact (norm_siteOf_sub_le _).trans hρs
  have hbox := cuts_box (shapeAt hPF hp hMoment hμ I o) cuts hH10 hN hres'
    (fineAt hPF hp hMoment hμ I o).Ub I.f.h hκ' hcone' (I.N : ℝ)
    (fun i => siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))))
    hsite hθh hHlow (by rw [sourceFrame_apply]; exact c25) (by rw [sourceFrame_apply]; exact c26)
    (Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
      IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ
        (cutVisit cuts i) (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh)
    (fun i hi a b hb hai hib => Geometry.retained_interval_density _ _ _
      (mem_sdiff.1 hi).2 hb hai hib)
  intro w hw
  unfold retainedSitesAt at hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
  exact hbox i ((Finset.mem_sort _).1 hi)

/-- **The retained sites of the source extraction lie on a tour of visit length at most
`θ.c (N + 1)`.** -/
theorem retainedSites_tour
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (hinit : initialBounds hPF hp hMoment hμ I) (o : Fin 2)
    (γ : grid.Walk 0 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    (hlen : (γ.length : ℝ) ≤ lengthConstant P F μ (min p 2) *
      latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    {Mf N : ℕ} (hN : 0 < N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (hres : ∀ u ∈ Set.Icc (marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ u)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time (Fin.last N))) <
        (fineAt hPF hp hMoment hμ I o).K)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) :
    ∃ tour : List Access.Site, P4.latticeVisitLength 0 tour ≤
        (shapeAt hPF hp hMoment hμ I o).c * ((I.N + 1 : ℕ) : ℝ) ∧
      (retainedSitesAt hPF hp hMoment hμ I o γ
        (cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω) ω).toFinset ⊆
        tour.toFinset := by
  obtain ⟨hE, hc, hH10, hκ', hcone, hθh, hHord, hHlow, -, hρs, -, -⟩ :=
    sourceGeometry_facts (sourceGeometry_run hPF hp hMoment hμ hnum I o)
  have hscale := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c27⟩ :=
    hscale
  have hframe : sourceFrame I o = orientedFrame I.plan.g o :=
    ContinuousLinearEquiv.ext (funext (sourceFrame_apply I o))
  have hcone' : ∀ x ∈ (fineAt hPF hp hMoment hμ I o).Ub, ∀ a,
      (fineAt hPF hp hMoment hμ I o).κ' * ‖sourceFrame I o x‖ ≤
        eCoord (shapeAt hPF hp hMoment hμ I o).E a (sourceFrame I o x) := by
    rw [hframe]
    exact hcone
  have hvisit : matAbsSum (shapeAt hPF hp hMoment hμ I o).E *
      (eCoord (shapeAt hPF hp hMoment hμ I o).E 0 (sourceFrame I o ((1 / ((I.n : ℕ) : ℝ)) •
        toPlane (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))) +
      eCoord (shapeAt hPF hp hMoment hμ I o).E 1 (sourceFrame I o ((1 / ((I.n : ℕ) : ℝ)) •
        toPlane (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))) +
      2 * matAbsSum (shapeAt hPF hp hMoment hμ I o).E⁻¹ *
        (2 * (fineAt hPF hp hMoment hμ I o).K + (fineAt hPF hp hMoment hμ I o).ρs) +
      4 * (shapeAt hPF hp hMoment hμ I o).H * (Geometry.frameStepBound (sourceFrame I o) *
        (lengthConstant P F μ (min p 2) *
          latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ))) /
        (((I.n : ℕ) : ℝ) * (fineAt hPF hp hMoment hμ I o).K))) ≤
      (shapeAt hPF hp hMoment hμ I o).c * ((I.N + 1 : ℕ) : ℝ) := by
    rw [hframe]
    exact c27
  have hres' : ∀ s ∈ Set.Icc
      ((cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω).marks.time (Fin.last N))
        (γ.length : ℝ),
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ s)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ
          ((cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω).marks.time
            (Fin.last N))) < (fineAt hPF hp hMoment hμ I o).K := hres
  generalize cutsAt hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω = cuts at hres' ⊢
  have hsite : ∀ i < N - 1,
      ‖((siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))) :
        Access.Site) : Fin 2 → ℝ) -
        Geometry.walkCoordinates (sourceFrame I o) I.n γ (cutVisit cuts i)‖ ≤
          (fineAt hPF hp hMoment hμ I o).ρs := by
    intro i _
    rw [Geometry.walkCoordinates_natCast]
    exact (norm_siteOf_sub_le _).trans hρs
  have hn : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have htour := cuts_tour (shapeAt hPF hp hMoment hμ I o) hE cuts hH10 hN hn hres'
    (fineAt hPF hp hMoment hμ I o).Ub I.f.h hκ' (zero_le_one.trans hρs) hcone' I.N
    (fun i => siteOf (sourceFrame I o ((1 / (I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i)))))
    hsite hθh hHord hHlow hc hlen hvisit
    (Geometry.densityHalo (N - 1) ((range (N - 1)).filter fun i =>
      IsBadPiece (fineAt hPF hp hMoment hμ I o).Ub I.f.h I.n γ
        (cutVisit cuts i) (cutVisit cuts (i + 1))) (fineAt hPF hp hMoment hμ I o).θh)
    (fun i hi a b hb hai hib => Geometry.retained_interval_density _ _ _
      (mem_sdiff.1 hi).2 hb hai hib)
  unfold retainedSitesAt
  exact htour

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
