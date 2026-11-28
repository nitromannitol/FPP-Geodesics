/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Sparse
import Mathlib.Tactic

/-! # Phase-template domination of the selected tail functional

Compatible deterministic phase templates: the original field is dominated pointwise by a
finite sum of template fields, each iid on the sparse grid `S ℤ²`. The template tail
comparison is `V 1{V>T} ≤ r ∑_ν V^ν 1{V^ν > T/r}`. There are finitely many types and
sublattices.

`TunnelCollection` and `CutTails` are the two estimates, stated for a
given tunnel field and cut-error field on a probability space. They are NOT
first-moment statements: the tunnel hypothesis is the iid template structure
together with the finite-volume collection bound, exactly the hypothesis that the
thin-tails lemma consumes.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

universe u

/-- The closed positive quadrant, the cone of the collection bound
("consecutive differences have both coordinates at least 2S"). -/
def quadrant : Set P4.Plane := {x | ∀ i, 0 ≤ x i}

/-- **Tunnel collection hypothesis.** The charged tunnel field `Y` is dominated pointwise by the
sum of `r` phase-template fields. For every template, type and residue class
modulo `S`, the re-indexed sparse field `w ↦ Y^ν(ρ_v + S w, t)` is iid and
satisfies the uniform finite-volume collection bound with gap `r₀`. -/
def TunnelCollection {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {τ : ℕ}
    (Y : Site → Fin τ → Ω → ℝ≥0) (r : ℕ) (S : ℕ+) (r₀ C₀ C₁ : ℝ) : Prop :=
  ∃ Yt : Fin r → Site → Fin τ → Ω → ℝ≥0,
    (∀ ν z t, Measurable (Yt ν z t)) ∧
    (∀ z t ω, Y z t ω ≤ ∑ ν, Yt ν z t ω) ∧
    ∀ ν t (v : Fin 2 → Fin (S : ℕ)),
      iIndepFun (fun w => Yt ν (sparseSite S v w) t) Q ∧
      (∀ w w', IdentDistrib (Yt ν (sparseSite S v w) t) (Yt ν (sparseSite S v w') t) Q Q) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ x : P4.Plane,
        (∫⁻ ω, (P4.collectionMaximum siteLattice (fun w => Yt ν (sparseSite S v w) t)
          quadrant r₀ L x ω : ℝ≥0∞) ∂Q) ≤ ENNReal.ofReal (C₀ * L + C₁)

/-- **Cut-error hypothesis.**
The local selected-cut error field is dominated by the sum of `r'` template
fields of fixed range: a fixed colouring into `q` classes makes each class
independent, and the selected-cut tail `C_K min(1,t^{-m})`, `m > 4`, gives the
uniform fourth-power tail used here. -/
def CutTails {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (E : Site → Ω → ℝ≥0)
    (r' : ℕ) (q : ℕ+) (A : ℝ) : Prop :=
  ∃ Et : Fin r' → Site → Ω → ℝ≥0, ∃ col : Site → Fin (q : ℕ),
    (∀ ν z, Measurable (Et ν z)) ∧
    (∀ z ω, E z ω ≤ ∑ ν, Et ν z ω) ∧
    (∀ ν (k : Fin (q : ℕ)), iIndepFun (fun z : {z : Site // col z = k} => Et ν z) Q) ∧
    ∀ ν z (t : ℝ), 1 ≤ t → Q {ω | t < (Et ν z ω : ℝ)} ≤ ENNReal.ofReal (A / t ^ 4)

/-! ### Elementary comparisons -/

/-- Strict truncation in `ℝ≥0`, the value of `P7.tailCharge` on a nonnegative input. -/
def nnTail (T : ℝ) (y : ℝ≥0) : ℝ≥0 := if T < (y : ℝ) then y else 0

theorem tailCharge_eq_nnTail (T : ℝ) (y : ℝ≥0) : P7.tailCharge T (y : ℝ) = (nnTail T y : ℝ) := by
  unfold P7.tailCharge nnTail
  split_ifs <;> simp

theorem selectedLoss_eq {Ω : Type*} {τ : ℕ} (T : ℝ) (Y : Site → Fin τ → Ω → ℝ≥0)
    (E : Site → Ω → ℝ≥0) (l : List (Site × Fin τ)) (ω : Ω) :
    selectedLoss T Y E l ω = (((l.map fun p => nnTail T (Y p.1 p.2 ω)).sum +
      (l.map fun p => nnTail T (E p.1 ω)).sum : ℝ≥0) : ℝ) := by
  unfold selectedLoss
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, NNReal.coe_add] at ih ⊢
    rw [ih, tailCharge_eq_nnTail, tailCharge_eq_nnTail]
    ring

/-- The template tail comparison: on `{V > T}` the largest
of the `r` template summands exceeds `T/r` and is at least `V/r`. -/
theorem nnTail_le_templates {r : ℕ} (hr : 0 < r) {T : ℝ} {V : ℝ≥0}
    {W : Fin r → ℝ≥0} (hV : V ≤ ∑ ν, W ν) :
    nnTail T V ≤ (r : ℝ≥0) * ∑ ν, nnTail (T / r) (W ν) := by
  unfold nnTail
  split_ifs with hTV
  · have hne : (Finset.univ : Finset (Fin r)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩
    obtain ⟨μ, -, hμ⟩ := Finset.exists_max_image Finset.univ W hne
    have hsum : ∑ ν, W ν ≤ (r : ℝ≥0) * W μ := by
      have h := Finset.sum_le_card_nsmul Finset.univ W (W μ) (fun ν _ => hμ ν (Finset.mem_univ ν))
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    have hVμ : V ≤ (r : ℝ≥0) * W μ := hV.trans hsum
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hTμ : T / r < (W μ : ℝ) := by
      rw [div_lt_iff₀ hr0]
      have h := (NNReal.coe_le_coe.2 hVμ)
      push_cast at h
      linarith
    have hterm : W μ ≤ ∑ ν, (if T / r < (W ν : ℝ) then W ν else 0) := by
      have h := Finset.single_le_sum (f := fun ν => if T / r < (W ν : ℝ) then W ν else 0)
        (fun ν _ => zero_le) (Finset.mem_univ μ)
      simpa only [hTμ, ↓reduceIte] using h
    exact hVμ.trans (mul_le_mul_of_nonneg_left hterm zero_le)
  · exact zero_le

theorem list_sum_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0) (l : List α) :
    (l.map fun a => ∑ i ∈ s, f i a).sum = ∑ i ∈ s, (l.map (f i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_split {α κ : Type*} [Fintype κ] [DecidableEq κ] (key : α → κ)
    (f : α → ℝ≥0) (l : List α) :
    (l.map f).sum = ∑ k, ((l.filter fun a => key a = k).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    have h (k : κ) : ((if decide (key a = k) = true then a :: l.filter (fun a => key a = k)
        else l.filter (fun a => key a = k)).map f).sum =
        (if key a = k then f a else 0) + ((l.filter fun a => key a = k).map f).sum := by
      by_cases hk : key a = k
      · simp [hk]
      · simp [hk]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Pointwise domination by template maxima -/

section Domination

variable {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ}

/-- The quotient sites of the entries of one (type, residue) class, in order. -/
def classList (S : ℕ+) (l : List (Site × Fin τ)) (t : Fin τ) (v : Fin 2 → Fin (S : ℕ)) :
    List Site :=
  ((l.filter fun p => (p.2, residue S p.1) = (t, v)).map Prod.fst).map (quotientSite S)

omit [MeasurableSpace Ω] in
theorem class_sum_eq (S : ℕ+) (Yt : Site → Fin τ → Ω → ℝ≥0) (T' : ℝ) (l : List (Site × Fin τ))
    (t : Fin τ) (v : Fin 2 → Fin (S : ℕ)) (ω : Ω) :
    ((l.filter fun p => (p.2, residue S p.1) = (t, v)).map
        fun p => nnTail T' (Yt p.1 p.2 ω)).sum =
      ((classList S l t v).map (P4.tailValue (fun w => Yt (sparseSite S v w) t) T' · ω)).sum := by
  unfold classList
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hk := (List.mem_filter.1 hp).2
  simp only [decide_eq_true_eq, Prod.mk.injEq] at hk
  obtain ⟨ht, hv⟩ := hk
  simp only [Function.comp_apply, P4.tailValue, nnTail]
  rw [← hv, sparseSite_residue_quotient, ht]

theorem classList_thin (S : ℕ+) {θ : ThinShape} (hE : IsUnit θ.E.det) {B : ℝ}
    (hB : ∀ v i, |(θ.E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ B) {N : ℕ}
    {l : List (Site × Fin τ)} (hl : IsSelectedList θ N l) (t : Fin τ) (v : Fin 2 → Fin (S : ℕ)) :
    P4.IsThinSequence ((S : ℝ)⁻¹ • θ.E) (θ.H + B) (θ.c + S) θ.m₀ N θ.δ (classList S l t v) := by
  have hsub : ((l.filter fun p => (p.2, residue S p.1) = (t, v)).map Prod.fst).Sublist
      (l.map Prod.fst) := (List.filter_sublist).map _
  apply isThinSequence_quotient hE v (hB v)
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have hk := (List.mem_filter.1 hp).2
    simp only [decide_eq_true_eq, Prod.mk.injEq] at hk
    exact hk.2
  · exact isThinSequence_sublist hsub hl

/-- One template field: its tail sum along an admissible list is at most the sum,
over types and residue classes, of the thin-tail maxima of the sparse fields. -/
theorem tunnel_sum_le (S : ℕ+) (Yt : Site → Fin τ → Ω → ℝ≥0) {θ : ThinShape}
    (hE : IsUnit θ.E.det) {B : ℝ} (hB : ∀ v i, |(θ.E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ B)
    {N : ℕ} (T' : ℝ) {l : List (Site × Fin τ)} (hl : IsSelectedList θ N l) (ω : Ω) :
    (((l.map fun p => nnTail T' (Yt p.1 p.2 ω)).sum : ℝ≥0) : ℝ≥0∞) ≤
      ∑ t, ∑ v, P4.thinTailMaximum (fun w => Yt (sparseSite S v w) t)
        ((S : ℝ)⁻¹ • θ.E) (θ.H + B) (θ.c + S) θ.m₀ N θ.δ T' ω := by
  classical
  rw [list_sum_split (fun p : Site × Fin τ => (p.2, residue S p.1)), ENNReal.ofNNReal_finsetSum,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun v _ => ?_
  rw [class_sum_eq]
  unfold P4.thinTailMaximum
  refine le_trans (le_of_eq ?_) (le_iSup _ (classList S l t v))
  rw [ite_eq_left (classList_thin S hE hB hl t v)]

omit [MeasurableSpace Ω] in
/-- One cut template field: multiplicity and the visiting tour of the admissible
list charge its tail sum to the admissible tail maximum. -/
theorem cut_sum_le (Et : Site → Ω → ℝ≥0) {θ : ThinShape} {N : ℕ} (T' : ℝ)
    {l : List (Site × Fin τ)} (hl : IsSelectedList θ N l) (ω : Ω) :
    (((l.map fun p => nnTail T' (Et p.1 ω)).sum : ℝ≥0) : ℝ≥0∞) ≤
      (θ.m₀ : ℝ≥0∞) * P4.admissibleTailMaximum Et
        (fun l => P4.latticeVisitLength 0 l ≤ θ.c * (N + 1 : ℕ)) T' ω := by
  classical
  obtain ⟨-, -, hcount, tour, htour, hcover⟩ := hl
  have hmap : (l.map fun p => nnTail T' (Et p.1 ω)) =
      (l.map Prod.fst).map (P4.tailValue Et T' · ω) := by
    rw [List.map_map]
    rfl
  rw [hmap]
  have hm := P4.list_sum_le_multiplicity (l.map Prod.fst) (P4.tailValue Et T' · ω) θ.m₀ (by
    intro z
    simpa only [List.count_eq_countP, Bool.beq_eq_decide_eq] using hcount z)
  have ht := P4.tail_sum_le_admissibleMaximum Et
    (fun l => P4.latticeVisitLength 0 l ≤ θ.c * (N + 1 : ℕ)) T' ω tour htour _ hcover
  calc (((l.map Prod.fst).map (P4.tailValue Et T' · ω)).sum : ℝ≥0∞)
      ≤ (((θ.m₀ : ℝ≥0) * ∑ z ∈ (l.map Prod.fst).toFinset, P4.tailValue Et T' z ω : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.2 hm
    _ = (θ.m₀ : ℝ≥0∞) * ((∑ z ∈ (l.map Prod.fst).toFinset, P4.tailValue Et T' z ω : ℝ≥0) : ℝ≥0∞) := by
        push_cast; rfl
    _ ≤ _ := mul_le_mul_right ht _

/-- **Pointwise template domination of the tail functional.**
Every admissible selected list is charged,
template by template, to the thin-tail maxima of the sparse tunnel fields and
to the admissible tail maxima of the cut-error templates. -/
theorem selectedTail_le_templates {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') (S : ℕ+)
    {θ : ThinShape} (hE : IsUnit θ.E.det) {B : ℝ}
    (hB : ∀ v i, |(θ.E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ B) (N : ℕ) (T : ℝ)
    {Y : Site → Fin τ → Ω → ℝ≥0} {E : Site → Ω → ℝ≥0}
    (Yt : Fin r → Site → Fin τ → Ω → ℝ≥0) (hY : ∀ z t ω, Y z t ω ≤ ∑ ν, Yt ν z t ω)
    (Et : Fin r' → Site → Ω → ℝ≥0) (hEt : ∀ z ω, E z ω ≤ ∑ ν, Et ν z ω) (ω : Ω) :
    selectedTail θ N T Y E ω ≤
      (r : ℝ≥0∞) * ∑ ν, ∑ t, ∑ v, P4.thinTailMaximum (fun w => Yt ν (sparseSite S v w) t)
          ((S : ℝ)⁻¹ • θ.E) (θ.H + B) (θ.c + S) θ.m₀ N θ.δ (T / r) ω +
      (r' : ℝ≥0∞) * ∑ ν, (θ.m₀ : ℝ≥0∞) * P4.admissibleTailMaximum (Et ν)
          (fun l => P4.latticeVisitLength 0 l ≤ θ.c * (N + 1 : ℕ)) (T / r') ω := by
  classical
  unfold selectedTail
  refine iSup_le fun l => ?_
  split_ifs with hl
  swap
  · exact zero_le
  rw [selectedLoss_eq, ENNReal.ofReal_coe_nnreal, ENNReal.coe_add]
  refine add_le_add ?_ ?_
  · have h1 : (l.map fun p => nnTail T (Y p.1 p.2 ω)).sum ≤
        (r : ℝ≥0) * ∑ ν, (l.map fun p => nnTail (T / r) (Yt ν p.1 p.2 ω)).sum := by
      rw [← list_sum_finset_sum, ← List.sum_map_mul_left]
      exact List.sum_le_sum fun p _ => nnTail_le_templates hr (hY p.1 p.2 ω)
    calc (((l.map fun p => nnTail T (Y p.1 p.2 ω)).sum : ℝ≥0) : ℝ≥0∞)
        ≤ (((r : ℝ≥0) * ∑ ν, (l.map fun p => nnTail (T / r) (Yt ν p.1 p.2 ω)).sum : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 h1
      _ = (r : ℝ≥0∞) * ∑ ν, (((l.map fun p => nnTail (T / r) (Yt ν p.1 p.2 ω)).sum : ℝ≥0) : ℝ≥0∞) := by
          push_cast; rfl
      _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun ν _ =>
          tunnel_sum_le S (Yt ν) hE hB (T / r) hl ω) _
  · have h1 : (l.map fun p => nnTail T (E p.1 ω)).sum ≤
        (r' : ℝ≥0) * ∑ ν, (l.map fun p => nnTail (T / r') (Et ν p.1 ω)).sum := by
      rw [← list_sum_finset_sum, ← List.sum_map_mul_left]
      exact List.sum_le_sum fun p _ => nnTail_le_templates hr' (hEt p.1 ω)
    calc (((l.map fun p => nnTail T (E p.1 ω)).sum : ℝ≥0) : ℝ≥0∞)
        ≤ (((r' : ℝ≥0) * ∑ ν, (l.map fun p => nnTail (T / r') (Et ν p.1 ω)).sum : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 h1
      _ = (r' : ℝ≥0∞) * ∑ ν, (((l.map fun p => nnTail (T / r') (Et ν p.1 ω)).sum : ℝ≥0) : ℝ≥0∞) := by
          push_cast; rfl
      _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun ν _ => cut_sum_le (Et ν) (T / r') hl ω) _

end Domination

end AhlbergHoffman.Strict.R415.Recipes.Access
