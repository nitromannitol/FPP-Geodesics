/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.MassTransportAE

/-!
# Mass transport for classes of an almost surely covariant family of equivalence relations on `ℤ`

Generic part of the proofs of the mass-transport bound and of the absence of half-bounded infinite classes. Let `τ z` be
measure preserving maps of a finite measure space (the iterates `S^z` of the curve-following map, which is a
bijection only almost surely, so that the version of `Infra/ClassTransport` for a measurable equivalence does not
apply) and `r ξ` an equivalence relation on `ℤ` with `r (τ z ξ) m n ↔ r ξ (m + z) (n + z)` almost surely, for
each `z m n`.

* `classBounds_lintegral_card_least_le`: the mass-transport bound
  `∫_{0 = min C(0)} |C(0)| ≤ P(univ)` for the classes `C(0) = {n | r ξ 0 n}`;
* `classBounds_ae_finite_of_bddBelow`, `classBounds_ae_finite_of_bddAbove`: almost surely every class bounded
  below (resp. above) is finite;
* `classBounds_ae_cov_int`: the covariance under `S^z`, `z ∈ ℤ`, from the covariance under `S⁻ⁿ` and the
  almost sure inverse `R S = id`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartE

section Transport

variable {X : Type*}

/-- `y` is the least element of the class of `x`. -/
private def cbIsMin (r : X → ℤ → ℤ → Prop) (ξ : X) (x y : ℤ) : Prop :=
  r ξ x y ∧ ∀ w < y, ¬ r ξ x w

/-- The transport sending one unit of mass from `x` to the least element of its class. -/
private noncomputable def cbMass (r : X → ℤ → ℤ → Prop) (ξ : X) (x y : ℤ) : ℝ≥0∞ :=
  open Classical in if cbIsMin r ξ x y then 1 else 0

private theorem cbMass_of_isMin {r : X → ℤ → ℤ → Prop} {ξ : X} {x y : ℤ} (h : cbIsMin r ξ x y) :
    cbMass r ξ x y = 1 := by
  simp [cbMass, h]

private theorem cbMass_of_not_isMin {r : X → ℤ → ℤ → Prop} {ξ : X} {x y : ℤ} (h : ¬ cbIsMin r ξ x y) :
    cbMass r ξ x y = 0 := by
  simp [cbMass, h]

/-- The class-minimum transport is covariant, for the translated relation. -/
private theorem cbIsMin_iff_of_cov {r : X → ℤ → ℤ → Prop} {ξ ξ' : X} {z x : ℤ}
    (h : ∀ w, r ξ' x w ↔ r ξ (x + z) (w + z)) (y : ℤ) :
    cbIsMin r ξ' x y ↔ cbIsMin r ξ (x + z) (y + z) := by
  unfold cbIsMin
  rw [h]
  refine and_congr_right fun _ => ⟨fun h1 w hw => ?_, fun h1 w hw => ?_⟩
  · have := h1 (w - z) (by omega)
    rwa [h, sub_add_cancel] at this
  · rw [h]
    exact h1 (w + z) (by omega)

/-- Outgoing mass of the class-minimum transport is at most one. -/
private theorem cbMass_out_le (r : X → ℤ → ℤ → Prop) (ξ : X) (x : ℤ) :
    ∑' y, cbMass r ξ x y ≤ 1 := by
  by_cases hex : ∃ y₀, cbIsMin r ξ x y₀
  · obtain ⟨y₀, hy₀⟩ := hex
    have hsingle : ∀ y, y ≠ y₀ → cbMass r ξ x y = 0 := by
      intro y hy
      refine cbMass_of_not_isMin ?_
      rintro ⟨h1, h2⟩
      rcases lt_trichotomy y y₀ with h | h | h
      · exact hy₀.2 y h h1
      · exact hy h
      · exact h2 y₀ h hy₀.1
    rw [tsum_eq_single y₀ hsingle, cbMass_of_isMin hy₀]
  · have : ∀ y, cbMass r ξ x y = 0 := fun y =>
      cbMass_of_not_isMin fun h => hex ⟨y, h⟩
    simp [this]

/-- The incoming mass at `v` counts the classes whose least element is `v`. -/
private theorem cbMass_tsum_eq_encard (r : X → ℤ → ℤ → Prop) (ξ : X) (v : ℤ) :
    ∑' x, cbMass r ξ x v = ({x | cbIsMin r ξ x v}.encard : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype {x | cbIsMin r ξ x v} (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun x => ?_
  by_cases h : cbIsMin r ξ x v
  · rw [Set.indicator_of_mem (show x ∈ {x | cbIsMin r ξ x v} from h), cbMass_of_isMin h]
  · rw [Set.indicator_of_notMem (show x ∉ {x | cbIsMin r ξ x v} from h), cbMass_of_not_isMin h]

variable [MeasurableSpace X]

private theorem cbMass_measurable (r : X → ℤ → ℤ → Prop) (hmeas : ∀ m n, MeasurableSet {ξ | r ξ m n})
    (x y : ℤ) : Measurable fun ξ => cbMass r ξ x y := by
  classical
  have hset : MeasurableSet {ξ | cbIsMin r ξ x y} := by
    have : {ξ | cbIsMin r ξ x y} =
        {ξ | r ξ x y} ∩ ⋂ w : ℤ, ⋂ (_ : w < y), {ξ | r ξ x w}ᶜ := by
      ext ξ
      simp [cbIsMin]
    rw [this]
    exact (hmeas x y).inter (MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (hmeas x w).compl)
  exact Measurable.ite hset measurable_const measurable_const

private theorem cbMass_ae_cov {P : Measure X} (τ : ℤ → X → X) (r : X → ℤ → ℤ → Prop)
    (hcov : ∀ z x y, ∀ᵐ ξ ∂P, r (τ z ξ) x y ↔ r ξ (x + z) (y + z)) (z x y : ℤ) :
    ∀ᵐ ξ ∂P, cbMass r (τ z ξ) x y = cbMass r ξ (x + z) (y + z) := by
  classical
  have hall : ∀ᵐ ξ ∂P, ∀ w, r (τ z ξ) x w ↔ r ξ (x + z) (w + z) :=
    ae_all_iff.2 fun w => hcov z x w
  filter_upwards [hall] with ξ hξ
  have hiff : cbIsMin r (τ z ξ) x y ↔ cbIsMin r ξ (x + z) (y + z) := cbIsMin_iff_of_cov hξ y
  by_cases h : cbIsMin r ξ (x + z) (y + z)
  · rw [cbMass_of_isMin h, cbMass_of_isMin (hiff.2 h)]
  · rw [cbMass_of_not_isMin h, cbMass_of_not_isMin (fun h' => h (hiff.1 h'))]

variable {P : Measure X}

/-- **Classes bounded below are finite**, for iterates `τ z` that are measure preserving and almost surely
covariant (`hcov`). -/
theorem classBounds_ae_finite_of_bddBelow [IsFiniteMeasure P] (τ : ℤ → X → X)
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (r : X → ℤ → ℤ → Prop) (hr : ∀ ξ, Equivalence (r ξ))
    (hcov : ∀ z x y, ∀ᵐ ξ ∂P, r (τ z ξ) x y ↔ r ξ (x + z) (y + z))
    (hmeas : ∀ m n, MeasurableSet {ξ | r ξ m n}) :
    ∀ᵐ ξ ∂P, ∀ n : ℤ, BddBelow {m | r ξ n m} → {m | r ξ n m}.Finite := by
  have key := AhlbergHoffman.MassTransport.ae_forall_tsum_in_lt_top_ae (P := P) (τ := τ)
    (m := cbMass r) hτ (fun x y => (cbMass_measurable r hmeas x y).aemeasurable)
    (cbMass_ae_cov τ r hcov) (Filter.Eventually.of_forall fun ξ => cbMass_out_le r ξ 0)
  filter_upwards [key.2] with ξ hξ n hbdd
  obtain ⟨v, hv, hleast⟩ := Int.exists_least_of_bdd (P := fun m => r ξ n m)
    (by obtain ⟨b, hb⟩ := hbdd; exact ⟨b, fun z hz => hb hz⟩) ⟨n, (hr ξ).refl n⟩
  have hsub : {m | r ξ n m} ⊆ {x | cbIsMin r ξ x v} := by
    intro x hx
    exact ⟨(hr ξ).trans ((hr ξ).symm hx) hv, fun w hw hxw =>
      absurd (hleast w ((hr ξ).trans hx hxw)) (not_le.2 hw)⟩
  have hlt := hξ v
  rw [cbMass_tsum_eq_encard] at hlt
  have hfin : {x | cbIsMin r ξ x v}.Finite := Set.encard_lt_top_iff.1 (by exact_mod_cast hlt)
  exact hfin.subset hsub

/-- **Classes bounded above are finite** (the reflected relation `r ξ (-m) (-n)` with the maps `τ (-z)`). -/
theorem classBounds_ae_finite_of_bddAbove [IsFiniteMeasure P] (τ : ℤ → X → X)
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (r : X → ℤ → ℤ → Prop) (hr : ∀ ξ, Equivalence (r ξ))
    (hcov : ∀ z x y, ∀ᵐ ξ ∂P, r (τ z ξ) x y ↔ r ξ (x + z) (y + z))
    (hmeas : ∀ m n, MeasurableSet {ξ | r ξ m n}) :
    ∀ᵐ ξ ∂P, ∀ n : ℤ, BddAbove {m | r ξ n m} → {m | r ξ n m}.Finite := by
  have key := classBounds_ae_finite_of_bddBelow (P := P) (fun z => τ (-z)) (fun z => hτ (-z))
    (fun ξ a b => r ξ (-a) (-b))
    (fun ξ => ⟨fun a => (hr ξ).refl _, fun h => (hr ξ).symm h, fun h h' => (hr ξ).trans h h'⟩)
    (fun z x y => by
      filter_upwards [hcov (-z) (-x) (-y)] with ξ h
      rw [h, neg_add, neg_add])
    (fun m n => hmeas (-m) (-n))
  filter_upwards [key] with ξ hξ n hbdd
  obtain ⟨B, hB⟩ := hbdd
  have hbelow : BddBelow {a | r ξ (-(-n)) (-a)} := by
    refine ⟨-B, fun a ha => ?_⟩
    have : -a ≤ B := hB (by simpa using ha)
    omega
  have hfin := hξ (-n) hbelow
  have : {m | r ξ n m} = (fun a : ℤ => -a) ⁻¹' {a | r ξ (-(-n)) (-a)} := by
    ext m
    simp
  rw [this]
  exact hfin.preimage neg_injective.injOn

/-- **The mass-transport bound**: `E[|C(0)| 1{min C(0) = 0}] ≤ P(univ)`. -/
theorem classBounds_lintegral_card_least_le (τ : ℤ → X → X)
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (r : X → ℤ → ℤ → Prop) (hr : ∀ ξ, Equivalence (r ξ))
    (hcov : ∀ z x y, ∀ᵐ ξ ∂P, r (τ z ξ) x y ↔ r ξ (x + z) (y + z))
    (hmeas : ∀ m n, MeasurableSet {ξ | r ξ m n}) :
    ∫⁻ ξ in {ξ | IsLeast {n : ℤ | r ξ 0 n} 0}, ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞) ∂P ≤ P univ := by
  classical
  have hA : MeasurableSet {ξ | IsLeast {n : ℤ | r ξ 0 n} 0} := by
    have : {ξ | IsLeast {n : ℤ | r ξ 0 n} 0} = ⋂ n : ℤ, ⋂ (_ : n < 0), {ξ | r ξ 0 n}ᶜ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      refine ⟨fun h n hn hn' => ?_, fun h => ⟨(hr ξ).refl 0, fun n hn => ?_⟩⟩
      · exact absurd (h.2 hn') (not_le.2 hn)
      · by_contra hlt
        exact h n (not_le.1 hlt) hn
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hmeas 0 n).compl
  have key := AhlbergHoffman.MassTransport.lintegral_tsum_out_eq_in_ae (P := P) (τ := τ)
    (m := cbMass r) hτ (fun x y => (cbMass_measurable r hmeas x y).aemeasurable)
    (cbMass_ae_cov τ r hcov)
  have hin : ∀ ξ, ∑' x, cbMass r ξ x 0 =
      Set.indicator {ξ | IsLeast {n : ℤ | r ξ 0 n} 0} (fun ξ => ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞)) ξ := by
    intro ξ
    rw [cbMass_tsum_eq_encard]
    by_cases hξ : IsLeast {n : ℤ | r ξ 0 n} 0
    · rw [Set.indicator_of_mem (show ξ ∈ {ξ | IsLeast {n : ℤ | r ξ 0 n} 0} from hξ)]
      congr 2
      ext x
      simp only [Set.mem_ofPred_eq, cbIsMin]
      refine ⟨fun h => (hr ξ).symm h.1, fun h => ⟨(hr ξ).symm h, fun w hw hxw => ?_⟩⟩
      exact absurd (hξ.2 ((hr ξ).trans h hxw)) (not_le.2 hw)
    · rw [Set.indicator_of_notMem (show ξ ∉ {ξ | IsLeast {n : ℤ | r ξ 0 n} 0} from hξ)]
      have : {x | cbIsMin r ξ x 0} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        refine hξ ⟨(hr ξ).refl 0, fun n hn => ?_⟩
        by_contra hlt
        exact h2 n (not_le.1 hlt) ((hr ξ).trans h1 hn)
      rw [this]
      simp
  calc ∫⁻ ξ in {ξ | IsLeast {n : ℤ | r ξ 0 n} 0}, ({n : ℤ | r ξ 0 n}.encard : ℝ≥0∞) ∂P
      = ∫⁻ ξ, ∑' x, cbMass r ξ x 0 ∂P := by
        rw [← lintegral_indicator hA]
        exact lintegral_congr fun ξ => (hin ξ).symm
    _ = ∫⁻ ξ, ∑' y, cbMass r ξ 0 y ∂P := key.symm
    _ ≤ ∫⁻ _ξ, 1 ∂P := lintegral_mono fun ξ => cbMass_out_le r ξ 0
    _ = P univ := by simp

end Transport

section Iterates

variable {X : Type*} [MeasurableSpace X] {P : Measure X}

/-- `R^n S^n = id` almost surely, if `R S = id` almost surely and `S` preserves the measure. -/
theorem classBounds_ae_iterate_left_inv {S R : X → X} (hS : MeasurePreserving S P P)
    (hinv : ∀ᵐ x ∂P, R (S x) = x) (n : ℕ) : ∀ᵐ x ∂P, R^[n] (S^[n] x) = x := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun x => rfl
  | succ n ih =>
    filter_upwards [ih, (hS.iterate n).quasiMeasurePreserving.ae hinv] with x h1 h2
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h2, h1]

/-- The iterates `S^z` (`S^[z]` for `z ≥ 0`, `R^[-z]` for `z < 0`). -/
theorem classBounds_measurePreserving_int {S R : X → X} (hS : MeasurePreserving S P P)
    (hR : MeasurePreserving R P P) (z : ℤ) :
    MeasurePreserving (fun ξ => if 0 ≤ z then S^[z.toNat] ξ else R^[(-z).toNat] ξ) P P := by
  by_cases hz : 0 ≤ z
  · simpa [hz] using hS.iterate z.toNat
  · simpa [hz] using hR.iterate (-z).toNat

/-- The covariance under every integer iterate: from the covariance of the backward iterates `R^n`
(`r (R^n ξ) m k ↔ r ξ (m - n) (k - n)`) and `R S = id` almost surely. -/
theorem classBounds_ae_cov_int {S R : X → X} (hS : MeasurePreserving S P P)
    (hinv : ∀ᵐ x ∂P, R (S x) = x) (r : X → ℤ → ℤ → Prop)
    (hback : ∀ᵐ x ∂P, ∀ n : ℕ, ∀ m k : ℤ, r (R^[n] x) m k ↔ r x (m - n) (k - n)) (z x y : ℤ) :
    ∀ᵐ ξ ∂P, r (if 0 ≤ z then S^[z.toNat] ξ else R^[(-z).toNat] ξ) x y ↔ r ξ (x + z) (y + z) := by
  by_cases hz : 0 ≤ z
  · simp only [hz, ite_true]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [Int.toNat_natCast]
    filter_upwards [(hS.iterate n).quasiMeasurePreserving.ae hback,
      classBounds_ae_iterate_left_inv hS hinv n] with ξ h1 h2
    have := h1 n (x + n) (y + n)
    rw [h2, add_sub_cancel_right, add_sub_cancel_right] at this
    exact this.symm
  · simp only [hz, ite_false]
    filter_upwards [hback] with ξ h
    rw [h]
    have : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    rw [this]
    simp only [sub_neg_eq_add]

end Iterates

end AhlbergHoffman.A2.PartE
