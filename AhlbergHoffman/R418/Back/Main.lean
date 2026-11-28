/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Back.Measurable

/-!
# The finite-ancestry lemma

Setting. `(Ω, P)` is a probability space with maps `τ z : Ω → Ω` (`z : ℤ × ℤ`), each measure
preserving. The random directed graph on `ℤ²` has the successor map `succ ω : ℤ × ℤ → ℤ × ℤ`
(one outgoing edge at each vertex), with `ω ↦ succ ω x` measurable, and it is covariant:
`succ (τ z ω) x = succ ω (x + z) - z`. The ancestors of `v` are the `z` with `(succ ω)^[n] z = v`
for some `n`.

* `ae_injOn_infAnc`: the mass-transport step; almost surely `succ ω` is injective on the set of
  vertices with infinitely many ancestors;
* `ae_forall_lastVisit_empty`: the translation step on a line `{s = N}`;
* `ae_forall_finite_anc`: **finite ancestry**: almost surely every ancestor set is finite.

Nearest-neighbour edges and the absence of directed cycles are not used (the latter follows from
`s → +∞` along forward paths), so the statement is proved in that greater generality.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace AhlbergHoffman.R418.Back

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℤ × ℤ → Ω → Ω}
  {succ : Ω → ℤ × ℤ → ℤ × ℤ}

/-- Mass-transport step at the origin: almost surely, two vertices with infinitely many ancestors
and successor `0` coincide. -/
theorem ae_injOn_pred_zero [IsProbabilityMeasure P] (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hsm : ∀ x, Measurable fun ω => succ ω x)
    (hcov : ∀ ω z x, succ (τ z ω) x = succ ω (x + z) - z) :
    ∀ᵐ ω ∂P, ∀ u u', succ ω u = 0 → succ ω u' = 0 → u ∈ infAnc (succ ω) →
      u' ∈ infAnc (succ ω) → u = u' := by
  classical
  let m : Ω → ℤ × ℤ → ℤ × ℤ → ℝ≥0∞ := fun ω x y =>
    if (x ∈ infAnc (succ ω) ∧ succ ω x = y) then 1 else 0
  have hm : ∀ x y, Measurable fun ω => m ω x y := fun x y =>
    Measurable.ite ((measurableSet_mem_infAnc hsm x).inter (hsm x (measurableSet_singleton y)))
      measurable_const measurable_const
  have hmc : ∀ ω z x y, m (τ z ω) x y = m ω (x + z) (y + z) := by
    intro ω z x y
    simp only [m, mem_infAnc_shift (hcov ω z), hcov ω z x, sub_eq_iff_eq_add]
  have key := MassTransport.lintegral_tsum_out_eq_in hτ hm hmc
  -- finiteness of the predecessor set of `0`
  have hfin : ∀ᵐ ω ∂P, {x | succ ω x = 0}.Finite := by
    have h := (MassTransport.ae_forall_tsum_in_lt_top (P := P) (τ := τ)
      (m := fun ω x y => if succ ω x = y then (1 : ℝ≥0∞) else 0) hτ
      (fun x y => Measurable.ite (hsm x (measurableSet_singleton y)) measurable_const
        measurable_const)
      (fun ω z x y => by simp only [hcov ω z x, sub_eq_iff_eq_add])
      (ae_of_all _ fun ω => by simp)).1
    filter_upwards [h] with ω hω
    rw [tsum_ite_one_eq_encard (fun x => succ ω x = 0)] at hω
    exact Set.encard_lt_top_iff.1 (by exact_mod_cast hω)
  set f : Ω → ℝ≥0∞ := fun ω => ∑' y, m ω 0 y with hf
  set g : Ω → ℝ≥0∞ := fun ω => ∑' x, m ω x 0 with hg
  have hfval : ∀ ω, f ω = if 0 ∈ infAnc (succ ω) then 1 else 0 := by
    intro ω
    by_cases h : 0 ∈ infAnc (succ ω) <;> simp [hf, m, h]
  have hle : f ≤ᵐ[P] g := by
    filter_upwards [hfin] with ω hω
    rw [hfval ω]
    split_ifs with h
    · obtain ⟨u, hu, hui⟩ := exists_pred_mem_infAnc hω h
      calc (1 : ℝ≥0∞) = m ω u 0 := by simp [m, hu, hui]
        _ ≤ g ω := ENNReal.le_tsum (f := fun x => m ω x 0) u
    · exact bot_le
  have hf1 : ∫⁻ ω, f ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) (by simp) (lintegral_mono fun ω => ?_)
    rw [hfval ω]; split_ifs <;> simp
  have heq : f =ᵐ[P] g := ae_eq_of_ae_le_of_lintegral_le hle hf1
    (Measurable.tsum fun x => hm x 0).aemeasurable key.ge
  filter_upwards [heq] with ω hω u u' hu hu' hui hui'
  by_contra hne
  have h0 : (0 : ℤ × ℤ) ∈ infAnc (succ ω) := hu ▸ succ_mem_infAnc hui
  have h1 : f ω = 1 := by rw [hfval ω]; simp [h0]
  have h2 : ∑ x ∈ ({u, u'} : Finset (ℤ × ℤ)), m ω x 0 ≤ g ω := ENNReal.sum_le_tsum _
  rw [Finset.sum_pair hne] at h2
  simp only [m, hu, hu', hui, hui', and_self, ite_true] at h2
  rw [← hω, h1] at h2
  norm_num at h2

/-- Almost surely, the successor map is injective on the set of vertices with infinitely many
ancestors. -/
theorem ae_injOn_infAnc [IsProbabilityMeasure P] (hτ : ∀ z, MeasurePreserving (τ z) P P)
    (hsm : ∀ x, Measurable fun ω => succ ω x)
    (hcov : ∀ ω z x, succ (τ z ω) x = succ ω (x + z) - z) :
    ∀ᵐ ω ∂P, ∀ u u', u ∈ infAnc (succ ω) → u' ∈ infAnc (succ ω) → succ ω u = succ ω u' →
      u = u' := by
  have h0 := ae_injOn_pred_zero hτ hsm hcov
  have h : ∀ v, ∀ᵐ ω ∂P, ∀ u u', succ (τ v ω) u = 0 → succ (τ v ω) u' = 0 →
      u ∈ infAnc (succ (τ v ω)) → u' ∈ infAnc (succ (τ v ω)) → u = u' :=
    fun v => (hτ v).quasiMeasurePreserving.ae h0
  filter_upwards [ae_all_iff.2 h] with ω hω u u' hu hu' hsu
  have e1 := hω (succ ω u) (u - succ ω u) (u' - succ ω u) (by simp [hcov]) (by simp [hcov, ← hsu])
    ((mem_infAnc_shift (hcov ω _) _).2 (by simpa using hu))
    ((mem_infAnc_shift (hcov ω _) _).2 (by simpa using hu'))
  simpa using e1

/-- On each line `{s = N}`, almost surely no vertex is a last visit of a vertex with infinitely
many ancestors: the events for the different vertices of the line are almost surely disjoint and
equiprobable by transverse translation. -/
theorem ae_forall_lastVisit_empty [IsProbabilityMeasure P]
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (hsm : ∀ x, Measurable fun ω => succ ω x)
    (hcov : ∀ ω z x, succ (τ z ω) x = succ ω (x + z) - z)
    (hcoal : ∀ᵐ ω ∂P, ∀ x y, ∃ a b : ℕ, (succ ω)^[a] x = (succ ω)^[b] y) (N : ℤ) :
    ∀ᵐ ω ∂P, ∀ j : ℤ, (N, j) ∉ lastVisit (succ ω) N := by
  set E : ℤ → Set Ω := fun j => {ω | (N, j) ∈ lastVisit (succ ω) N} with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j => measurableSet_lastVisit hsm N (N, j)
  have hshift : ∀ j k : ℤ, P (E (j + k)) = P (E j) := by
    intro j k
    have hpre : τ (0, k) ⁻¹' E j = E (j + k) := by
      ext ω
      simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [mem_lastVisit_shift (z := (0, k)) rfl (hcov ω (0, k))]
      simp
    rw [← hpre]
    exact ((hτ (0, k)).measure_preimage (hEm j).nullMeasurableSet)
  have hconst : ∀ j, P (E j) = P (E 0) := fun j => by simpa using hshift 0 j
  have hinj := ae_injOn_infAnc hτ hsm hcov
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) E) := by
    intro i j hij
    show P (E i ∩ E j) = 0
    refine measure_mono_null (t := {ω | ¬ ((∀ u u', u ∈ infAnc (succ ω) → u' ∈ infAnc (succ ω) →
      succ ω u = succ ω u' → u = u') ∧ ∀ x y, ∃ a b : ℕ, (succ ω)^[a] x = (succ ω)^[b] y)})
      ?_ (ae_iff.1 (hinj.and hcoal))
    rintro ω ⟨hi, hj⟩ hgood
    have := lastVisit_subsingleton hgood.1 hgood.2 N hi hj
    simp at this
    exact hij this
  have hsum : P (⋃ j, E j) = ∑' j : ℤ, P (E 0) := by
    rw [measure_iUnion₀ hdisj (fun j => (hEm j).nullMeasurableSet)]
    exact tsum_congr hconst
  have h0 : P (E 0) = 0 := by
    by_contra hne
    have := ENNReal.tsum_const_eq_top_of_ne_zero (α := ℤ) hne
    have hle := prob_le_one (μ := P) (s := ⋃ j, E j)
    rw [hsum, this] at hle
    simp at hle
  exact ae_all_iff.2 fun j => by
    have := measure_eq_zero_iff_ae_notMem.1 ((hconst j).trans h0)
    exact this

/-- **Finite ancestry.** Under the stated stationarity (covariance under
measure-preserving translations), measurability, coalescence of forward paths and
`s → +∞` along forward paths, almost surely every vertex has finitely many ancestors, at all
vertices simultaneously. -/
theorem ae_forall_finite_anc [IsProbabilityMeasure P]
    (hτ : ∀ z, MeasurePreserving (τ z) P P) (hsm : ∀ x, Measurable fun ω => succ ω x)
    (hcov : ∀ ω z x, succ (τ z ω) x = succ ω (x + z) - z)
    (hcoal : ∀ᵐ ω ∂P, ∀ x y, ∃ a b : ℕ, (succ ω)^[a] x = (succ ω)^[b] y)
    (hs : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun n => ((succ ω)^[n] x).1) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ v, (anc (succ ω) v).Finite := by
  have hN : ∀ᵐ ω ∂P, ∀ N : ℤ, ∀ j : ℤ, (N, j) ∉ lastVisit (succ ω) N :=
    ae_all_iff.2 fun N => ae_forall_lastVisit_empty hτ hsm hcov hcoal N
  filter_upwards [hN, hs] with ω hω hsω v
  by_contra hinf
  obtain ⟨w, hw⟩ := lastVisit_nonempty hsω (v := v) (Set.not_finite.1 hinf)
  have hwe : (v.1, w.2) = w := Prod.ext hw.1.symm rfl
  exact hω v.1 w.2 (by rw [hwe]; exact hw)

end AhlbergHoffman.R418.Back
